//! Owned nodes for the shared syntax grammar.

use crate::{
    node_schema::{node_display, syntax_nodes, syntax_wrapper},
    SyntaxKind::{self, *},
    SyntaxNode, SyntaxToken, T,
    ast::{self, AstChildren, AstNode, support},
};

macro_rules! ast_node {
    ($name:ident $kind:ident [$($marker:ident),*]
        $(child $one:ident: $child:ident;)*
        $(children $many:ident: $item:ident;)*
        $(token $token:ident: $pattern:tt;)*
    ) => {
        syntax_wrapper!($name, SyntaxNode);
        $(impl ast::$marker for $name {})*
        node_display!($name);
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
        node_display!($name);
        $(
            impl From<$variant> for $name {
                #[inline]
                fn from(node: $variant) -> $name { $name::$variant(node) }
            }
        )+
    };
}

macro_rules! ast_choice {
    ($name:ident $markers:tt => $target:ident $($variant:ident: $kind:ident,)+) => {
        ast_choice!($name $markers $($variant: $kind,)+);
        impl From<$name> for $target {
            fn from(item: $name) -> Self {
                match item {
                    $($name::$variant(it) => Self::$variant(it),)+
                }
            }
        }
    };
    ($name:ident $markers:tt $($variant:ident: $kind:ident,)+) => {
        ast_enum!($name $markers $($variant),+);
        impl AstNode for $name {
            #[inline]
            fn can_cast(kind: SyntaxKind) -> bool { matches!(kind, $($kind)|+) }
            #[inline]
            fn cast(syntax: SyntaxNode) -> Option<Self> {
                let kind = syntax.kind();
                $(if kind == $kind { return Some($name::$variant($variant { syntax })); })+
                None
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
        syntax_wrapper!($name, SyntaxNode);
        impl ast::$marker for $name {}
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
