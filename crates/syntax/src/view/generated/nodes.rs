//! Borrowed views for the shared syntax grammar.

#![allow(non_snake_case)]
#![allow(clippy::needless_pass_by_value, reason = "an `AnyHas*` wrapper takes any node of its trait by value")]
use crate::{
    node_schema::syntax_nodes,
    SyntaxKind::{self, *},
    T,
    view::{self, AstChildren, AstNode, Node, Token, support},
};
use core::fmt;

macro_rules! view_display {
    ($name:ident) => {
        impl fmt::Display for $name<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(&self.syntax(), f)
            }
        }
        impl view::Typed for crate::ast::$name {
            type Of<'t> = $name<'t>;
        }
    };
}

macro_rules! view_wrapper {
    ($name:ident, [$($marker:ident),*]) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        pub struct $name<'t> {
            pub(crate) syntax: Node<'t>,
        }
        $(impl<'t> view::$marker<'t> for $name<'t> {})*
        view_display!($name);
        impl fmt::Debug for $name<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_struct(stringify!($name)).field("syntax", &self.syntax).finish()
            }
        }
    };
}

macro_rules! view_node {
    ($name:ident $kind:ident $markers:tt
        $(child $one:ident: $child:ident;)*
        $(children $many:ident: $item:ident;)*
        $(token $token:ident: $pattern:tt;)*
    ) => {
        view_wrapper!($name, $markers);
        impl<'t> AstNode<'t> for $name<'t> {
            #[inline]
            fn kind() -> SyntaxKind where Self: Sized { $kind }
            #[inline]
            fn can_cast(kind: SyntaxKind) -> bool { kind == $kind }
            #[inline]
            fn cast(syntax: Node<'t>) -> Option<Self> {
                if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
            }
            #[inline]
            fn syntax(&self) -> Node<'t> { self.syntax }
        }
        impl<'t> $name<'t> {
            $(
                #[inline]
                pub fn $one(self) -> Option<$child<'t>> { support::child(self.syntax) }
            )*
            $(
                #[inline]
                pub fn $many(self) -> AstChildren<'t, $item<'t>> { support::children(self.syntax) }
            )*
            $(
                #[inline]
                pub fn $token(self) -> Option<Token<'t>> { support::token(self.syntax, T!$pattern) }
            )*
        }
    };
}

macro_rules! view_enum {
    ($name:ident [$($marker:ident),*] $($variant:ident),+) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum $name<'t> {
            $($variant($variant<'t>),)+
        }
        $(impl<'t> view::$marker<'t> for $name<'t> {})*
        view_display!($name);
        $(
            impl<'t> From<$variant<'t>> for $name<'t> {
                #[inline]
                fn from(node: $variant<'t>) -> $name<'t> { $name::$variant(node) }
            }
        )+
    };
}

macro_rules! view_choice {
    ($name:ident $markers:tt $($variant:ident: $kind:ident,)+) => {
        view_enum!($name $markers $($variant),+);
        impl<'t> AstNode<'t> for $name<'t> {
            #[inline]
            fn can_cast(kind: SyntaxKind) -> bool { matches!(kind, $($kind)|+) }
            #[inline]
            fn cast(syntax: Node<'t>) -> Option<Self> {
                let res = match syntax.kind() {
                    $($kind => $name::$variant($variant { syntax }),)+
                    _ => return None,
                };
                Some(res)
            }
            #[inline]
            fn syntax(&self) -> Node<'t> {
                match self {
                    $($name::$variant(it) => it.syntax,)+
                }
            }
        }
    };
}

macro_rules! view_any {
    ($name:ident $marker:ident $($variant:ident: $kind:ident,)+) => {
        view_wrapper!($name, [$marker]);
        impl<'t> $name<'t> {
            #[inline]
            pub fn new<T: view::$marker<'t>>(node: T) -> $name<'t> {
                $name { syntax: node.syntax() }
            }
        }
        impl<'t> AstNode<'t> for $name<'t> {
            #[inline]
            fn can_cast(kind: SyntaxKind) -> bool { matches!(kind, $($kind)|+) }
            #[inline]
            fn cast(syntax: Node<'t>) -> Option<Self> {
                Self::can_cast(syntax.kind()).then_some($name { syntax })
            }
            #[inline]
            fn syntax(&self) -> Node<'t> { self.syntax }
        }
        $(
            impl<'t> From<$variant<'t>> for $name<'t> {
                #[inline]
                fn from(node: $variant<'t>) -> $name<'t> { $name { syntax: node.syntax } }
            }
        )+
    };
}

syntax_nodes!(view_node, view_choice, view_any);
view_enum!(Stmt [] ExprStmt, Item, LetStmt);

impl<'t> UnionType<'t> {
    /// The members, as written (`#![blaze::error_unions]`).
    #[inline]
    pub fn types(self) -> AstChildren<'t, Type<'t>> { support::children(self.syntax) }
}

impl<'t> RecordType<'t> {
    /// The fields, as written (`#![blaze::records]`).
    #[inline]
    pub fn record_field_list(self) -> Option<RecordFieldList<'t>> { support::child(self.syntax) }
}
