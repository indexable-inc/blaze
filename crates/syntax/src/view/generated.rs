//! Borrowed syntax wrappers and the nested statement cast.
#[rustfmt::skip]
pub(crate) mod nodes;
#[rustfmt::skip]
pub(crate) mod tokens;

use crate::{
    SyntaxKind::{self, EXPR_STMT, LET_STMT},
    view::{AstNode, Node},
};

use nodes::{ExprStmt, Item, LetStmt, Stmt};

// Stmt is the only nested enum, so it's easier to just hand-write it
impl<'t> AstNode<'t> for Stmt<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, LET_STMT | EXPR_STMT) || Item::can_cast(kind)
    }

    fn cast(syntax: Node<'t>) -> Option<Self> {
        let kind = syntax.kind();
        if kind == LET_STMT {
            Some(Stmt::LetStmt(LetStmt { syntax }))
        } else if kind == EXPR_STMT {
            Some(Stmt::ExprStmt(ExprStmt { syntax }))
        } else {
            Item::cast(syntax).map(Stmt::Item)
        }
    }

    fn syntax(&self) -> Node<'t> {
        match self {
            Stmt::LetStmt(it) => it.syntax,
            Stmt::ExprStmt(it) => it.syntax,
            Stmt::Item(it) => it.syntax(),
        }
    }
}
