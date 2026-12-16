//! Precedence of expression views, `ast/prec.rs` on views: when an expression needs
//! parentheses where it stands or where it would replace another.

use crate::{
    T, match_ast,
    view::{self as ast, AstNode, BinaryOp, Expr, HasArgList, Node, RangeItem, Token},
};

pub use crate::ast::prec::{ExprPrecedence, Fixity};

use crate::ast::prec::{binary_precedence, expression_parens, expression_precedence};

pub fn precedence(expr: Expr<'_>) -> ExprPrecedence {
    expr.precedence()
}

/// The first token after `node` that is not trivia.
fn next_token_of(node: Node<'_>) -> Option<Token<'_>> {
    let mut token = node.last_token()?.next_token()?;
    while token.kind().is_trivia() {
        token = token.next_token()?;
    }
    Some(token)
}

impl<'t> Expr<'t> {
    expression_precedence!();
    expression_parens!(Node<'t>, Expr<'_>, ast::Stmt<'t>);
}

impl<'t> ast::Type<'t> {
    pub fn needs_parens_in(self, parent: Node<'t>) -> bool {
        if !matches!(self, ast::Type::DynTraitType(_) | ast::Type::ImplTraitType(_)) {
            return false;
        }
        let kind = parent.kind();
        ast::CastExpr::can_cast(kind)
            || ast::RefType::can_cast(kind)
            || ast::PtrType::can_cast(kind)
    }
}
