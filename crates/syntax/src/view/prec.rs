//! Precedence of expression views, `ast/prec.rs` on views: when an expression needs
//! parentheses where it stands or where it would replace another.

use crate::util::always;

use crate::{
    T, match_ast,
    view::{self as ast, AstNode, BinaryOp, Expr, HasArgList, Node, RangeItem, Token},
};

pub use crate::ast::prec::{ExprPrecedence, Fixity};

use crate::ast::prec::{binary_precedence, expression_parens, expression_precedence};

pub fn precedence(expr: Expr<'_>) -> ExprPrecedence {
    expr.precedence()
}

fn check_ancestry(ancestor: Node<'_>, descendent: Node<'_>) -> bool {
    if ancestor.text_range().contains_range(descendent.text_range())
        && descendent.ancestors().any(|anc| anc == ancestor)
    {
        return true;
    }
    always!(false, "{} is not an ancestor of {}", ancestor, descendent)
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
    expression_parens!(Node<'t>, Expr<'_>);

    fn needs_parens_in_stmt(self, stmt: Option<ast::Stmt<'t>>) -> bool {
        use Expr::*;

        // Prevent false-positives in cases like `fn x() -> u8 { ({ 0 } + 1) }`,
        // `{ { 0 } + 1 }` won't parse -- `{ 0 }` would be parsed as a self-contained stmt,
        // leaving `+ 1` as a parse error.
        let mut innermost = self;
        loop {
            let next = match innermost {
                BinExpr(e) => e.lhs(),
                CallExpr(e) => e.expr(),
                CastExpr(e) => e.expr(),
                IndexExpr(e) => e.base(),
                _ => break,
            };

            if let Some(next) = next {
                innermost = next;
                if !innermost.requires_semi_to_be_stmt() {
                    return true;
                }
            } else {
                break;
            }
        }

        // Not every expression can be followed by `else` in the `let-else`
        if let Some(ast::Stmt::LetStmt(e)) = stmt
            && e.let_else().is_some()
        {
            match self {
                BinExpr(e)
                    if e.op_kind()
                        .map(|op| matches!(op, BinaryOp::LogicOp(_)))
                        .unwrap_or(false) =>
                {
                    return true;
                }
                _ if self.trailing_brace().is_some() => return true,
                _ => {}
            }
        }

        false
    }

    /// Expressions that syntactically contain an "exterior" struct literal i.e., not surrounded by any
    /// parens or other delimiters, e.g., `X { y: 1 }`, `X { y: 1 }.method()`, `foo == X { y: 1 }` and
    /// `X { y: 1 } == foo` all do, but `(X { y: 1 }) == foo` does not.
    fn contains_exterior_struct_lit(self) -> bool {
        use Expr::*;

        let mut worklist = blaze_mem::scratch::Scratch::new();
        let worklist = worklist.take();
        let mut next = Some(self);
        while let Some(curr) = next.or_else(|| worklist.pop()) {
            next = match curr {
                RecordExpr(..) => return true,

                // X { y: 1 } + X { y: 2 }
                BinExpr(e) => match (e.lhs(), e.rhs()) {
                    (Some(lhs), Some(rhs)) => {
                        worklist.push(rhs);
                        Some(lhs)
                    }
                    (Some(child), None) | (None, Some(child)) => Some(child),
                    (None, None) => None,
                },

                // `&X { y: 1 }`, `X { y: 1 }.y`, `X { y: 1 }.bar(...)`, etc
                IndexExpr(e) => e.base(),
                AwaitExpr(e) => e.expr(),
                PrefixExpr(e) => e.expr(),
                CastExpr(e) => e.expr(),
                FieldExpr(e) => e.expr(),
                MethodCallExpr(e) => e.receiver(),

                _ => None,
            };
        }
        false
    }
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
