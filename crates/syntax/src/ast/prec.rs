//! Precedence representation.

use crate::util::always;

use crate::{
    AstNode, Direction, SyntaxNode, T,
    algo::skip_trivia_token,
    ast::{self, BinaryOp, Expr, HasArgList, RangeItem},
    match_ast,
};

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub enum ExprPrecedence {
    // return, break, continue, yield, yeet, become (with or without value)
    Jump,
    // = += -= *= /= %= &= |= ^= <<= >>=
    Assign,
    // .. ..=
    Range,
    // ||
    LOr,
    // &&
    LAnd,
    // == != < > <= >=
    Compare,
    // ?:
    Coalesce,
    // |>
    Pipe,
    // |
    BitOr,
    // ^
    BitXor,
    // &
    BitAnd,
    // << >>
    Shift,
    // + -
    Sum,
    // * / %
    Product,
    // as
    Cast,
    // unary - * ! & &mut
    Prefix,
    // function calls, array indexing, field expressions, method calls
    Postfix,
    // paths, loops,
    Unambiguous,
}

impl ExprPrecedence {
    pub fn needs_parentheses_in(self, other: ExprPrecedence) -> bool {
        match other {
            ExprPrecedence::Unambiguous => false,
            // postfix ops have higher precedence than any other operator, so we need to wrap
            // any inner expression that is below
            ExprPrecedence::Postfix => self < ExprPrecedence::Postfix,
            // We need to wrap all binary like things, thats everything below prefix except for
            // jumps (as those are prefix operations as well)
            ExprPrecedence::Prefix => ExprPrecedence::Jump < self && self < ExprPrecedence::Prefix,
            parent => self <= parent,
        }
    }
}

#[derive(PartialEq, Debug)]
pub enum Fixity {
    /// The operator is left-associative
    Left,
    /// The operator is right-associative
    Right,
    /// The operator is not associative
    None,
}

// A single row per binary operator keeps its precedence and Pratt powers in sync.
pub(crate) fn binary_precedence(op: Option<BinaryOp>) -> (ExprPrecedence, (u8, u8)) {
    use ast::{ArithOp::*, BinaryOp::*, LogicOp::*};
    use ExprPrecedence as P;

    match op {
        None => (P::Unambiguous, (0, 0)),
        Some(Assignment { .. }) => (P::Assign, (4, 3)),
        Some(LogicOp(Or)) => (P::LOr, (7, 8)),
        Some(LogicOp(And)) => (P::LAnd, (9, 10)),
        Some(CmpOp(_)) => (P::Compare, (11, 11)),
        Some(Coalesce) => (P::Coalesce, (14, 13)),
        Some(Pipe) => (P::Pipe, (15, 16)),
        Some(ArithOp(BitOr)) => (P::BitOr, (17, 18)),
        Some(ArithOp(BitXor)) => (P::BitXor, (19, 20)),
        Some(ArithOp(BitAnd)) => (P::BitAnd, (21, 22)),
        Some(ArithOp(Shl | Shr)) => (P::Shift, (23, 24)),
        Some(ArithOp(Add | Sub)) => (P::Sum, (25, 26)),
        Some(ArithOp(Mul | Div | Rem)) => (P::Product, (27, 28)),
    }
}

// Both modules import their own expression types as `ast`. Handles take &self,
// while copyable views take self. Keep the exhaustive expression matches shared.
macro_rules! expression_precedence {
    ($($borrow:tt)?) => {
        pub fn precedence($($borrow)? self) -> ExprPrecedence {
            match self {
                Expr::ClosureExpr(closure) => match closure.ret_type() {
                    None => ExprPrecedence::Jump,
                    Some(_) => ExprPrecedence::Unambiguous,
                },

                Expr::BreakExpr(_)
                | Expr::BecomeExpr(_)
                | Expr::ReturnExpr(_)
                | Expr::YeetExpr(_)
                | Expr::YieldExpr(_)
                | Expr::ContinueExpr(_) => ExprPrecedence::Jump,

                Expr::RangeExpr(..) => ExprPrecedence::Range,

                Expr::BinExpr(e) => binary_precedence(e.op_kind()).0,
                Expr::CastExpr(_) => ExprPrecedence::Cast,

                Expr::LetExpr(_) | Expr::PrefixExpr(_) | Expr::RefExpr(_) => ExprPrecedence::Prefix,

                Expr::AwaitExpr(_)
                | Expr::CallExpr(_)
                | Expr::FieldExpr(_)
                | Expr::IndexExpr(_)
                | Expr::MethodCallExpr(_)
                | Expr::TryExpr(_) => ExprPrecedence::Postfix,

                Expr::ArrayExpr(_)
                | Expr::AsmExpr(_)
                | Expr::BlockExpr(_)
                | Expr::ForExpr(_)
                | Expr::FormatArgsExpr(_)
                | Expr::IfExpr(_)
                | Expr::Literal(_)
                | Expr::LoopExpr(_)
                | Expr::MacroExpr(_)
                | Expr::MatchExpr(_)
                | Expr::OffsetOfExpr(_)
                | Expr::ParenExpr(_)
                | Expr::PathExpr(_)
                | Expr::RecordExpr(_)
                | Expr::TupleExpr(_)
                | Expr::UnderscoreExpr(_)
                | Expr::WhileExpr(_)
                | Expr::IncludeBytesExpr(_)
                | Expr::CfgPredExpr(_)
                | Expr::UnsafeBinderCastExpr(_) => ExprPrecedence::Unambiguous,
            }
        }

        /// Returns left and right so-called "binding powers" of this expression.
        fn binding_power($($borrow)? self) -> (u8, u8) {
            use Expr::*;

            match self {
                // (0, 0)   -- paren-like/nullary
                // (0, N)   -- prefix
                // (N, 0)   -- postfix
                // (N, N)   -- infix, requires parens
                // (N, N+1) -- infix, left to right associative
                // (N+1, N) -- infix, right to left associative
                // N is odd
                //
                ContinueExpr(_) => (0, 0),

                ClosureExpr(_) | ReturnExpr(_) | BecomeExpr(_) | YieldExpr(_) | YeetExpr(_)
                | BreakExpr(_) | OffsetOfExpr(_) | FormatArgsExpr(_) | AsmExpr(_) => (0, 1),

                RangeExpr(_) => (5, 5),

                BinExpr(e) => binary_precedence(e.op_kind()).1,

                CastExpr(_) => (29, 30),

                RefExpr(_) | LetExpr(_) | PrefixExpr(_) => (0, 31),

                AwaitExpr(_) | CallExpr(_) | MethodCallExpr(_) | IndexExpr(_) | TryExpr(_)
                | MacroExpr(_) => (33, 0),

                FieldExpr(_) => (35, 36),

                ArrayExpr(_)
                | TupleExpr(_)
                | Literal(_)
                | PathExpr(_)
                | ParenExpr(_)
                | IfExpr(_)
                | WhileExpr(_)
                | ForExpr(_)
                | LoopExpr(_)
                | MatchExpr(_)
                | BlockExpr(_)
                | RecordExpr(_)
                | UnderscoreExpr(_)
                | IncludeBytesExpr(_)
                | CfgPredExpr(_)
                | UnsafeBinderCastExpr(_) => (0, 0),
            }
        }

        fn is_paren_like($($borrow)? self) -> bool {
            matches!(self.binding_power(), (0, 0))
        }

        fn is_prefix($($borrow)? self) -> bool {
            matches!(self.binding_power(), (0, 1..))
        }

        fn is_postfix($($borrow)? self) -> bool {
            matches!(self.binding_power(), (1.., 0))
        }

        /// Returns `true` if this expression can't be a standalone statement.
        fn requires_semi_to_be_stmt($($borrow)? self) -> bool {
            use Expr::*;
            !matches!(
                self,
                IfExpr(..) | MatchExpr(..) | BlockExpr(..) | WhileExpr(..) | LoopExpr(..) | ForExpr(..)
            )
        }

        /// Returns true if self is one of `return`, `break`, `continue` or `yield` with **no associated value**.
        pub fn is_ret_like_with_no_value($($borrow)? self) -> bool {
            use Expr::*;

            match self {
                ReturnExpr(e) => e.expr().is_none(),
                BreakExpr(e) => e.expr().is_none(),
                ContinueExpr(_) => true,
                YieldExpr(e) => e.expr().is_none(),
                BecomeExpr(e) => e.expr().is_none(),
                _ => false,
            }
        }

        fn child_is_followed_by_a_block($($borrow)? self) -> bool {
            use Expr::*;

            match self {
                ArrayExpr(_)
                | AwaitExpr(_)
                | BlockExpr(_)
                | CallExpr(_)
                | CastExpr(_)
                | ClosureExpr(_)
                | FieldExpr(_)
                | IndexExpr(_)
                | Literal(_)
                | LoopExpr(_)
                | MacroExpr(_)
                | MethodCallExpr(_)
                | ParenExpr(_)
                | PathExpr(_)
                | RecordExpr(_)
                | TryExpr(_)
                | TupleExpr(_)
                | UnderscoreExpr(_)
                | OffsetOfExpr(_)
                | FormatArgsExpr(_)
                | AsmExpr(_)
                | CfgPredExpr(_)
                | UnsafeBinderCastExpr(_) => false,

                // For BinExpr and RangeExpr this is technically wrong -- the child can be on the left...
                BinExpr(_) | RangeExpr(_) | BreakExpr(_) | ContinueExpr(_) | PrefixExpr(_)
                | RefExpr(_) | ReturnExpr(_) | BecomeExpr(_) | YieldExpr(_) | YeetExpr(_)
                | LetExpr(_) => self
                    .syntax()
                    .parent()
                    .and_then(Expr::cast)
                    .map(|e| e.child_is_followed_by_a_block())
                    .unwrap_or(false),

                ForExpr(_) | IfExpr(_) | MatchExpr(_) | WhileExpr(_) | IncludeBytesExpr(_) => true,
            }
        }

        fn contains_let_expr($($borrow)? self) -> bool {
            use Expr::*;

            match self {
                LetExpr(_) => true,
                BinExpr(e) => {
                    // if we find something other than a `&&`, then this can't be a let chain
                    e.op_kind() == Some(ast::BinaryOp::LogicOp(ast::LogicOp::And))
                        && (e.lhs().is_none_or(|it| it.contains_let_expr())
                            || e.rhs().is_none_or(|it| it.contains_let_expr()))
                }
                _ => false,
            }
        }
    };
}
pub(crate) use expression_precedence;

macro_rules! expression_parens {
    ($node:ty, $expr:ty $(, $borrow:tt)?) => {
        // Implementation is based on
        // - https://doc.rust-lang.org/reference/expressions.html#expression-precedence
        // - https://matklad.github.io/2020/04/13/simple-but-powerful-pratt-parsing.html
        // - rustc source, including, but not limited to
        //   - https://github.com/rust-lang/rust/blob/b6852428a8ea9728369b64b9964cad8e258403d3/compiler/rustc_ast/src/util/parser.rs#L296

        /// Returns `true` if `self` would need to be wrapped in parentheses given that its parent is `parent`.
        pub fn needs_parens_in($($borrow)? self, parent: $node) -> bool {
            self.needs_parens_in_place_of(parent, self.syntax())
        }

        /// Returns `true` if `self` would need to be wrapped in parentheses if it replaces `place_of`
        /// given that `place_of`'s parent is `parent`.
        pub fn needs_parens_in_place_of($($borrow)? self, parent: $node, place_of: $node) -> bool {
            if !check_ancestry(parent, place_of) {
                return false;
            }

            match_ast! {
                match parent {
                    ast::Expr(e) => self.needs_parens_in_expr($($borrow)? e, place_of),
                    ast::Stmt(e) => self.needs_parens_in_stmt(Some($($borrow)? e)),
                    ast::StmtList(_) => self.needs_parens_in_stmt(None),
                    ast::ArgList(_) => false,
                    ast::MatchArm(_) => false,
                    _ => false,
                }
            }
        }

        /// If an expression ends with `}`, returns the innermost expression ending in this `}`.
        fn trailing_brace(mut self) -> Option<Self> {
            use Expr::*;

            loop {
                let rhs = match self {
                    RefExpr(e) => e.expr(),
                    BinExpr(e) => e.rhs(),
                    BreakExpr(e) => e.expr(),
                    LetExpr(e) => e.expr(),
                    RangeExpr(e) => e.end(),
                    ReturnExpr(e) => e.expr(),
                    PrefixExpr(e) => e.expr(),
                    YieldExpr(e) => e.expr(),
                    ClosureExpr(e) => e.body(),

                    BlockExpr(..) | ForExpr(..) | IfExpr(..) | LoopExpr(..) | MatchExpr(..)
                    | RecordExpr(..) | WhileExpr(..) => break Some(self),
                    _ => break None,
                };

                self = rhs?;
            }
        }

        fn needs_parens_in_expr(
            $($borrow)? self,
            parent: $($borrow)? Self,
            place_of: $node,
        ) -> bool {
            // Parentheses are necessary when calling a function-like pointer that is a member of a struct or union
            // (e.g. `(a.f)()`).
            let is_parent_call_expr = matches!(parent, ast::Expr::CallExpr(_));
            let is_field_expr = matches!(self, ast::Expr::FieldExpr(_));
            if is_parent_call_expr && is_field_expr {
                return true;
            }
            let place_of_parent = || {
                place_of.ancestors().find(|it| {
                    it.parent().is_none_or(|p| $($borrow)? p == parent.syntax())
                })
            };

            // Special-case block weirdness
            if parent.child_is_followed_by_a_block() {
                use Expr::*;
                match self {
                    // Cases like `if return {}` (need parens or else `{}` is returned, instead of being `if`'s body)
                    ReturnExpr(e) if e.expr().is_none() => return true,
                    BreakExpr(e) if e.expr().is_none() => return true,
                    YieldExpr(e) if e.expr().is_none() => return true,

                    // Same but with `..{}`
                    RangeExpr(e) if matches!(e.end(), Some(BlockExpr(..))) => return true,

                    // Similarly with struct literals, e.g. `if S{} == 1 {}`
                    _ if self.contains_exterior_struct_lit() => return true,
                    _ => {}
                }
            }

            // Special-case `return.f()`
            if self.is_ret_like_with_no_value() && parent.is_postfix() {
                return false;
            }

            // Keep parens when a ret-like expr is followed by `||` or `&&`.
            // For `||`, removing parens could reparse as `<ret-like> || <closure>`.
            // For `&&`, we avoid introducing `<ret-like> && <expr>` into a binary chain.

            if self.precedence() == ExprPrecedence::Jump
                && let Some(node) = place_of_parent()
                && let Some(next) = next_token_of($($borrow)? node)
                && matches!(next.kind(), T![||] | T![&&])
            {
                return true;
            }

            // Special-case `2 as x < 3`
            if let ast::Expr::CastExpr(it) = self
                && let Some(ty) = it.ty()
                && ty.syntax().last_token().and_then(|it| ast::NameLike::cast(it.parent()?)).is_some()
                && let Some(node) = place_of_parent()
                && let Some(next) = next_token_of($($borrow)? node)
                && matches!(next.kind(), T![<] | T![<<])
            {
                return true;
            }

            if self.is_paren_like()
                || parent.is_paren_like()
                || self.is_prefix()
                    && (parent.is_prefix()
                        || !self.is_ordered_before_parent_in_place_of(parent, place_of))
                || self.is_postfix()
                    && (parent.is_postfix()
                        || self.is_ordered_before_parent_in_place_of(parent, place_of))
            {
                return false;
            }

            // Special-case `cond && <let-chain>`
            if let ast::Expr::BinExpr(parent) = parent
                && parent.op_kind() == Some(ast::BinaryOp::LogicOp(ast::LogicOp::And))
                && self.contains_let_expr()
            {
                return false;
            }

            let (left, right, inv) = match self.is_ordered_before_parent_in_place_of(parent, place_of) {
                true => (self, parent, false),
                false => (parent, self, true),
            };

            let (_, left_right_bp) = left.binding_power();
            let (right_left_bp, _) = right.binding_power();

            (left_right_bp < right_left_bp) ^ inv
        }

        fn is_ordered_before_parent_in_place_of(
            $($borrow)? self,
            parent: $($borrow)? Self,
            place_of: $node,
        ) -> bool {
            use Expr::*;
            use syntax_tree::TextSize;

            let self_range = self.syntax().text_range();
            let place_of_range = place_of.text_range();

            let self_order_adjusted = order(self) - self_range.start() + place_of_range.start();

            let parent_order = order(parent);
            let parent_order_adjusted = if parent_order <= place_of_range.start() {
                parent_order
            } else if parent_order >= place_of_range.end() {
                parent_order - place_of_range.len() + self_range.len()
            } else {
                return false;
            };

            return self_order_adjusted < parent_order_adjusted;

            /// Returns text range that can be used to compare two expression for order (which goes first).
            fn order(this: $expr) -> TextSize {
                // For non-paren-like operators: get the operator itself
                let token = match this {
                    RangeExpr(e) => e.op_token(),
                    BinExpr(e) => e.op_token(),
                    CastExpr(e) => e.as_token(),
                    FieldExpr(e) => e.dot_token(),
                    AwaitExpr(e) => e.dot_token(),
                    BreakExpr(e) => e.break_token(),
                    CallExpr(e) => e.arg_list().and_then(|args| args.l_paren_token()),
                    ClosureExpr(e) => e.param_list().and_then(|params| params.l_paren_token()),
                    ContinueExpr(e) => e.continue_token(),
                    IndexExpr(e) => e.l_brack_token(),
                    MethodCallExpr(e) => e.dot_token(),
                    PrefixExpr(e) => e.op_token(),
                    RefExpr(e) => e.amp_token(),
                    ReturnExpr(e) => e.return_token(),
                    BecomeExpr(e) => e.become_token(),
                    TryExpr(e) => e.question_mark_token(),
                    YieldExpr(e) => e.yield_token(),
                    YeetExpr(e) => e.do_token(),
                    LetExpr(e) => e.let_token(),
                    OffsetOfExpr(e) => e.builtin_token(),
                    FormatArgsExpr(e) => e.builtin_token(),
                    AsmExpr(e) => e.builtin_token(),
                    ArrayExpr(_)
                    | TupleExpr(_)
                    | Literal(_)
                    | PathExpr(_)
                    | ParenExpr(_)
                    | IfExpr(_)
                    | WhileExpr(_)
                    | ForExpr(_)
                    | LoopExpr(_)
                    | MatchExpr(_)
                    | BlockExpr(_)
                    | RecordExpr(_)
                    | UnderscoreExpr(_)
                    | MacroExpr(_)
                    | IncludeBytesExpr(_)
                    | CfgPredExpr(_)
                    | UnsafeBinderCastExpr(_) => None,
                };

                token.map(|t| t.text_range()).unwrap_or_else(|| this.syntax().text_range()).start()
            }
        }
    };
}
pub(crate) use expression_parens;

pub fn precedence(expr: &ast::Expr) -> ExprPrecedence {
    expr.precedence()
}

fn check_ancestry(ancestor: &SyntaxNode, descendent: &SyntaxNode) -> bool {
    let bail = || always!(false, "{} is not an ancestor of {}", ancestor, descendent);

    if !ancestor.text_range().contains_range(descendent.text_range()) {
        return bail();
    }

    for anc in descendent.ancestors() {
        if anc == *ancestor {
            return true;
        }
    }

    bail()
}

fn next_token_of(node: &SyntaxNode) -> Option<ast::SyntaxToken> {
    let last = node.last_token()?;
    skip_trivia_token(last.next_token()?, Direction::Next)
}

impl Expr {
    expression_precedence!(&);
    expression_parens!(&SyntaxNode, &Expr, &);

    fn needs_parens_in_stmt(&self, stmt: Option<&ast::Stmt>) -> bool {
        use Expr::*;

        // Prevent false-positives in cases like `fn x() -> u8 { ({ 0 } + 1) }`,
        // `{ { 0 } + 1 }` won't parse -- `{ 0 }` would be parsed as a self-contained stmt,
        // leaving `+ 1` as a parse error.
        let mut innermost = self.clone();
        loop {
            let next = match &innermost {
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
                _ if self.clone().trailing_brace().is_some() => return true,
                _ => {}
            }
        }

        false
    }

    /// Expressions that syntactically contain an "exterior" struct literal i.e., not surrounded by any
    /// parens or other delimiters, e.g., `X { y: 1 }`, `X { y: 1 }.method()`, `foo == X { y: 1 }` and
    /// `X { y: 1 } == foo` all do, but `(X { y: 1 }) == foo` does not.
    fn contains_exterior_struct_lit(&self) -> bool {
        fn children(expr: &Expr) -> Result<(Option<Expr>, Option<Expr>), ()> {
            use Expr::*;
            match expr {
                RecordExpr(..) => Err(()),
                // X { y: 1 } + X { y: 2 }
                BinExpr(e) => Ok((e.lhs(), e.rhs())),
                // `&X { y: 1 }`, `X { y: 1 }.y`, `X { y: 1 }.bar(...)`, etc
                IndexExpr(e) => Ok((e.base(), None)),
                AwaitExpr(e) => Ok((e.expr(), None)),
                PrefixExpr(e) => Ok((e.expr(), None)),
                CastExpr(e) => Ok((e.expr(), None)),
                FieldExpr(e) => Ok((e.expr(), None)),
                MethodCallExpr(e) => Ok((e.receiver(), None)),
                _ => Ok((None, None)),
            }
        }

        let mut worklist = blaze_mem::scratch::Scratch::new();
        let worklist = worklist.take();
        let Ok((mut first, mut second)) = children(self) else {
            return true;
        };
        loop {
            let next = match (first, second) {
                (Some(lhs), Some(rhs)) => {
                    worklist.push(rhs);
                    Some(lhs)
                }
                (Some(child), None) | (None, Some(child)) => Some(child),
                (None, None) => None,
            };
            let Some(curr) = next.or_else(|| worklist.pop()) else {
                return false;
            };
            let Ok(pair) = children(&curr) else {
                return true;
            };
            (first, second) = pair;
        }
    }
}

impl ast::Type {
    pub fn needs_parens_in(&self, parent: &SyntaxNode) -> bool {
        if !matches!(self, ast::Type::DynTraitType(_) | ast::Type::ImplTraitType(_)) {
            return false;
        }
        let kind = parent.kind();
        ast::CastExpr::can_cast(kind)
            || ast::RefType::can_cast(kind)
            || ast::PtrType::can_cast(kind)
    }
}
