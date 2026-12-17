//! Precedence representation.

use crate::{
    AstNode, Direction, SyntaxKind, SyntaxNode,
    algo::skip_trivia_token,
    ast::{self, BinaryOp, Expr, HasArgList, RangeItem},
};
use crate::ast::Expr::{
    ArrayExpr, AsmExpr, AwaitExpr, BecomeExpr, BinExpr, BlockExpr, BreakExpr, CallExpr, CastExpr,
    CfgPredExpr, ClosureExpr, ContinueExpr, FieldExpr, ForExpr, FormatArgsExpr, IfExpr,
    IncludeBytesExpr, IndexExpr, LetExpr, Literal, LoopExpr, MacroExpr, MatchExpr, MethodCallExpr,
    OffsetOfExpr, ParenExpr, PathExpr, PrefixExpr, RangeExpr, RecordExpr, RefExpr, ReturnExpr,
    TryExpr, TupleExpr, UnderscoreExpr, UnsafeBinderCastExpr, WhileExpr, YeetExpr, YieldExpr,
};

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub enum ExprPrecedence {
    // return, break, continue, yield, yeet, become (with or without value)
    Jump,
    // = += -= *= /= %= &= |= ^= <<= >>=
    Assign,
    // .. ..=
    Range,
    // |>
    Pipe,
    // ||
    LOr,
    // &&
    LAnd,
    // == != < > <= >=
    Compare,
    // ?:
    Coalesce,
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
            ExprPrecedence::Jump | ExprPrecedence::Assign | ExprPrecedence::Range
            | ExprPrecedence::Pipe | ExprPrecedence::LOr | ExprPrecedence::LAnd
            | ExprPrecedence::Compare | ExprPrecedence::Coalesce | ExprPrecedence::BitOr
            | ExprPrecedence::BitXor | ExprPrecedence::BitAnd | ExprPrecedence::Shift
            | ExprPrecedence::Sum | ExprPrecedence::Product | ExprPrecedence::Cast => self <= other,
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

pub(crate) const COMPARISON: (ExprPrecedence, (u8, u8)) = (ExprPrecedence::Compare, (13, 13));

// A single row per binary operator keeps its precedence and Pratt powers in sync.
pub(crate) fn binary_precedence(op: Option<BinaryOp>) -> (ExprPrecedence, (u8, u8)) {
    use ast::{
        ArithOp::{Add, BitAnd, BitOr, BitXor, Div, Mul, Rem, Shl, Shr, Sub},
        BinaryOp::{ArithOp, Assignment, CmpOp, Coalesce, LogicOp, Pipe},
        LogicOp::{And, Or},
    };
    use ExprPrecedence as P;

    match op {
        None => (P::Unambiguous, (0, 0)),
        Some(Assignment { .. }) => (P::Assign, (4, 3)),
        Some(Pipe) => (P::Pipe, (7, 8)),
        Some(LogicOp(Or)) => (P::LOr, (9, 10)),
        Some(LogicOp(And)) => (P::LAnd, (11, 12)),
        Some(CmpOp(_)) => COMPARISON,
        Some(Coalesce) => (P::Coalesce, (16, 15)),
        Some(ArithOp(BitOr)) => (P::BitOr, (17, 18)),
        Some(ArithOp(BitXor)) => (P::BitXor, (19, 20)),
        Some(ArithOp(BitAnd)) => (P::BitAnd, (21, 22)),
        Some(ArithOp(Shl | Shr)) => (P::Shift, (23, 24)),
        Some(ArithOp(Add | Sub)) => (P::Sum, (25, 26)),
        Some(ArithOp(Mul | Div | Rem)) => (P::Product, (27, 28)),
    }
}

pub fn precedence(expr: &ast::Expr) -> ExprPrecedence {
    expr.precedence()
}

fn next_token_of(node: &SyntaxNode) -> Option<ast::SyntaxToken> {
    let last = node.last_token()?;
    skip_trivia_token(last.next_token()?, Direction::Next)
}

impl Expr {
    pub fn precedence(&self) -> ExprPrecedence {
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
            Expr::MatchExpr(e) if e.pipe_gt_token().is_some() => ExprPrecedence::Pipe,
            Expr::MatchExpr(e) if e.is_postfix() => ExprPrecedence::Postfix,
            Expr::CastExpr(_) => ExprPrecedence::Cast,

            Expr::LetExpr(e) if e.is_token().is_some() => COMPARISON.0,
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
    fn binding_power(&self) -> (u8, u8) {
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
            MatchExpr(e) if e.pipe_gt_token().is_some() => binary_precedence(Some(BinaryOp::Pipe)).1,
            MatchExpr(e) if e.is_postfix() => (33, 0),

            CastExpr(_) => (29, 30),

            LetExpr(e) if e.is_token().is_some() => COMPARISON.1,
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

    fn is_paren_like(&self) -> bool {
        matches!(self.binding_power(), (0, 0))
    }

    fn is_prefix(&self) -> bool {
        matches!(self.binding_power(), (0, 1..))
    }

    fn is_postfix(&self) -> bool {
        matches!(self.binding_power(), (1.., 0))
    }

    /// Returns true if self is one of `return`, `break`, `continue` or `yield` with **no associated value**.
    pub fn is_ret_like_with_no_value(&self) -> bool {
        match self {
            ReturnExpr(e) => e.expr().is_none(),
            BreakExpr(e) => e.expr().is_none(),
            ContinueExpr(_) => true,
            YieldExpr(e) => e.expr().is_none(),
            BecomeExpr(e) => e.expr().is_none(),
            YeetExpr(e) => e.expr().is_none(),
            ArrayExpr(_) | AsmExpr(_) | AwaitExpr(_) | BinExpr(_) | BlockExpr(_)
            | CallExpr(_) | CastExpr(_) | CfgPredExpr(_) | ClosureExpr(_) | FieldExpr(_)
            | ForExpr(_) | FormatArgsExpr(_) | IfExpr(_) | IncludeBytesExpr(_)
            | IndexExpr(_) | LetExpr(_) | Literal(_) | LoopExpr(_) | MacroExpr(_)
            | MatchExpr(_) | MethodCallExpr(_) | OffsetOfExpr(_) | ParenExpr(_)
            | PathExpr(_) | PrefixExpr(_) | RangeExpr(_) | RecordExpr(_) | RefExpr(_)
            | TryExpr(_) | TupleExpr(_) | UnderscoreExpr(_) | UnsafeBinderCastExpr(_)
            | WhileExpr(_) => false,
        }
    }

    fn child_is_followed_by_a_block(
        &self,
        mut place: syntax_tree::TextRange,
    ) -> bool {
        let mut current = self.clone();
        loop {
            match current {
                MatchExpr(_) if !current.is_block_like() => {}
                ForExpr(_) | IfExpr(_) | MatchExpr(_) | WhileExpr(_) => return true,
                BinExpr(_) | RangeExpr(_) | BreakExpr(_) | ContinueExpr(_) | PrefixExpr(_)
                | RefExpr(_) | ReturnExpr(_) | BecomeExpr(_) | YieldExpr(_) | YeetExpr(_)
                | LetExpr(_) | AwaitExpr(_) | CallExpr(_) | CastExpr(_) | FieldExpr(_)
                | MethodCallExpr(_) | TryExpr(_) => {}
                IndexExpr(ref index) => {
                    // Only the base is exterior. Brackets protect the index.
                    if !index.base().map_or(false, |base| {
                        base.syntax().text_range().contains_range(place)
                    }) {
                        return false;
                    }
                }
                ArrayExpr(_) | AsmExpr(_) | BlockExpr(_) | CfgPredExpr(_) | ClosureExpr(_)
                | FormatArgsExpr(_) | IncludeBytesExpr(_) | Literal(_)
                | LoopExpr(_) | MacroExpr(_) | OffsetOfExpr(_)
                | ParenExpr(_) | PathExpr(_) | RecordExpr(_) | TupleExpr(_)
                | UnderscoreExpr(_) | UnsafeBinderCastExpr(_) => return false,
            }
            place = current.syntax().text_range();
            let Some(parent) = current.syntax().parent().and_then(Expr::cast) else {
                return false;
            };
            current = parent;
        }
    }

    fn contains_let_expr(&self) -> bool {
        let mut pending = blaze_mem::scratch::Scratch::new();
        let pending = pending.take();
        pending.push(self.clone());
        while let Some(current) = pending.pop() {
            if matches!(&current, Expr::LetExpr(e) if e.is_token().is_none()) {
                return true;
            }
            if let Expr::BinExpr(bin) = current {
                if bin.op_kind() == Some(ast::BinaryOp::LogicOp(ast::LogicOp::And)) {
                    let (Some(lhs), Some(rhs)) = bin.sub_exprs() else {
                        return true;
                    };
                    pending.push(rhs);
                    pending.push(lhs);
                }
            }
        }
        false
    }

    // Implementation is based on
    // - https://doc.rust-lang.org/reference/expressions.html#expression-precedence
    // - https://matklad.github.io/2020/04/13/simple-but-powerful-pratt-parsing.html
    // - rustc source, including, but not limited to
    //   - https://github.com/rust-lang/rust/blob/b6852428a8ea9728369b64b9964cad8e258403d3/compiler/rustc_ast/src/util/parser.rs#L296

    /// Returns `true` if `self` would need to be wrapped in parentheses given that its parent is `parent`.
    pub fn needs_parens_in(&self, parent: &SyntaxNode) -> bool {
        self.needs_parens_in_place_of(parent, self.syntax())
    }

    /// Returns `true` if `self` would need to be wrapped in parentheses if it replaces `place_of`
    /// given that `place_of`'s parent is `parent`.
    pub fn needs_parens_in_place_of(&self, parent: &SyntaxNode, place_of: &SyntaxNode) -> bool {
        // A stale placement has no reliable binding context. Keep the parens.
        if !parent.text_range().contains_range(place_of.text_range())
            || !place_of.ancestors().skip(1).any(|anc| &anc == parent)
        {
            return true;
        }

        if let Some(expr) = ast::Expr::cast(parent.clone()) {
            self.needs_parens_in_expr(&expr, place_of)
        } else if let Some(stmt) = ast::Stmt::cast(parent.clone()) {
            self.needs_parens_in_stmt(Some(&stmt))
        } else {
            ast::StmtList::can_cast(parent.kind()) && self.needs_parens_in_stmt(None)
        }
    }

    fn needs_parens_in_stmt(&self, stmt: Option<&ast::Stmt>) -> bool {
        // Prevent false-positives in cases like `fn x() -> u8 { ({ 0 } + 1) }`,
        // `{ { 0 } + 1 }` won't parse -- `{ 0 }` would be parsed as a self-contained stmt,
        // leaving `+ 1` as a parse error.
        let mut innermost = self.clone();
        loop {
            let next = match innermost {
                BinExpr(e) => e.lhs(),
                LetExpr(e) if e.is_token().is_some() => e.expr(),
                CallExpr(e) => e.expr(),
                CastExpr(e) => e.expr(),
                IndexExpr(e) => e.base(),
                ArrayExpr(_) | AsmExpr(_) | AwaitExpr(_) | BecomeExpr(_) | BlockExpr(_)
                | BreakExpr(_) | CfgPredExpr(_) | ClosureExpr(_) | ContinueExpr(_)
                | FieldExpr(_) | ForExpr(_) | FormatArgsExpr(_) | IfExpr(_)
                | IncludeBytesExpr(_) | LetExpr(_) | Literal(_) | LoopExpr(_) | MacroExpr(_)
                | MatchExpr(_) | MethodCallExpr(_) | OffsetOfExpr(_) | ParenExpr(_)
                | PathExpr(_) | PrefixExpr(_) | RangeExpr(_) | RecordExpr(_) | RefExpr(_)
                | ReturnExpr(_) | TryExpr(_) | TupleExpr(_) | UnderscoreExpr(_)
                | UnsafeBinderCastExpr(_) | WhileExpr(_) | YeetExpr(_) | YieldExpr(_) => break,
            };

            if let Some(next) = next {
                innermost = next;
                if innermost.is_block_like() {
                    return true;
                }
            } else {
                break;
            }
        }

        // Not every expression can be followed by `else` in the `let-else`
        if let Some(ast::Stmt::LetStmt(e)) = stmt {
            if e.let_else().is_some() {
                if let BinExpr(bin) = self {
                    if matches!(bin.op_kind(), Some(BinaryOp::LogicOp(_))) {
                        return true;
                    }
                }
                return self.syntax().last_token().map_or(false, |t| t.kind() == SyntaxKind::R_CURLY);
            }
        }
        false
    }

    /// Expressions that syntactically contain an "exterior" struct literal i.e., not surrounded by any
    /// parens or other delimiters, e.g., `X { y: 1 }`, `X { y: 1 }.method()`, `foo == X { y: 1 }` and
    /// `X { y: 1 } == foo` all do, but `(X { y: 1 }) == foo` does not.
    fn contains_exterior_struct_lit(&self) -> bool {
        let mut worklist = blaze_mem::scratch::Scratch::new();
        let worklist = worklist.take();
        let mut next = Some(self.clone());
        while let Some(curr) = next.or_else(|| worklist.pop()) {
            next = match curr {
                RecordExpr(..) => return true,

                // X { y: 1 } + X { y: 2 }
                BinExpr(e) => {
                    let (lhs, rhs) = e.sub_exprs();
                    if let Some(rhs) = rhs {
                        worklist.push(rhs);
                    }
                    lhs
                }
                RangeExpr(e) => match (e.start(), e.end()) {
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
                MatchExpr(e) if !curr.is_block_like() => e.expr(),
                MethodCallExpr(e) => e.receiver(),

                RefExpr(e) => e.expr(),
                TryExpr(e) => e.expr(),
                CallExpr(e) => e.expr(),
                LetExpr(e) => {
                    // An exterior `is` pattern competes with the following block for `{`.
                    if e.is_token().is_some()
                        && e.pat().is_some_and(|pat| {
                            pat.syntax()
                                .descendants()
                                .any(|node| node.kind() == SyntaxKind::RECORD_PAT)
                        })
                    {
                        return true;
                    }
                    e.expr()
                }
                ReturnExpr(e) => e.expr(),
                BecomeExpr(e) => e.expr(),
                YieldExpr(e) => e.expr(),
                YeetExpr(e) => e.expr(),
                BreakExpr(e) => e.expr(),
                ArrayExpr(_) | AsmExpr(_) | BlockExpr(_) | CfgPredExpr(_) | ClosureExpr(_)
                | ContinueExpr(_) | ForExpr(_) | FormatArgsExpr(_) | IfExpr(_)
                | IncludeBytesExpr(_) | Literal(_) | LoopExpr(_) | MacroExpr(_)
                | MatchExpr(_) | OffsetOfExpr(_) | ParenExpr(_) | PathExpr(_) | TupleExpr(_)
                | UnderscoreExpr(_) | UnsafeBinderCastExpr(_) | WhileExpr(_) => None,
            };
        }
        false
    }

    fn needs_parens_in_expr(
        &self,
        parent: &Self,
        place_of: &SyntaxNode,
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
                it.parent().map_or(true, |p| &p == parent.syntax())
            })
        };

        // Special-case block weirdness
        if parent.child_is_followed_by_a_block(place_of.text_range()) {
            if self.is_ret_like_with_no_value() || self.contains_exterior_struct_lit() {
                return true;
            }
            if let Expr::RangeExpr(e) = self {
                if matches!(e.end(), Some(Expr::BlockExpr(..))) {
                    return true;
                }
            }
        }

        // A dot starts a possible operand, even before `await` or `match`.
        // Only `continue` never attempts to parse an operand.
        if self.is_ret_like_with_no_value() && parent.is_postfix() {
            return (matches!(parent, Expr::CallExpr(_) | Expr::IndexExpr(_))
                || (matches!(parent, Expr::MatchExpr(_) | Expr::AwaitExpr(_) | Expr::MethodCallExpr(_))
                    && !matches!(self, Expr::ContinueExpr(_))))
                && self.is_ordered_before_parent_in_place_of(parent, place_of);
        }

        // Keep parens when a ret-like expr is followed by `||`, `|>` or `&&`.
        // A leading bar can start a closure in the jump's operand.
        // For `&&`, we avoid introducing `<ret-like> && <expr>` into a binary chain.

        let next_kind = || place_of_parent()
            .and_then(|node| next_token_of(&node))
            .map(|token| token.kind());
        if self.precedence() == ExprPrecedence::Jump
            && matches!(next_kind(), Some(SyntaxKind::PIPE2 | SyntaxKind::PIPE_GT | SyntaxKind::AMP2))
        {
            return true;
        }

        // A trailing cast absorbs `is PAT` into its type, and a trailing
        // `is PAT` absorbs a range into the pattern, even through binary chains.
        let parent_is_test = matches!(parent, LetExpr(e) if e.is_token().is_some());
        if parent_is_test || matches!(parent, RangeExpr(_)) {
            let mut end = self.clone();
            while let BinExpr(bin) = end {
                let Some(rhs) = bin.rhs() else { return true };
                end = rhs;
            }
            if (parent_is_test && matches!(end, CastExpr(_)))
                || (!parent_is_test && matches!(end, LetExpr(e) if e.is_token().is_some()))
            {
                return true;
            }
        }

        if parent_is_test {
            // The operand may start a statement or arm through an outer binary expression.
            let start = parent.syntax().text_range().start();
            if parent.syntax().ancestors()
                .take_while(|node| node.text_range().start() == start)
                .any(|node| matches!(
                    node.parent().map(|p| p.kind()),
                    Some(SyntaxKind::EXPR_STMT | SyntaxKind::STMT_LIST | SyntaxKind::MATCH_ARM)
                ))
                && (self.is_block_like()
                    || matches!(self, MacroExpr(m) if m.macro_call()
                        .and_then(|call| call.token_tree())
                        .is_some_and(|tree| tree.l_curly_token().is_some()))
                    || self.needs_parens_in_stmt(None))
            {
                return true;
            }
        }

        // Special-case `2 as x < 3`
        if let ast::Expr::CastExpr(it) = self {
            if it.ty().and_then(|ty| ty.syntax().last_token())
                .and_then(|token| ast::NameLike::cast(token.parent()?)).is_some()
                && matches!(next_kind(), Some(SyntaxKind::L_ANGLE | SyntaxKind::SHL))
            {
                return true;
            }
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
        if let ast::Expr::BinExpr(bin) = parent {
            if bin.op_kind() == Some(ast::BinaryOp::LogicOp(ast::LogicOp::And))
                && self.contains_let_expr()
            {
                return false;
            }
        }

        let (left, right, inv) = match self.is_ordered_before_parent_in_place_of(parent, place_of) {
            true => (self, parent, false),
            false => (parent, self, true),
        };

        let (_, left_right_bp) = left.binding_power();
        let (right_left_bp, _) = right.binding_power();

        // Equal powers denote non-associative comparisons and ranges.
        left_right_bp == right_left_bp || ((left_right_bp < right_left_bp) ^ inv)
    }

    fn is_ordered_before_parent_in_place_of(
        &self,
        parent: &Self,
        place_of: &SyntaxNode,
    ) -> bool {
        use syntax_tree::TextSize;

        // Replacement cannot cross the parent's operator. Comparing in the
        // original tree avoids constructing potentially overflowing offsets.
        let place = place_of.text_range();
        let op = order(parent);
        return place.start() < op && place.end() <= op;

        /// Returns text range that can be used to compare two expression for order (which goes first).
        fn order(this: &Expr) -> TextSize {
            // For non-paren-like operators: get the operator itself
            let token = match this {
                RangeExpr(e) => e.op_token(),
                BinExpr(e) => e.op_token(),
                CastExpr(e) => e.as_token(),
                FieldExpr(e) => e.dot_token(),
                AwaitExpr(e) => e.dot_token(),
                MatchExpr(e) => e.dot_token().or_else(|| e.pipe_gt_token()),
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
                LetExpr(e) => e.is_token().or_else(|| e.let_token()),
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
