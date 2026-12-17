//! The hand-written accessors of expression views, `ast/expr_ext.rs` on views: shallow questions
//! about an expression's own syntax.

use crate::{
    SyntaxError,
    SyntaxKind::{self, *},
    T,
    ast::expr_ext::{
        binary_details, block_modifier, first_two, is_block_like, leading_token, literal_kind,
        pipe_has_placeholder, range_details, standalone_block, unary_op,
    },
    ast::node_ext::{block_head, second_or_first},
    match_ast,
    view::{
        self as ast, AstChildren, AstNode, BinaryOp, HasArgList, HasAttrs, Node,
        RangeItem, RangeOp, Token, UnaryOp, support,
    },
};

impl<'t> HasAttrs<'t> for ast::Expr<'t> {}

impl<'t> ast::Expr<'t> {
    pub fn is_block_like(self) -> bool {
        is_block_like(self.syntax().kind(), || self.precedence())
    }

    /// The expression inside every pair of parentheses around `self` (rustc's `peel_parens`:
    /// HIR has no parentheses); `self` when it is not parenthesized, or a `()` holds nothing.
    pub fn peel_parens(self) -> ast::Expr<'t> {
        let mut expr = self;
        while let ast::Expr::ParenExpr(paren) = expr {
            let Some(inner) = paren.expr() else { break };
            expr = inner;
        }
        expr
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ElseBranch<'t> {
    Block(ast::BlockExpr<'t>),
    IfExpr(ast::IfExpr<'t>),
}

impl<'t> From<ast::BlockExpr<'t>> for ElseBranch<'t> {
    fn from(block_expr: ast::BlockExpr<'t>) -> Self {
        Self::Block(block_expr)
    }
}

impl<'t> From<ast::IfExpr<'t>> for ElseBranch<'t> {
    fn from(if_expr: ast::IfExpr<'t>) -> Self {
        Self::IfExpr(if_expr)
    }
}

impl<'t> AstNode<'t> for ElseBranch<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        ast::BlockExpr::can_cast(kind) || ast::IfExpr::can_cast(kind)
    }

    fn cast(syntax: Node<'t>) -> Option<Self> {
        match_ast!(match syntax {
            ast::BlockExpr(it) => Some(Self::Block(it)),
            ast::IfExpr(it) => Some(Self::IfExpr(it)),
            _ => None,
        })
    }

    fn syntax(&self) -> Node<'t> {
        match self {
            ElseBranch::Block(block_expr) => block_expr.syntax,
            ElseBranch::IfExpr(if_expr) => if_expr.syntax,
        }
    }
}

impl<'t> ast::MatchExpr<'t> {
    /// True for `value.match { ... }`, distinct from `value |> match { ... }`.
    pub fn is_postfix(self) -> bool {
        self.dot_token().is_some()
    }
}

impl<'t> ast::IfExpr<'t> {
    pub fn condition(self) -> Option<ast::Expr<'t>> {
        block_head::<ast::Expr<'t>>(support::children::<ast::Expr<'t>>(self.syntax), |expr| {
            matches!(expr, ast::Expr::BlockExpr(_))
        })
    }

    pub fn then_branch(self) -> Option<ast::BlockExpr<'t>> {
        let block = self.syntax.children().filter(|it| ast::Expr::can_cast(it.kind())).nth(1)?;
        ast::BlockExpr::cast(block)
    }

    pub fn else_branch(self) -> Option<ElseBranch<'t>> {
        let branch = self.syntax.children().filter(|it| ast::Expr::can_cast(it.kind())).nth(2)?;
        ElseBranch::cast(branch)
    }
}

impl<'t> ast::PrefixExpr<'t> {
    pub fn op_kind(self) -> Option<UnaryOp> {
        unary_op(self.op_token()?.kind())
    }

    pub fn op_token(self) -> Option<Token<'t>> {
        leading_token(self.syntax.children_with_tokens(), |e| e.kind())
    }
}

impl<'t> ast::BinExpr<'t> {
    /// Whether the pipe target has a direct `_` argument, excluding nested calls.
    pub fn has_placeholder(self) -> bool {
        pipe_has_placeholder(
            self.op_kind(),
            || self.syntax.children(),
            |node: &Node<'t>| node.kind(),
            |node| node.children(),
        )
    }

    pub fn op_details(self) -> Option<(Token<'t>, BinaryOp)> {
        binary_details(self.syntax.children_with_tokens(), |token| token.kind())
    }

    pub fn op_kind(self) -> Option<BinaryOp> {
        self.op_details().map(|t| t.1)
    }

    pub fn op_token(self) -> Option<Token<'t>> {
        self.op_details().map(|t| t.0)
    }

    pub fn lhs(self) -> Option<ast::Expr<'t>> {
        support::children(self.syntax).next()
    }

    pub fn rhs(self) -> Option<ast::Expr<'t>> {
        support::children(self.syntax).nth(1)
    }

    pub fn sub_exprs(self) -> (Option<ast::Expr<'t>>, Option<ast::Expr<'t>>) {
        first_two::<ast::Expr<'t>>(support::children::<ast::Expr<'t>>(self.syntax))
    }
}

impl<'t> ast::RangeExpr<'t> {
    fn op_details(self) -> Option<(usize, Token<'t>, RangeOp)> {
        range_details(self.syntax.children_with_tokens(), |token| token.kind())
    }

    pub fn is_range_full(self) -> bool {
        support::child::<ast::Expr<'t>>(self.syntax).is_none()
    }
}

impl<'t> RangeItem<'t> for ast::RangeExpr<'t> {
    type Bound = ast::Expr<'t>;

    fn start(&self) -> Option<ast::Expr<'t>> {
        let op_ix = self.op_details()?.0;
        self.syntax
            .children_with_tokens()
            .take(op_ix)
            .find_map(|it| ast::Expr::cast(it.into_node()?))
    }

    fn end(&self) -> Option<ast::Expr<'t>> {
        let op_ix = self.op_details()?.0;
        self.syntax
            .children_with_tokens()
            .skip(op_ix + 1)
            .find_map(|it| ast::Expr::cast(it.into_node()?))
    }

    fn op_token(&self) -> Option<Token<'t>> {
        self.op_details().map(|t| t.1)
    }

    fn op_kind(&self) -> Option<RangeOp> {
        self.op_details().map(|t| t.2)
    }
}

impl<'t> ast::IndexExpr<'t> {
    pub fn base(self) -> Option<ast::Expr<'t>> {
        support::children(self.syntax).next()
    }

    pub fn index(self) -> Option<ast::Expr<'t>> {
        support::children(self.syntax).nth(1)
    }
}

impl<'t> ast::UnsafeBinderCastExpr<'t> {
    /// Whether it is `builtin # wrap_binder(..)`, not `builtin # unwrap_binder(..)`.
    pub fn is_wrap(self) -> bool {
        self.wrap_binder_token().is_some()
    }
}

#[derive(Clone)]
pub enum ArrayExprKind<'t> {
    Repeat { initializer: Option<ast::Expr<'t>>, repeat: Option<ast::Expr<'t>> },
    ElementList(AstChildren<'t, ast::Expr<'t>>),
}

impl<'t> ast::ArrayExpr<'t> {
    pub fn kind(self) -> ArrayExprKind<'t> {
        if self.semicolon_token().is_some() {
            let (initializer, repeat) =
                first_two::<ast::Expr<'t>>(support::children::<ast::Expr<'t>>(self.syntax));
            ArrayExprKind::Repeat { initializer, repeat }
        } else {
            ArrayExprKind::ElementList(support::children(self.syntax))
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LiteralKind<'t> {
    String(ast::String<'t>),
    FString(Token<'t>),
    RegexString(Token<'t>),
    ByteString(ast::ByteString<'t>),
    CString(ast::CString<'t>),
    IntNumber(ast::IntNumber<'t>),
    FloatNumber(ast::FloatNumber<'t>),
    Char(ast::Char<'t>),
    Byte(ast::Byte<'t>),
    Bool(bool),
}

impl<'t> ast::Literal<'t> {
    /// # Panics
    ///
    /// If a manually constructed tree omits the literal token.
    pub fn token(self) -> Token<'t> {
        leading_token(self.syntax.children_with_tokens(), |e| e.kind())
            .expect("a literal holds its token")
    }

    pub fn kind(self) -> Result<LiteralKind<'t>, SyntaxError> {
        self.literal_details().map(|(_, kind)| kind)
    }

    pub(crate) fn literal_details(self) -> Result<(Token<'t>, LiteralKind<'t>), SyntaxError> {
        let token = leading_token(self.syntax.children_with_tokens(), |e| e.kind())
            .ok_or_else(|| SyntaxError::new("Missing literal token", self.syntax.text_range()))?;
        Ok((token, literal_kind!(token)))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockModifier<'t> {
    Async(Token<'t>),
    Unsafe(Token<'t>),
    Try {
        try_token: Token<'t>,
        bikeshed_token: Option<Token<'t>>,
        result_type: Option<ast::Type<'t>>,
    },
    Const(Token<'t>),
    AsyncGen(Token<'t>),
    Gen(Token<'t>),
    Label(ast::Label<'t>),
}

impl<'t> ast::BlockExpr<'t> {
    /// The `static` of a `const static { .. }` block (blaze's `#![feature(blaze_comptime)]`).
    pub fn static_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, T![static])
    }

    /// Whether the block is `const static { .. }` (blaze's `#![feature(blaze_comptime)]`,
    /// docs/plan/design/comptime.md): a `const` block evaluated with no const checking. Its
    /// [`Self::modifier`] is `Const`, as it is a `const { .. }` block to everything else.
    pub fn is_comptime(self) -> bool {
        self.const_token().is_some() && self.static_token().is_some()
    }

    pub fn modifier(self) -> Option<BlockModifier<'t>> {
        block_modifier!(self)
    }

    /// false if the block is an intrinsic part of the syntax and can't be
    /// replaced with arbitrary expression.
    ///
    /// ```not_rust
    /// fn foo() { not_stand_alone }
    /// const FOO: () = { stand_alone };
    /// ```
    pub fn is_standalone(self) -> bool {
        standalone_block(
            &self.syntax,
            self.syntax.parent(),
            |node| node.kind(),
            |node| node.children(),
        )
    }
}

impl<'t> ast::RecordExprField<'t> {
    /// Returns the expected ancestor kind if the field is detached from its record.
    pub fn parent_record_lit(self) -> Result<ast::RecordExpr<'t>, SyntaxKind> {
        self.syntax.ancestors().find_map(ast::RecordExpr::cast).ok_or(RECORD_EXPR)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CallableExpr<'t> {
    Call(ast::CallExpr<'t>),
    MethodCall(ast::MethodCallExpr<'t>),
}

impl<'t> HasAttrs<'t> for CallableExpr<'t> {}
impl<'t> HasArgList<'t> for CallableExpr<'t> {}

impl<'t> AstNode<'t> for CallableExpr<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        ast::CallExpr::can_cast(kind) || ast::MethodCallExpr::can_cast(kind)
    }

    fn cast(syntax: Node<'t>) -> Option<Self> {
        if let Some(it) = ast::CallExpr::cast(syntax) {
            Some(Self::Call(it))
        } else {
            ast::MethodCallExpr::cast(syntax).map(Self::MethodCall)
        }
    }

    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Call(it) => it.syntax,
            Self::MethodCall(it) => it.syntax,
        }
    }
}

impl<'t> ast::MacroDef<'t> {
    pub fn args(self) -> Option<ast::TokenTree<'t>> {
        let (first, second) =
            first_two::<ast::TokenTree<'t>>(support::children::<ast::TokenTree<'t>>(self.syntax));
        second.and(first)
    }

    pub fn body(self) -> Option<ast::TokenTree<'t>> {
        second_or_first::<ast::TokenTree<'t>>(support::children::<ast::TokenTree<'t>>(self.syntax))
    }
}

impl<'t> ast::ClosureExpr<'t> {
    #[inline]
    pub fn body(self) -> Option<ast::Expr<'t>> {
        support::child(self.syntax)
    }
}

impl<'t> ast::Const<'t> {
    #[inline]
    pub fn body(self) -> Option<ast::Expr<'t>> {
        support::child(self.syntax)
    }
}

impl<'t> ast::Fn<'t> {
    #[inline]
    pub fn body(self) -> Option<ast::BlockExpr<'t>> {
        support::child(self.syntax)
    }
}

impl<'t> ast::Static<'t> {
    #[inline]
    pub fn body(self) -> Option<ast::Expr<'t>> {
        support::child(self.syntax)
    }
}

impl<'t> ast::FormatArgsExpr<'t> {
    #[inline]
    pub fn args(self) -> AstChildren<'t, ast::FormatArgsArg<'t>> {
        support::children(self.syntax)
    }
}

impl<'t> ast::ArgList<'t> {
    #[inline]
    pub fn args(self) -> AstChildren<'t, ast::Expr<'t>> {
        support::children(self.syntax)
    }
}
