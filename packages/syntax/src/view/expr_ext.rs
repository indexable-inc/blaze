//! The hand-written accessors of expression views, `ast/expr_ext.rs` on views: shallow questions
//! about an expression's own syntax.

use crate::{
    SyntaxError,
    SyntaxKind::{
        self, BYTE, BYTE_STRING, CHAR, C_STRING, FALSE_KW, FLOAT_NUMBER, F_STRING, INT_NUMBER,
        RECORD_EXPR_FIELD_LIST, REGEX_STRING, STRING, TRUE_KW,
    },
    ast::expr_ext::{
        binary_details, first_two, is_block_like, is_full_range, leading_token,
        pipe_has_placeholder, range_details, standalone_block, unary_op,
    },
    ast::node_ext::{block_head, second_or_first},
    view::{
        self as ast, AstChildren, AstNode, BinaryOp, HasArgList, HasAttrs, Node,
        RangeItem, RangeOp, Token, UnaryOp, support,
    },
};

impl<'t> HasAttrs<'t> for ast::Expr<'t> {}

impl<'t> ast::LetExpr<'t> {
    pub fn is_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IS_KW)
    }
}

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
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::BLOCK_EXPR | SyntaxKind::IF_EXPR)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::BLOCK_EXPR {
            return Some(Self::Block(ast::BlockExpr { syntax }));
        }
        if kind == SyntaxKind::IF_EXPR {
            return Some(Self::IfExpr(ast::IfExpr { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Block(it) => it.syntax(),
            Self::IfExpr(it) => it.syntax(),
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
    /// Whether the pipe target has a direct positional or named `_` argument.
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
        is_full_range(self.syntax.children_with_tokens().map(|it| it.kind()))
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

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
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

impl<'t> LiteralKind<'t> {
    fn from_token(syntax: Token<'t>) -> Result<Self, SyntaxError> {
        let kind = syntax.kind();
        Ok(if kind == INT_NUMBER {
            Self::IntNumber(ast::IntNumber { syntax })
        } else if kind == FLOAT_NUMBER {
            Self::FloatNumber(ast::FloatNumber { syntax })
        } else if kind == STRING {
            Self::String(ast::String { syntax })
        } else if kind == F_STRING {
            Self::FString(syntax)
        } else if kind == REGEX_STRING {
            Self::RegexString(syntax)
        } else if kind == BYTE_STRING {
            Self::ByteString(ast::ByteString { syntax })
        } else if kind == C_STRING {
            Self::CString(ast::CString { syntax })
        } else if kind == CHAR {
            Self::Char(ast::Char { syntax })
        } else if kind == BYTE {
            Self::Byte(ast::Byte { syntax })
        } else if matches!(kind, TRUE_KW | FALSE_KW) {
            Self::Bool(kind == TRUE_KW)
        } else {
            return Err(SyntaxError::new("Invalid literal token", syntax.text_range()));
        })
    }
}

impl<'t> ast::Literal<'t> {
    /// # Panics
    ///
    /// If a manually constructed tree omits the literal token.
    pub fn token(self) -> Token<'t> {
        let Some(token) = leading_token(self.syntax.children_with_tokens(), |e| e.kind()) else {
            panic!("a literal holds its token");
        };
        token
    }

    pub fn kind(self) -> Result<LiteralKind<'t>, SyntaxError> {
        self.literal_details().map(|(_, kind)| kind)
    }

    pub(crate) fn literal_details(self) -> Result<(Token<'t>, LiteralKind<'t>), SyntaxError> {
        let token = leading_token(self.syntax.children_with_tokens(), |e| e.kind())
            .ok_or_else(|| SyntaxError::new("Missing literal token", self.syntax.text_range()))?;
        Ok((token, LiteralKind::from_token(token)?))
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
        support::token(self.syntax, SyntaxKind::STATIC_KW)
    }

    /// Whether the block is `const static { .. }` (blaze's `#![feature(blaze_comptime)]`,
    /// docs/plan/design/comptime.md): a `const` block evaluated with no const checking. Its
    /// [`Self::modifier`] is `Const`, as it is a `const { .. }` block to everything else.
    pub fn is_comptime(self) -> bool {
        self.const_token().is_some() && self.static_token().is_some()
    }

    pub fn modifier(self) -> Option<BlockModifier<'t>> {
        let async_token = self.async_token();
        if let Some(token) = self.gen_token() {
            return Some(if async_token.is_some() {
                BlockModifier::AsyncGen(token)
            } else {
                BlockModifier::Gen(token)
            });
        }
        async_token.map(BlockModifier::Async)
            .or_else(|| self.unsafe_token().map(BlockModifier::Unsafe))
            .or_else(|| {
                let modifier = self.try_block_modifier()?;
                Some(BlockModifier::Try {
                    try_token: modifier.try_token()?,
                    bikeshed_token: modifier.bikeshed_token(),
                    result_type: modifier.ty(),
                })
            })
            .or_else(|| self.const_token().map(BlockModifier::Const))
            .or_else(|| self.label().map(BlockModifier::Label))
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
    /// Named call arguments share this node kind but have no parent record.
    pub fn parent_record_lit(self) -> Option<ast::RecordExpr<'t>> {
        self.syntax
            .parent()
            .filter(|list| list.kind() == RECORD_EXPR_FIELD_LIST)?
            .parent()
            .and_then(ast::RecordExpr::cast)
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
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::CALL_EXPR | SyntaxKind::METHOD_CALL_EXPR)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::CALL_EXPR {
            return Some(Self::Call(ast::CallExpr { syntax }));
        }
        if kind == SyntaxKind::METHOD_CALL_EXPR {
            return Some(Self::MethodCall(ast::MethodCallExpr { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Call(it) => it.syntax(),
            Self::MethodCall(it) => it.syntax(),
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

/// A direct argument of a call, including its label when present.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CallArg<'t> {
    Positional(ast::Expr<'t>),
    Named(ast::RecordExprField<'t>),
}

impl crate::view::Typed for crate::ast::CallArg {
    type Of<'t> = CallArg<'t>;
}

impl<'t> AstNode<'t> for CallArg<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        ast::Expr::can_cast(kind) || kind == SyntaxKind::RECORD_EXPR_FIELD
    }

    fn cast(syntax: Node<'t>) -> Option<Self> {
        if syntax.kind() == SyntaxKind::RECORD_EXPR_FIELD {
            Some(Self::Named(ast::RecordExprField { syntax }))
        } else {
            ast::Expr::cast(syntax).map(Self::Positional)
        }
    }

    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Positional(expr) => expr.syntax(),
            Self::Named(field) => field.syntax(),
        }
    }
}

impl core::fmt::Display for CallArg<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl<'t> CallArg<'t> {
    pub fn name(self) -> Option<ast::NameRef<'t>> {
        match self {
            Self::Positional(_) => None,
            Self::Named(field) => field.name_ref(),
        }
    }

    pub fn expr(self) -> Option<ast::Expr<'t>> {
        match self {
            Self::Positional(expr) => Some(expr),
            Self::Named(field) => field.expr(),
        }
    }

    pub fn is_named(self) -> bool {
        matches!(self, Self::Named(_))
    }
}

impl<'t> ast::ArgList<'t> {
    #[inline]
    pub fn args(self) -> AstChildren<'t, ast::Expr<'t>> {
        support::children(self.syntax)
    }

    /// Positional and named arguments in source order.
    pub fn call_args(self) -> AstChildren<'t, CallArg<'t>> {
        support::children(self.syntax)
    }

    pub fn named_args(self) -> AstChildren<'t, ast::RecordExprField<'t>> {
        support::children(self.syntax)
    }

    pub fn has_named_args(self) -> bool {
        self.named_args().next().is_some()
    }
}
