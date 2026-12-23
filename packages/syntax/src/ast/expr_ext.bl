//! Various extension methods to ast Expr Nodes, which are hard to code-generate.
//!
//! These methods should only do simple, shallow tasks related to the syntax of the node itself.

use crate::{
    SyntaxKind::{
        self, ARG_LIST, BLOCK_EXPR, BYTE, BYTE_STRING, CHAR, CONST_BLOCK_PAT, C_STRING, FALSE_KW,
        FLOAT_NUMBER, FN, FOR_EXPR, F_STRING, IF_EXPR, INT_NUMBER, LET_ELSE, LOOP_EXPR, MATCH_EXPR,
        RECORD_EXPR_FIELD, RECORD_EXPR_FIELD_LIST, REGEX_STRING, STRING, TRUE_KW, UNDERSCORE_EXPR,
        WHILE_EXPR,
    },
    NodeOrToken, SyntaxError, SyntaxNode, SyntaxToken,
    ast::{
        self, ArgList, AstChildren, AstNode, BlockExpr, ClosureExpr, Const, Expr,
        FormatArgsArg, FormatArgsExpr, MacroDef, Static, TokenTree,
        node_ext::{block_head, second_or_first},
        operators::{ArithOp, BinaryOp, CmpOp, LogicOp, Ordering, RangeOp, UnaryOp},
        support,
    },
};

use super::RangeItem;

impl ast::HasAttrs for ast::Expr {}

impl ast::LetExpr {
    pub fn is_token(&self) -> Option<SyntaxToken> {
        support::token(self.syntax(), SyntaxKind::IS_KW)
    }
}

#[inline]
pub(crate) fn is_block_like(
    kind: SyntaxKind,
    precedence: impl FnOnce() -> ast::prec::ExprPrecedence,
) -> bool {
    matches!(kind, IF_EXPR | LOOP_EXPR | FOR_EXPR | WHILE_EXPR | BLOCK_EXPR)
        || (kind == MATCH_EXPR && precedence() == ast::prec::ExprPrecedence::Unambiguous)
}

impl ast::Expr {
    pub fn is_block_like(&self) -> bool {
        is_block_like(self.syntax().kind(), || self.precedence())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ElseBranch {
    Block(ast::BlockExpr),
    IfExpr(ast::IfExpr),
}

impl From<ast::BlockExpr> for ElseBranch {
    fn from(block_expr: ast::BlockExpr) -> Self {
        Self::Block(block_expr)
    }
}

impl From<ast::IfExpr> for ElseBranch {
    fn from(if_expr: ast::IfExpr) -> Self {
        Self::IfExpr(if_expr)
    }
}

impl AstNode for ElseBranch {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::BLOCK_EXPR | SyntaxKind::IF_EXPR)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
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
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Block(it) => it.syntax(),
            Self::IfExpr(it) => it.syntax(),
        }
    }
}

impl ast::MatchExpr {
    /// True for `value.match { ... }`, distinct from `value |> match { ... }`.
    pub fn is_postfix(&self) -> bool {
        self.dot_token().is_some()
    }
}

impl ast::IfExpr {
    pub fn condition(&self) -> Option<ast::Expr> {
        block_head::<ast::Expr>(support::children::<ast::Expr>(self.syntax()), |expr| {
            matches!(expr, ast::Expr::BlockExpr(_))
        })
    }

    pub fn then_branch(&self) -> Option<ast::BlockExpr> {
        let block = self.syntax().children().filter(|it| ast::Expr::can_cast(it.kind())).nth(1)?;
        ast::BlockExpr::cast(block)
    }

    pub fn else_branch(&self) -> Option<ElseBranch> {
        let branch = self.syntax().children().filter(|it| ast::Expr::can_cast(it.kind())).nth(2)?;
        ElseBranch::cast(branch)
    }
}

#[test]
fn if_block_condition() {
    let parse = ast::SourceFile::parse(
        r#"
        fn test() {
            if { true } { "if" }
            else if { false } { "first elif" }
            else if true { "second elif" }
            else if (true) { "third elif" }
            else { "else" }
        }
        "#,
        parser::Edition::CURRENT,
    );
    let Some(mut branch) = parse.tree().syntax().descendants().find_map(ast::IfExpr::cast) else {
        panic!("expected an if expression");
    };
    let Some(then) = branch.then_branch() else { panic!("missing then block") };
    assert_eq!(then.syntax().text(), r#"{ "if" }"#);
    for expected in [r#"{ "first elif" }"#, r#"{ "second elif" }"#, r#"{ "third elif" }"#] {
        let Some(ElseBranch::IfExpr(next)) = branch.else_branch() else {
            panic!("expected else if with {expected}");
        };
        let Some(then) = next.then_branch() else { panic!("missing then block for {expected}") };
        assert_eq!(then.syntax().text(), expected);
        branch = next;
    }
    let Some(ElseBranch::Block(else_)) = branch.else_branch() else {
        panic!("expected a final else block");
    };
    assert_eq!(else_.syntax().text(), r#"{ "else" }"#);
}

#[test]
fn if_condition_with_if_inside() {
    let parse = ast::SourceFile::parse(
        r#"
        fn test() {
            if if true { true } else { false } { "if" }
            else { "else" }
        }
        "#,
        parser::Edition::CURRENT,
    );
    let Some(if_) = parse.tree().syntax().descendants().find_map(ast::IfExpr::cast) else {
        panic!("expected an if expression");
    };
    let Some(then) = if_.then_branch() else { panic!("missing then block") };
    assert_eq!(then.syntax().text(), r#"{ "if" }"#);
    let Some(ElseBranch::Block(else_)) = if_.else_branch() else {
        panic!("expected an else block");
    };
    assert_eq!(else_.syntax().text(), r#"{ "else" }"#);
}

pub(crate) fn unary_op(kind: SyntaxKind) -> Option<UnaryOp> {
    if kind == SyntaxKind::STAR {
        Some(UnaryOp::Deref)
    } else if kind == SyntaxKind::BANG {
        Some(UnaryOp::Not)
    } else if kind == SyntaxKind::MINUS {
        Some(UnaryOp::Neg)
    } else {
        None
    }
}

#[inline]
pub(crate) fn leading_token<N, T>(
    mut elements: impl Iterator<Item = NodeOrToken<N, T>>,
    kind: impl Fn(&NodeOrToken<N, T>) -> SyntaxKind,
) -> Option<T> {
    elements
        .find(|e| {
            let k = kind(e);
            !ast::AnyAttr::can_cast(k) && !k.is_trivia()
        })?
        .into_token()
}

impl ast::PrefixExpr {
    pub fn op_kind(&self) -> Option<UnaryOp> {
        unary_op(self.op_token()?.kind())
    }

    pub fn op_token(&self) -> Option<SyntaxToken> {
        leading_token(self.syntax().children_with_tokens(), |e| e.kind())
    }
}

#[test]
fn test_prefix_expr_with_attr() {
    let parse = ast::SourceFile::parse(
        "fn f(b: bool) -> bool { #[cfg(all())] !b }",
        parser::Edition::CURRENT,
    );
    let Some(expr) = parse.tree().syntax().descendants().find_map(ast::PrefixExpr::cast) else {
        panic!("expected a prefix expression");
    };
    assert_eq!(expr.op_kind(), Some(UnaryOp::Not));
}

#[rustfmt::skip]
pub(crate) fn binary_op(kind: SyntaxKind) -> Option<BinaryOp> {
    if kind.is_trivia() {
        return None;
    }
    let ord = |ordering, strict| Some(BinaryOp::CmpOp(CmpOp::Ord { ordering, strict }));
    let assign = |op| Some(BinaryOp::Assignment { op: Some(op) });

    if kind == SyntaxKind::PIPE2 { return Some(BinaryOp::LogicOp(LogicOp::Or)); }
    if kind == SyntaxKind::AMP2 { return Some(BinaryOp::LogicOp(LogicOp::And)); }

    if kind == SyntaxKind::EQ2 { return Some(BinaryOp::CmpOp(CmpOp::Eq { negated: false })); }
    if kind == SyntaxKind::NEQ { return Some(BinaryOp::CmpOp(CmpOp::Eq { negated: true })); }
    if kind == SyntaxKind::LTEQ { return ord(Ordering::Less,    false); }
    if kind == SyntaxKind::GTEQ { return ord(Ordering::Greater, false); }
    if kind == SyntaxKind::L_ANGLE  { return ord(Ordering::Less,    true); }
    if kind == SyntaxKind::R_ANGLE  { return ord(Ordering::Greater, true); }

    if kind == SyntaxKind::PLUS  { return Some(BinaryOp::ArithOp(ArithOp::Add)); }
    if kind == SyntaxKind::STAR  { return Some(BinaryOp::ArithOp(ArithOp::Mul)); }
    if kind == SyntaxKind::MINUS  { return Some(BinaryOp::ArithOp(ArithOp::Sub)); }
    if kind == SyntaxKind::SLASH  { return Some(BinaryOp::ArithOp(ArithOp::Div)); }
    if kind == SyntaxKind::PERCENT  { return Some(BinaryOp::ArithOp(ArithOp::Rem)); }
    if kind == SyntaxKind::SHL { return Some(BinaryOp::ArithOp(ArithOp::Shl)); }
    if kind == SyntaxKind::SHR { return Some(BinaryOp::ArithOp(ArithOp::Shr)); }
    if kind == SyntaxKind::CARET  { return Some(BinaryOp::ArithOp(ArithOp::BitXor)); }
    if kind == SyntaxKind::PIPE  { return Some(BinaryOp::ArithOp(ArithOp::BitOr)); }
    if kind == SyntaxKind::AMP  { return Some(BinaryOp::ArithOp(ArithOp::BitAnd)); }

    if kind == SyntaxKind::EQ   { return Some(BinaryOp::Assignment { op: None }); }
    if kind == SyntaxKind::PLUSEQ  { return assign(ArithOp::Add); }
    if kind == SyntaxKind::STAREQ  { return assign(ArithOp::Mul); }
    if kind == SyntaxKind::MINUSEQ  { return assign(ArithOp::Sub); }
    if kind == SyntaxKind::SLASHEQ  { return assign(ArithOp::Div); }
    if kind == SyntaxKind::PERCENTEQ  { return assign(ArithOp::Rem); }
    if kind == SyntaxKind::SHLEQ { return assign(ArithOp::Shl); }
    if kind == SyntaxKind::SHREQ { return assign(ArithOp::Shr); }
    if kind == SyntaxKind::CARETEQ  { return assign(ArithOp::BitXor); }
    if kind == SyntaxKind::PIPEEQ  { return assign(ArithOp::BitOr); }
    if kind == SyntaxKind::AMPEQ  { return assign(ArithOp::BitAnd); }

    if kind == SyntaxKind::QUESTION_COLON  { return Some(BinaryOp::Coalesce); }
    if kind == SyntaxKind::PIPE_GT  { return Some(BinaryOp::Pipe); }
    None
}

#[inline]
pub(crate) fn first_two<N>(mut children: impl Iterator<Item = N>) -> (Option<N>, Option<N>) {
    (children.next(), children.next())
}

#[inline]
pub(crate) fn binary_details<N, T>(
    mut elements: impl Iterator<Item = NodeOrToken<N, T>>,
    kind: impl Fn(&T) -> SyntaxKind,
) -> Option<(T, BinaryOp)> {
    elements.find_map(|child| {
        let token = child.into_token()?;
        let op = binary_op(kind(&token))?;
        Some((token, op))
    })
}

#[inline]
pub(crate) fn pipe_has_placeholder<N, I: Iterator<Item = N>>(
    op: Option<BinaryOp>,
    operands: impl FnOnce() -> I,
    kind: impl Fn(&N) -> SyntaxKind,
    children: impl Fn(&N) -> I,
) -> bool {
    if op != Some(BinaryOp::Pipe) {
        return false;
    }
    let Some(call) = operands().filter(|node| ast::Expr::can_cast(kind(node))).nth(1) else {
        return false;
    };
    CallableExpr::can_cast(kind(&call))
        && children(&call)
            .find(|node| kind(node) == ARG_LIST)
            .is_some_and(|list| {
                children(&list).any(|arg| {
                    let arg_kind = kind(&arg);
                    arg_kind == UNDERSCORE_EXPR
                        || (arg_kind == RECORD_EXPR_FIELD
                            && children(&arg).any(|value| kind(&value) == UNDERSCORE_EXPR))
                })
            })
}

impl ast::BinExpr {
    /// Whether the pipe target has a direct positional or named `_` argument.
    pub fn has_placeholder(&self) -> bool {
        pipe_has_placeholder(
            self.op_kind(),
            || self.syntax().children(),
            SyntaxNode::kind,
            SyntaxNode::children,
        )
    }

    pub fn op_details(&self) -> Option<(SyntaxToken, BinaryOp)> {
        binary_details(self.syntax().children_with_tokens(), SyntaxToken::kind)
    }

    pub fn op_kind(&self) -> Option<BinaryOp> {
        self.op_details().map(|t| t.1)
    }

    pub fn op_token(&self) -> Option<SyntaxToken> {
        self.op_details().map(|t| t.0)
    }

    pub fn lhs(&self) -> Option<ast::Expr> {
        support::children(self.syntax()).next()
    }

    pub fn rhs(&self) -> Option<ast::Expr> {
        support::children(self.syntax()).nth(1)
    }

    pub fn sub_exprs(&self) -> (Option<ast::Expr>, Option<ast::Expr>) {
        first_two::<ast::Expr>(support::children::<ast::Expr>(self.syntax()))
    }
}

#[inline]
pub(crate) fn range_details<N, T>(
    elements: impl Iterator<Item = NodeOrToken<N, T>>,
    kind: impl Fn(&T) -> SyntaxKind,
) -> Option<(usize, T, RangeOp)> {
    elements.enumerate().find_map(|(ix, child)| {
        let token = child.into_token()?;
        let k = kind(&token);
        let op = if k == SyntaxKind::DOT2 {
            RangeOp::Exclusive
        } else if k == SyntaxKind::DOT2EQ {
            RangeOp::Inclusive
        } else {
            return None;
        };
        Some((ix, token, op))
    })
}

// Missing bounds alone are insufficient: a recovered `..=` or an error
// child in place of a bound must not become a full range.
pub(crate) fn is_full_range(kinds: impl Iterator<Item = SyntaxKind>) -> bool {
    let mut parts = kinds.filter(|&kind| !kind.is_trivia() && !ast::AnyAttr::can_cast(kind));
    parts.next() == Some(SyntaxKind::DOT2) && parts.next().is_none()
}

impl ast::RangeExpr {
    fn op_details(&self) -> Option<(usize, SyntaxToken, RangeOp)> {
        range_details(self.syntax().children_with_tokens(), SyntaxToken::kind)
    }

    pub fn is_range_full(&self) -> bool {
        is_full_range(self.syntax.children_with_tokens().map(|it| it.kind()))
    }
}

impl RangeItem for ast::RangeExpr {
    type Bound = ast::Expr;

    fn start(&self) -> Option<ast::Expr> {
        let op_ix = self.op_details()?.0;
        self.syntax()
            .children_with_tokens()
            .take(op_ix)
            .find_map(|it| ast::Expr::cast(it.into_node()?))
    }

    fn end(&self) -> Option<ast::Expr> {
        let op_ix = self.op_details()?.0;
        self.syntax()
            .children_with_tokens()
            .skip(op_ix + 1)
            .find_map(|it| ast::Expr::cast(it.into_node()?))
    }

    fn op_token(&self) -> Option<SyntaxToken> {
        self.op_details().map(|t| t.1)
    }

    fn op_kind(&self) -> Option<RangeOp> {
        self.op_details().map(|t| t.2)
    }
}

impl ast::IndexExpr {
    pub fn base(&self) -> Option<ast::Expr> {
        support::children(self.syntax()).next()
    }
    pub fn index(&self) -> Option<ast::Expr> {
        support::children(self.syntax()).nth(1)
    }
}

pub enum ArrayExprKind {
    Repeat { initializer: Option<ast::Expr>, repeat: Option<ast::Expr> },
    ElementList(AstChildren<ast::Expr>),
}

impl ast::ArrayExpr {
    pub fn kind(&self) -> ArrayExprKind {
        if self.semicolon_token().is_some() {
            let (initializer, repeat) =
                first_two::<ast::Expr>(support::children::<ast::Expr>(self.syntax()));
            ArrayExprKind::Repeat { initializer, repeat }
        } else {
            ArrayExprKind::ElementList(support::children(self.syntax()))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LiteralKind {
    String(ast::String),
    FString(SyntaxToken),
    RegexString(SyntaxToken),
    ByteString(ast::ByteString),
    CString(ast::CString),
    IntNumber(ast::IntNumber),
    FloatNumber(ast::FloatNumber),
    Char(ast::Char),
    Byte(ast::Byte),
    Bool(bool),
}

impl LiteralKind {
    fn from_token(syntax: SyntaxToken) -> Result<Self, SyntaxError> {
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

impl ast::Literal {
    pub fn token(&self) -> Result<SyntaxToken, SyntaxError> {
        leading_token(self.syntax().children_with_tokens(), |e| e.kind())
            .ok_or_else(|| SyntaxError::new("Missing literal token", self.syntax().text_range()))
    }

    pub fn kind(&self) -> Result<LiteralKind, SyntaxError> {
        LiteralKind::from_token(self.token()?)
    }
}

pub enum BlockModifier {
    Async(SyntaxToken),
    Unsafe(SyntaxToken),
    Try {
        try_token: SyntaxToken,
        bikeshed_token: Option<SyntaxToken>,
        result_type: Option<ast::Type>,
    },
    Const(SyntaxToken),
    AsyncGen(SyntaxToken),
    Gen(SyntaxToken),
    Label(ast::Label),
}

#[inline]
pub(crate) fn standalone_block<N: PartialEq, I: Iterator<Item = N>>(
    block: &N,
    parent: Option<N>,
    kind: impl Fn(&N) -> SyntaxKind,
    children: impl FnOnce(&N) -> I,
) -> bool {
    let Some(parent) = parent else { return true };
    let parent_kind = kind(&parent);
    if matches!(parent_kind, FOR_EXPR | IF_EXPR | WHILE_EXPR) {
        children(&parent)
            .find(|it| ast::Expr::can_cast(kind(it)))
            .map_or(true, |it| it == *block)
    } else {
        !matches!(parent_kind, LET_ELSE | FN | LOOP_EXPR | CONST_BLOCK_PAT)
    }
}

impl ast::BlockExpr {
    pub fn modifier(&self) -> Option<BlockModifier> {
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
    pub fn is_standalone(&self) -> bool {
        standalone_block(
            self.syntax(),
            self.syntax().parent(),
            SyntaxNode::kind,
            SyntaxNode::children,
        )
    }
}

#[test]
fn test_literal_with_attr() {
    let parse =
        ast::SourceFile::parse(r#"const _: &str = { #[attr] "Hello" };"#, parser::Edition::CURRENT);
    let Some(lit) = parse.tree().syntax().descendants().find_map(ast::Literal::cast) else {
        panic!("expected a literal");
    };
    let Ok(token) = lit.token() else { panic!("missing literal token") };
    assert_eq!(token.text(), r#""Hello""#);
}

impl ast::RecordExprField {
    /// Named call arguments share this node kind but have no parent record.
    pub fn parent_record_lit(&self) -> Option<ast::RecordExpr> {
        self.syntax
            .parent()
            .filter(|list| list.kind() == RECORD_EXPR_FIELD_LIST)?
            .parent()
            .and_then(ast::RecordExpr::cast)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CallableExpr {
    Call(ast::CallExpr),
    MethodCall(ast::MethodCallExpr),
}

impl ast::HasAttrs for CallableExpr {}
impl ast::HasArgList for CallableExpr {}

impl AstNode for CallableExpr {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::CALL_EXPR | SyntaxKind::METHOD_CALL_EXPR)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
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
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Call(it) => it.syntax(),
            Self::MethodCall(it) => it.syntax(),
        }
    }
}

impl MacroDef {
    pub fn args(&self) -> Option<TokenTree> {
        let (first, second) =
            first_two::<ast::TokenTree>(support::children::<ast::TokenTree>(self.syntax()));
        second.and(first)
    }

    pub fn body(&self) -> Option<TokenTree> {
        second_or_first::<ast::TokenTree>(support::children::<ast::TokenTree>(self.syntax()))
    }
}

impl ClosureExpr {
    pub fn body(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }
}
impl Const {
    pub fn body(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }
}
impl ast::Fn {
    pub fn body(&self) -> Option<BlockExpr> {
        support::child(&self.syntax)
    }
}
impl Static {
    pub fn body(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }
}
impl FormatArgsExpr {
    pub fn args(&self) -> AstChildren<FormatArgsArg> {
        support::children(&self.syntax)
    }
}

/// A direct argument of a call, including its label when present.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CallArg {
    Positional(Expr),
    Named(ast::RecordExprField),
}

impl AstNode for CallArg {
    fn can_cast(kind: SyntaxKind) -> bool {
        Expr::can_cast(kind) || kind == SyntaxKind::RECORD_EXPR_FIELD
    }

    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if syntax.kind() == SyntaxKind::RECORD_EXPR_FIELD {
            Some(Self::Named(ast::RecordExprField { syntax }))
        } else {
            Expr::cast(syntax).map(Self::Positional)
        }
    }

    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Positional(expr) => expr.syntax(),
            Self::Named(field) => field.syntax(),
        }
    }
}

impl core::fmt::Display for CallArg {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(self.syntax(), f)
    }
}

impl CallArg {
    pub fn name(&self) -> Option<ast::NameRef> {
        match self {
            Self::Positional(_) => None,
            Self::Named(field) => field.name_ref(),
        }
    }

    pub fn expr(&self) -> Option<Expr> {
        match self {
            Self::Positional(expr) => Some(expr.clone()),
            Self::Named(field) => field.expr(),
        }
    }

    pub fn is_named(&self) -> bool {
        matches!(self, Self::Named(_))
    }
}

impl ArgList {
    pub fn args(&self) -> AstChildren<Expr> {
        support::children(&self.syntax)
    }

    /// Positional and named arguments in source order.
    pub fn call_args(&self) -> AstChildren<CallArg> {
        support::children(&self.syntax)
    }

    pub fn named_args(&self) -> AstChildren<ast::RecordExprField> {
        support::children(&self.syntax)
    }

    pub fn has_named_args(&self) -> bool {
        self.named_args().next().is_some()
    }
}
