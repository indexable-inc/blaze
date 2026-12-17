//! Various extension methods to ast Expr Nodes, which are hard to code-generate.
//!
//! These methods should only do simple, shallow tasks related to the syntax of the node itself.

use crate::{
    SyntaxKind::{self, *},
    NodeOrToken, SyntaxError, SyntaxNode, SyntaxToken, T,
    ast::{
        self, ArgList, AstChildren, AstNode, BlockExpr, ClosureExpr, Const, Expr,
        FormatArgsArg, FormatArgsExpr, MacroDef, Static, TokenTree,
        node_ext::{block_head, second_or_first},
        operators::{ArithOp, BinaryOp, CmpOp, LogicOp, Ordering, RangeOp, UnaryOp},
        support,
    },
    match_ast,
};

use super::RangeItem;

impl ast::HasAttrs for ast::Expr {}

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
    fn can_cast(kind: SyntaxKind) -> bool {
        ast::BlockExpr::can_cast(kind) || ast::IfExpr::can_cast(kind)
    }

    fn cast(syntax: SyntaxNode) -> Option<Self> {
        match_ast!(match syntax {
            ast::BlockExpr(it) => Some(Self::Block(it)),
            ast::IfExpr(it) => Some(Self::IfExpr(it)),
            _ => None,
        })
    }

    fn syntax(&self) -> &SyntaxNode {
        match self {
            ElseBranch::Block(block_expr) => block_expr.syntax(),
            ElseBranch::IfExpr(if_expr) => if_expr.syntax(),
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
    let if_ = parse.tree().syntax().descendants().find_map(ast::IfExpr::cast).unwrap();
    assert_eq!(if_.then_branch().unwrap().syntax().text(), r#"{ "if" }"#);
    let elif = match if_.else_branch().unwrap() {
        ElseBranch::IfExpr(elif) => elif,
        ElseBranch::Block(_) => panic!("should be `else if`"),
    };
    assert_eq!(elif.then_branch().unwrap().syntax().text(), r#"{ "first elif" }"#);
    let elif = match elif.else_branch().unwrap() {
        ElseBranch::IfExpr(elif) => elif,
        ElseBranch::Block(_) => panic!("should be `else if`"),
    };
    assert_eq!(elif.then_branch().unwrap().syntax().text(), r#"{ "second elif" }"#);
    let elif = match elif.else_branch().unwrap() {
        ElseBranch::IfExpr(elif) => elif,
        ElseBranch::Block(_) => panic!("should be `else if`"),
    };
    assert_eq!(elif.then_branch().unwrap().syntax().text(), r#"{ "third elif" }"#);
    let else_ = match elif.else_branch().unwrap() {
        ElseBranch::Block(else_) => else_,
        ElseBranch::IfExpr(_) => panic!("should be `else`"),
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
    let if_ = parse.tree().syntax().descendants().find_map(ast::IfExpr::cast).unwrap();
    assert_eq!(if_.then_branch().unwrap().syntax().text(), r#"{ "if" }"#);
    let else_ = match if_.else_branch().unwrap() {
        ElseBranch::Block(else_) => else_,
        ElseBranch::IfExpr(_) => panic!("should be `else`"),
    };
    assert_eq!(else_.syntax().text(), r#"{ "else" }"#);
}

pub(crate) fn unary_op(kind: SyntaxKind) -> Option<UnaryOp> {
    if kind == T![*] {
        Some(UnaryOp::Deref)
    } else if kind == T![!] {
        Some(UnaryOp::Not)
    } else if kind == T![-] {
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
    let expr = parse.tree().syntax().descendants().find_map(ast::PrefixExpr::cast).unwrap();
    assert_eq!(expr.op_kind(), Some(UnaryOp::Not));
}

#[rustfmt::skip]
pub(crate) fn binary_op(kind: SyntaxKind) -> Option<BinaryOp> {
    if kind.is_trivia() {
        return None;
    }
    let ord = |ordering, strict| Some(BinaryOp::CmpOp(CmpOp::Ord { ordering, strict }));
    let assign = |op| Some(BinaryOp::Assignment { op: Some(op) });

    if kind == T![||] { return Some(BinaryOp::LogicOp(LogicOp::Or)); }
    if kind == T![&&] { return Some(BinaryOp::LogicOp(LogicOp::And)); }

    if kind == T![==] { return Some(BinaryOp::CmpOp(CmpOp::Eq { negated: false })); }
    if kind == T![!=] { return Some(BinaryOp::CmpOp(CmpOp::Eq { negated: true })); }
    if kind == T![<=] { return ord(Ordering::Less,    false); }
    if kind == T![>=] { return ord(Ordering::Greater, false); }
    if kind == T![<]  { return ord(Ordering::Less,    true); }
    if kind == T![>]  { return ord(Ordering::Greater, true); }

    if kind == T![+]  { return Some(BinaryOp::ArithOp(ArithOp::Add)); }
    if kind == T![*]  { return Some(BinaryOp::ArithOp(ArithOp::Mul)); }
    if kind == T![-]  { return Some(BinaryOp::ArithOp(ArithOp::Sub)); }
    if kind == T![/]  { return Some(BinaryOp::ArithOp(ArithOp::Div)); }
    if kind == T![%]  { return Some(BinaryOp::ArithOp(ArithOp::Rem)); }
    if kind == T![<<] { return Some(BinaryOp::ArithOp(ArithOp::Shl)); }
    if kind == T![>>] { return Some(BinaryOp::ArithOp(ArithOp::Shr)); }
    if kind == T![^]  { return Some(BinaryOp::ArithOp(ArithOp::BitXor)); }
    if kind == T![|]  { return Some(BinaryOp::ArithOp(ArithOp::BitOr)); }
    if kind == T![&]  { return Some(BinaryOp::ArithOp(ArithOp::BitAnd)); }

    if kind == T![=]   { return Some(BinaryOp::Assignment { op: None }); }
    if kind == T![+=]  { return assign(ArithOp::Add); }
    if kind == T![*=]  { return assign(ArithOp::Mul); }
    if kind == T![-=]  { return assign(ArithOp::Sub); }
    if kind == T![/=]  { return assign(ArithOp::Div); }
    if kind == T![%=]  { return assign(ArithOp::Rem); }
    if kind == T![<<=] { return assign(ArithOp::Shl); }
    if kind == T![>>=] { return assign(ArithOp::Shr); }
    if kind == T![^=]  { return assign(ArithOp::BitXor); }
    if kind == T![|=]  { return assign(ArithOp::BitOr); }
    if kind == T![&=]  { return assign(ArithOp::BitAnd); }

    if kind == T![?:]  { return Some(BinaryOp::Coalesce); }
    if kind == T![|>]  { return Some(BinaryOp::Pipe); }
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
            .map_or(false, |list| children(&list).any(|arg| kind(&arg) == UNDERSCORE_EXPR))
}

impl ast::BinExpr {
    /// Whether the pipe target has a direct `_` argument, excluding nested calls.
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
        let op = if k == T![..] {
            RangeOp::Exclusive
        } else if k == T![..=] {
            RangeOp::Inclusive
        } else {
            return None;
        };
        Some((ix, token, op))
    })
}

impl ast::RangeExpr {
    fn op_details(&self) -> Option<(usize, SyntaxToken, RangeOp)> {
        range_details(self.syntax().children_with_tokens(), SyntaxToken::kind)
    }

    pub fn is_range_full(&self) -> bool {
        support::children::<Expr>(&self.syntax).next().is_none()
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

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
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

macro_rules! literal_kind {
    ($token:ident) => {
        {
            let kind = $token.kind();
            if kind == INT_NUMBER {
                LiteralKind::IntNumber(ast::IntNumber { syntax: $token })
            } else if kind == FLOAT_NUMBER {
                LiteralKind::FloatNumber(ast::FloatNumber { syntax: $token })
            } else if kind == STRING {
                LiteralKind::String(ast::String { syntax: $token })
            } else if kind == F_STRING {
                LiteralKind::FString($token)
            } else if kind == REGEX_STRING {
                LiteralKind::RegexString($token)
            } else if kind == BYTE_STRING {
                LiteralKind::ByteString(ast::ByteString { syntax: $token })
            } else if kind == C_STRING {
                LiteralKind::CString(ast::CString { syntax: $token })
            } else if kind == CHAR {
                LiteralKind::Char(ast::Char { syntax: $token })
            } else if kind == BYTE {
                LiteralKind::Byte(ast::Byte { syntax: $token })
            } else if kind == TRUE_KW {
                LiteralKind::Bool(true)
            } else if kind == FALSE_KW {
                LiteralKind::Bool(false)
            } else {
                return Err($crate::SyntaxError::new("Invalid literal token", $token.text_range()));
            }
        }
    };
}
pub(crate) use literal_kind;

impl ast::Literal {
    pub fn token(&self) -> Result<SyntaxToken, SyntaxError> {
        leading_token(self.syntax().children_with_tokens(), |e| e.kind())
            .ok_or_else(|| SyntaxError::new("Missing literal token", self.syntax().text_range()))
    }

    pub fn kind(&self) -> Result<LiteralKind, SyntaxError> {
        let token = self.token()?;
        Ok(literal_kind!(token))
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

macro_rules! block_modifier {
    ($block:ident) => {
        $block.gen_token()
            .map(|v| {
                if $block.async_token().is_some() {
                    BlockModifier::AsyncGen(v)
                } else {
                    BlockModifier::Gen(v)
                }
            })
            .or_else(|| $block.async_token().map(BlockModifier::Async))
            .or_else(|| $block.unsafe_token().map(BlockModifier::Unsafe))
            .or_else(|| {
                let modifier = $block.try_block_modifier()?;
                let try_token = modifier.try_token()?;
                let bikeshed_token = modifier.bikeshed_token();
                let result_type = modifier.ty();
                Some(BlockModifier::Try { try_token, bikeshed_token, result_type })
            })
            .or_else(|| $block.const_token().map(BlockModifier::Const))
            .or_else(|| $block.label().map(BlockModifier::Label))
    };
}
pub(crate) use block_modifier;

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
        block_modifier!(self)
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
    let lit = parse.tree().syntax().descendants().find_map(ast::Literal::cast).unwrap();
    assert_eq!(lit.token().unwrap().text(), r#""Hello""#);
}

impl ast::RecordExprField {
    /// Returns the expected ancestor kind if the field is detached from its record.
    pub fn parent_record_lit(&self) -> Result<ast::RecordExpr, SyntaxKind> {
        self.syntax().ancestors().find_map(ast::RecordExpr::cast).ok_or(RECORD_EXPR)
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
    fn can_cast(kind: parser::SyntaxKind) -> bool
    where
        Self: Sized,
    {
        ast::CallExpr::can_cast(kind) || ast::MethodCallExpr::can_cast(kind)
    }

    fn cast(syntax: SyntaxNode) -> Option<Self>
    where
        Self: Sized,
    {
        if let Some(it) = ast::CallExpr::cast(syntax.clone()) {
            Some(Self::Call(it))
        } else {
            ast::MethodCallExpr::cast(syntax).map(Self::MethodCall)
        }
    }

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
impl ArgList {
    pub fn args(&self) -> AstChildren<Expr> {
        support::children(&self.syntax)
    }
}
