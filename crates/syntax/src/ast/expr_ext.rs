//! Various extension methods to ast Expr Nodes, which are hard to code-generate.
//!
//! These methods should only do simple, shallow tasks related to the syntax of the node itself.

use crate::{
    SyntaxKind::{self, *},
    SyntaxNode, SyntaxToken, T,
    ast::{
        self, ArgList, AstChildren, AstNode, BlockExpr, ClosureExpr, Const, Expr, Fn,
        FormatArgsArg, FormatArgsExpr, MacroDef, Static, TokenTree,
        node_ext::{block_head, second_or_first},
        operators::{ArithOp, BinaryOp, CmpOp, LogicOp, Ordering, RangeOp, UnaryOp},
        support,
    },
    match_ast,
};

use super::RangeItem;

impl ast::HasAttrs for ast::Expr {}

// Shared expression rules resolve `ast`, `support`, and the result enums in each
// caller, keeping owned handles and borrowed views on their own representation.
macro_rules! is_block_like {
    ($expr:expr) => {
        matches!(
            $expr,
            ast::Expr::IfExpr(_)
                | ast::Expr::LoopExpr(_)
                | ast::Expr::ForExpr(_)
                | ast::Expr::WhileExpr(_)
                | ast::Expr::BlockExpr(_)
        ) || matches!(
            $expr,
            ast::Expr::MatchExpr(m) if !m.is_postfix() && m.pipe_gt_token().is_none()
        )
    };
}
pub(crate) use is_block_like;

impl ast::Expr {
    pub fn is_block_like(&self) -> bool {
        is_block_like!(self)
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

// A token classifier recognizes a subset of SyntaxKind. Other tokens have no
// entry (including trivia interleaved with the operator).
macro_rules! classify_token {
    ($kind:expr, $missing:expr; $($key:expr => $value:expr,)+) => {{
        let kind = $kind;
        $(if kind == $key { $value } else)+ { $missing }
    }};
}
pub(crate) use classify_token;

pub(crate) fn unary_op(kind: SyntaxKind) -> Option<UnaryOp> {
    classify_token! { kind, None;
        T![*] => Some(UnaryOp::Deref),
        T![!] => Some(UnaryOp::Not),
        T![-] => Some(UnaryOp::Neg),
    }
}

macro_rules! leading_token {
    ($syntax:expr) => {
        $syntax
            .children_with_tokens()
            .find(|e| !ast::AnyAttr::can_cast(e.kind()) && !e.kind().is_trivia())
            .and_then(|e| e.into_token())
    };
}
pub(crate) use leading_token;

impl ast::PrefixExpr {
    pub fn op_kind(&self) -> Option<UnaryOp> {
        unary_op(self.op_token()?.kind())
    }

    pub fn op_token(&self) -> Option<SyntaxToken> {
        leading_token!(self.syntax())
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

pub(crate) fn binary_op(kind: SyntaxKind) -> Option<BinaryOp> {
    if kind.is_trivia() {
        return None;
    }
    #[rustfmt::skip]
    let op = classify_token! { kind, return None;
        T![||] => BinaryOp::LogicOp(LogicOp::Or),
        T![&&] => BinaryOp::LogicOp(LogicOp::And),

        T![==] => BinaryOp::CmpOp(CmpOp::Eq { negated: false }),
        T![!=] => BinaryOp::CmpOp(CmpOp::Eq { negated: true }),
        T![<=] => BinaryOp::CmpOp(CmpOp::Ord { ordering: Ordering::Less,    strict: false }),
        T![>=] => BinaryOp::CmpOp(CmpOp::Ord { ordering: Ordering::Greater, strict: false }),
        T![<]  => BinaryOp::CmpOp(CmpOp::Ord { ordering: Ordering::Less,    strict: true }),
        T![>]  => BinaryOp::CmpOp(CmpOp::Ord { ordering: Ordering::Greater, strict: true }),

        T![+]  => BinaryOp::ArithOp(ArithOp::Add),
        T![*]  => BinaryOp::ArithOp(ArithOp::Mul),
        T![-]  => BinaryOp::ArithOp(ArithOp::Sub),
        T![/]  => BinaryOp::ArithOp(ArithOp::Div),
        T![%]  => BinaryOp::ArithOp(ArithOp::Rem),
        T![<<] => BinaryOp::ArithOp(ArithOp::Shl),
        T![>>] => BinaryOp::ArithOp(ArithOp::Shr),
        T![^]  => BinaryOp::ArithOp(ArithOp::BitXor),
        T![|]  => BinaryOp::ArithOp(ArithOp::BitOr),
        T![&]  => BinaryOp::ArithOp(ArithOp::BitAnd),

        T![=]   => BinaryOp::Assignment { op: None },
        T![+=]  => BinaryOp::Assignment { op: Some(ArithOp::Add) },
        T![*=]  => BinaryOp::Assignment { op: Some(ArithOp::Mul) },
        T![-=]  => BinaryOp::Assignment { op: Some(ArithOp::Sub) },
        T![/=]  => BinaryOp::Assignment { op: Some(ArithOp::Div) },
        T![%=]  => BinaryOp::Assignment { op: Some(ArithOp::Rem) },
        T![<<=] => BinaryOp::Assignment { op: Some(ArithOp::Shl) },
        T![>>=] => BinaryOp::Assignment { op: Some(ArithOp::Shr) },
        T![^=]  => BinaryOp::Assignment { op: Some(ArithOp::BitXor) },
        T![|=]  => BinaryOp::Assignment { op: Some(ArithOp::BitOr) },
        T![&=]  => BinaryOp::Assignment { op: Some(ArithOp::BitAnd) },

        T![?:]  => BinaryOp::Coalesce,
        T![|>]  => BinaryOp::Pipe,
    };
    Some(op)
}

#[inline]
pub(crate) fn first_two<N>(mut children: impl Iterator<Item = N>) -> (Option<N>, Option<N>) {
    (children.next(), children.next())
}

macro_rules! binary_details {
    ($syntax:expr) => {
        $syntax.children_with_tokens().find_map(|child| {
            let token = child.into_token()?;
            let op = $crate::ast::expr_ext::binary_op(token.kind())?;
            Some((token, op))
        })
    };
}
pub(crate) use binary_details;

macro_rules! pipe_has_placeholder {
    ($bin:expr) => {
        $bin.op_kind() == Some(BinaryOp::Pipe)
            && $bin.rhs().map_or(false, |rhs| {
                CallableExpr::can_cast(rhs.syntax().kind())
                    && support::child::<ast::ArgList>(rhs.syntax()).map_or(false, |list| {
                        list.args().any(|arg| matches!(arg, ast::Expr::UnderscoreExpr(_)))
                    })
            })
    };
}
pub(crate) use pipe_has_placeholder;

impl ast::BinExpr {
    /// Whether the pipe target has a direct `_` argument, excluding nested calls.
    pub fn has_placeholder(&self) -> bool {
        pipe_has_placeholder!(self)
    }

    pub fn op_details(&self) -> Option<(SyntaxToken, BinaryOp)> {
        binary_details!(self.syntax())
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

macro_rules! range_details {
    ($syntax:expr) => {
        $syntax.children_with_tokens().enumerate().find_map(|(ix, child)| {
            let token = child.into_token()?;
            let bin_op = $crate::ast::expr_ext::classify_token! { token.kind(), return None;
                T![..] => RangeOp::Exclusive,
                T![..=] => RangeOp::Inclusive,
            };
            Some((ix, token, bin_op))
        })
    };
}
pub(crate) use range_details;

impl ast::RangeExpr {
    fn op_details(&self) -> Option<(usize, SyntaxToken, RangeOp)> {
        range_details!(self.syntax())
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
    ($token:ident, $invalid:expr) => {
        $crate::ast::expr_ext::classify_token! { $token.kind(), $invalid;
            INT_NUMBER => LiteralKind::IntNumber(ast::IntNumber { syntax: $token }),
            FLOAT_NUMBER => LiteralKind::FloatNumber(ast::FloatNumber { syntax: $token }),
            STRING => LiteralKind::String(ast::String { syntax: $token }),
            F_STRING => LiteralKind::FString($token),
            REGEX_STRING => LiteralKind::RegexString($token),
            BYTE_STRING => LiteralKind::ByteString(ast::ByteString { syntax: $token }),
            C_STRING => LiteralKind::CString(ast::CString { syntax: $token }),
            CHAR => LiteralKind::Char(ast::Char { syntax: $token }),
            BYTE => LiteralKind::Byte(ast::Byte { syntax: $token }),
            TRUE_KW => LiteralKind::Bool(true),
            FALSE_KW => LiteralKind::Bool(false),
        }
    };
}
pub(crate) use literal_kind;

impl ast::Literal {
    pub fn token(&self) -> SyntaxToken {
        leading_token!(self.syntax()).unwrap()
    }

    pub fn kind(&self) -> LiteralKind {
        let token = self.token();
        literal_kind!(token, unreachable!())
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

macro_rules! standalone_block {
    ($syntax:expr) => {{
        let block = $syntax;
        match block.parent() {
            Some(parent) if matches!(parent.kind(), FOR_EXPR | IF_EXPR | WHILE_EXPR) => {
                parent
                    .children()
                    .find(|it| ast::Expr::can_cast(it.kind()))
                    .map_or(true, |it| it == *block)
            }
            Some(parent) => !matches!(parent.kind(), LET_ELSE | FN | LOOP_EXPR | CONST_BLOCK_PAT),
            None => true,
        }
    }};
}
pub(crate) use standalone_block;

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
        standalone_block!(self.syntax())
    }
}

#[test]
fn test_literal_with_attr() {
    let parse =
        ast::SourceFile::parse(r#"const _: &str = { #[attr] "Hello" };"#, parser::Edition::CURRENT);
    let lit = parse.tree().syntax().descendants().find_map(ast::Literal::cast).unwrap();
    assert_eq!(lit.token().text(), r#""Hello""#);
}

impl ast::RecordExprField {
    pub fn parent_record_lit(&self) -> ast::RecordExpr {
        self.syntax().ancestors().find_map(ast::RecordExpr::cast).unwrap()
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
impl Fn {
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
