//! Recursive-descent + precedence-climbing parser for `blaze-sh`.
//!
//! Pure, sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`. Every allocation goes into the
//! caller's [`Alloc`], and every loop and recursion is explicitly bounded.

use blaze_own::cap::{Box, String, Vec};
use blaze_own::{ARc, Alloc, Rc, Share};

use crate::Scoped;
use crate::ast::{
    AssignOp, AssignTarget, BinaryOp, Block, CallArg, CallExpr, Expr, ExprKind, InterpPart,
    MatchArm, ParamDef, ParamKind, PathKey, PathStep, Pattern, Stmt, TypeAnn, UnaryOp,
};
use crate::error::{ErrorKind, ShellError};
use crate::lex::{Keyword, LexInterpPart, TokKind, Token, tokenize};
use crate::span::Span;

/// Depth budget for nested expressions, blocks, calls, and patterns.
pub const MAX_PARSE_DEPTH: usize = 128;

// A full expression keeps the entire precedence ladder on the stack while
// parsing a nested primary (including a projection's field expressions).
const EXTRA_EXPR_DEPTH: usize = 3;

const MAX_STMTS: usize = 65_536;
const MAX_PIPELINE_STAGES: usize = 1_024;
const MAX_CALL_ARGS: usize = 4_096;
const MAX_CONTAINER_ITEMS: usize = 65_536;
const MAX_PATH_STEPS: usize = 256;
const MAX_MATCH_ARMS: usize = 4_096;
const MAX_PARAMS: usize = 256;

/// Lex and parse a complete `blaze-sh` source string into a [`Block`].
pub fn parse<'a>(src: &str, alloc: Alloc<'a>) -> Result<Block<'a>, ShellError<'a>> {
    let tokens = tokenize(src, alloc)?;
    let mut parser = Parser::new(src, tokens.as_slice(), 0);
    with alloc = alloc { parser.parse_block(false) }
}

#[derive(Clone, Copy)]
struct ParseFlags {
    /// Inside `where <predicate>`: bare identifiers parse as `ExprKind::BarePath`.
    bare_path_mode: bool,
    /// Inside `if`/`while`/`for`/`match` headers: stop command arguments before `{`.
    stop_at_lbrace: bool,
    /// Inside a `match` arm body: stop command arguments before `,`.
    stop_at_comma: bool,
    /// Inside a list literal `[a b c]` (outside `where`): bare identifiers parse as strings.
    list_bare_words: bool,
    /// Inside a comma-less list `[1 -2 3]`: space + `-` touching a number starts the next element.
    in_list: bool,
}

impl ParseFlags {
    const DEFAULT: ParseFlags = ParseFlags {
        bare_path_mode: false,
        stop_at_lbrace: false,
        stop_at_comma: false,
        list_bare_words: false,
        in_list: false,
    };
}

struct Parser<'s, 't, 'a> {
    src: &'s str,
    tokens: &'t [Token<'a>],
    pos: usize,
    depth: usize,
    // Extra AST depth built iteratively inside the current recursive parse.
    folds: usize,
    flags: ParseFlags,
}

impl<'s, 't, 'a> Parser<'s, 't, 'a> {
    fn new(src: &'s str, tokens: &'t [Token<'a>], depth: usize) -> Self {
        Parser {
            src,
            tokens,
            pos: 0,
            depth,
            folds: 0,
            flags: ParseFlags::DEFAULT,
        }
    }

    #[inline]
    fn nested<T>(
        &mut self,
        span: Span,
        f: impl FnOnce(&mut Self) -> Result<T, ShellError<'a>>,
    ) -> Result<T, ShellError<'a>> using alloc: Alloc<'a> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(ShellError::new(
                ErrorKind::Budget,
                span,
                "maximum parse nesting depth exceeded",
                alloc,
            ));
        }
        self.depth += 1;
        let parent = self.folds;
        self.folds = 0;
        let res = f(self);
        // Sibling expressions contribute their maximum depth, not their sum.
        self.folds = parent.max(self.folds);
        self.depth -= 1;
        res
    }

    // Left folds grow a recursive tree even though the parser stack stays flat.
    // Charge before boxing so dropping a rejected tree is bounded too.
    fn charge_fold(&mut self, span: Span) -> Result<(), ShellError<'a>> using alloc: Alloc<'a> {
        if self.depth + self.folds >= MAX_PARSE_DEPTH {
            return Err(self.err_budget(span, "maximum expression depth exceeded"));
        }
        self.folds += 1;
        Ok(())
    }

    #[inline]
    fn with_flags<T>(
        &mut self,
        flags: ParseFlags,
        f: impl FnOnce(&mut Self) -> Result<T, ShellError<'a>>,
    ) -> Result<T, ShellError<'a>> {
        let prev = self.flags;
        self.flags = flags;
        let res = f(self);
        self.flags = prev;
        res
    }

    #[inline]
    fn peek(&self) -> Option<&'t Token<'a>> {
        match self.tokens.get(self.pos) {
            Some(tok) if !matches!(tok.kind, TokKind::Eof) => Some(tok),
            Some(_) | None => None,
        }
    }

    #[inline]
    fn peek_at(&self, offset: usize) -> Option<&'t Token<'a>> {
        match self.tokens.get(self.pos.checked_add(offset)?) {
            Some(tok) if !matches!(tok.kind, TokKind::Eof) => Some(tok),
            Some(_) | None => None,
        }
    }

    #[inline]
    fn is_eof(&self) -> bool {
        self.peek().is_none()
    }

    #[inline]
    fn cur_span(&self) -> Span {
        if let Some(tok) = self.tokens.get(self.pos) {
            tok.span
        } else {
            Span::from_usize(self.src.len(), self.src.len())
        }
    }

    #[inline]
    fn prev_span(&self) -> Span {
        self.pos.checked_sub(1)
            .and_then(|idx| self.tokens.get(idx))
            .map_or(Span::ZERO, |tok| tok.span)
    }

    #[inline]
    fn bump(&mut self) -> Result<&'t Token<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let Some(tok) = self.peek() else {
            return Err(self.err(self.cur_span(), "unexpected end of input"));
        };
        self.pos += 1;
        Ok(tok)
    }

    #[inline]
    fn skip_newlines(&mut self) {
        while matches!(self.peek(), Some(Token { kind: TokKind::Newline, .. })) {
            self.pos += 1;
        }
    }

    #[inline]
    fn skip_stmt_seps(&mut self) {
        while matches!(
            self.peek(),
            Some(Token { kind: TokKind::Newline | TokKind::Semi, .. })
        ) {
            self.pos += 1;
        }
    }

    #[inline]
    fn peek_is_kw(&self, kw: Keyword) -> bool {
        matches!(self.peek(), Some(Token { kind: TokKind::Kw(k), .. }) if *k == kw)
    }

    #[inline]
    fn eat_kw(&mut self, kw: Keyword) -> Option<Span> {
        if self.peek_is_kw(kw) {
            let span = self.cur_span();
            self.pos += 1;
            Some(span)
        } else {
            None
        }
    }

    fn err(&self, span: Span, msg: &str) -> ShellError<'a> using alloc: Alloc<'a> {
        ShellError::new(ErrorKind::Parse, span, msg, alloc)
    }

    fn err_budget(&self, span: Span, msg: &str) -> ShellError<'a> using alloc: Alloc<'a> {
        ShellError::new(ErrorKind::Budget, span, msg, alloc)
    }

    fn expect_lbrace(&mut self, what: &str) -> Result<Span, ShellError<'a>> using alloc: Alloc<'a> {
        if matches!(self.peek(), Some(Token { kind: TokKind::LBrace, .. })) {
            Ok(self.bump()?.span)
        } else {
            Err(self.err(self.cur_span(), what))
        }
    }

    fn expect_rbrace(&mut self) -> Result<Span, ShellError<'a>> using alloc: Alloc<'a> {
        if matches!(self.peek(), Some(Token { kind: TokKind::RBrace, .. })) {
            Ok(self.bump()?.span)
        } else {
            Err(self.err(self.cur_span(), "expected `}`"))
        }
    }

    fn expect_rparen(&mut self) -> Result<Span, ShellError<'a>> using alloc: Alloc<'a> {
        if matches!(self.peek(), Some(Token { kind: TokKind::RParen, .. })) {
            Ok(self.bump()?.span)
        } else {
            Err(self.err(self.cur_span(), "expected `)`"))
        }
    }

    fn expect_rbracket(&mut self) -> Result<Span, ShellError<'a>> using alloc: Alloc<'a> {
        if matches!(self.peek(), Some(Token { kind: TokKind::RBracket, .. })) {
            Ok(self.bump()?.span)
        } else {
            Err(self.err(self.cur_span(), "expected `]`"))
        }
    }

    fn token_word_arc(&self, tok: &Token<'a>) -> Option<ARc<'a, str>> using alloc: Alloc<'a> {
        if let TokKind::Ident(s) = &tok.kind {
            Some(s.share())
        } else if let TokKind::Kw(kw) = &tok.kind {
            Some(Rc::from_str_in(kw.as_str(), alloc))
        } else {
            None
        }
    }

    fn token_key(&self, tok: &Token<'a>) -> Option<ARc<'a, str>> using alloc: Alloc<'a> {
        if let TokKind::Str(s) = &tok.kind {
            Some(s.share())
        } else {
            self.token_word_arc(tok)
        }
    }

    /// Parse a sequence of statements until `}` (if `stop_at_rbrace`) or EOF.
    fn parse_block(&mut self, stop_at_rbrace: bool) -> Result<Block<'a>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let start = self.cur_span();
        let mut stmts = Scoped::new(Vec::new(), alloc);
        let mut end = start;

        loop {
            self.skip_stmt_seps();
            if self.is_eof() {
                break;
            }
            if stop_at_rbrace && matches!(self.peek(), Some(Token { kind: TokKind::RBrace, .. })) {
                break;
            }
            if stmts.as_slice().len() >= MAX_STMTS {
                return Err(self.err_budget(self.cur_span(), "statement count limit exceeded"));
            }
            let stmt = self.parse_stmt()?;
            end = stmt_span(&stmt);
            stmts.inner_mut().push(stmt);

            // Require separator or block end between statements.
            match self.peek() {
                None => break,
                Some(Token { kind: TokKind::Newline | TokKind::Semi, .. }) => {
                    self.skip_stmt_seps();
                }
                Some(Token { kind: TokKind::RBrace, .. }) if stop_at_rbrace => break,
                Some(tok) => {
                    return Err(self.err(
                        tok.span,
                        "unexpected token after statement (expected newline, `;`, or `}`)",
                    ));
                }
            }
        }

        let span = stmts.as_slice().first().map_or(start, |stmt| stmt_span(stmt).merge(end));
        Ok(Block { stmts, span })
    }

    fn parse_braced_block(&mut self, what: &str) -> Result<Block<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let open = self.expect_lbrace(what)?;
        let mut block = self.nested(open, |p| p.with_flags(ParseFlags::DEFAULT, |p| p.parse_block(true)))?;
        let close = self.expect_rbrace()?;
        block.span = open.merge(close);
        Ok(block)
    }

    fn parse_stmt(&mut self) -> Result<Stmt<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let span = self.cur_span();
        self.nested(span, |p| {
            let Some(tok) = p.peek() else {
                return Err(p.err(span, "expected statement"));
            };
            match &tok.kind {
                TokKind::Kw(Keyword::Let) => p.parse_let(false),
                TokKind::Kw(Keyword::Mut) => p.parse_let(true),
                TokKind::Kw(Keyword::Def) => p.parse_def(),
                TokKind::Kw(Keyword::Alias) => p.parse_alias(),
                TokKind::Kw(Keyword::For) => p.parse_for(),
                TokKind::Kw(Keyword::While) => p.parse_while(),
                TokKind::Kw(Keyword::Loop) => p.parse_loop(),
                TokKind::Kw(Keyword::Break) => {
                    let s = p.bump()?.span;
                    Ok(Stmt::Break(s))
                }
                TokKind::Kw(Keyword::Continue) => {
                    let s = p.bump()?.span;
                    Ok(Stmt::Continue(s))
                }
                TokKind::Kw(Keyword::Return) => p.parse_return(),
                TokKind::Var(_) => {
                    if let Some(assign) = p.try_parse_assign()? {
                        Ok(assign)
                    } else {
                        let expr = p.parse_pipeline()?;
                        Ok(Stmt::Expr(expr))
                    }
                }
                TokKind::Kw(
                    Keyword::If | Keyword::Else | Keyword::Match | Keyword::In | Keyword::Try
                    | Keyword::Catch | Keyword::True | Keyword::False
                    | Keyword::Null | Keyword::And | Keyword::Or
                    | Keyword::Xor | Keyword::Not | Keyword::NotIn
                    | Keyword::StartsWith | Keyword::EndsWith | Keyword::Mod
                    | Keyword::Rust,
                ) | TokKind::Ident(_) | TokKind::Dollar | TokKind::Int(_)
                | TokKind::Float(_) | TokKind::Size(_) | TokKind::Duration(_)
                | TokKind::Str(_) | TokKind::Interp(_) | TokKind::RustCell(_)
                | TokKind::DotDotDot | TokKind::DotDotLt | TokKind::DotDot
                | TokKind::PlusPlusEq | TokKind::PlusPlus | TokKind::PlusEq
                | TokKind::MinusEq | TokKind::StarEq | TokKind::SlashEq
                | TokKind::StarStar | TokKind::SlashSlash | TokKind::EqEq
                | TokKind::BangEq | TokKind::LtEq | TokKind::GtEq
                | TokKind::EqTilde | TokKind::BangTilde | TokKind::FatArrow
                | TokKind::QuestionDot | TokKind::Pipe | TokKind::Semi
                | TokKind::Newline | TokKind::Comma | TokKind::Colon
                | TokKind::Dot | TokKind::Question | TokKind::Eq | TokKind::Plus
                | TokKind::Minus | TokKind::Star | TokKind::Slash | TokKind::Lt
                | TokKind::Gt | TokKind::LParen | TokKind::RParen
                | TokKind::LBracket | TokKind::RBracket | TokKind::LBrace
                | TokKind::RBrace | TokKind::Caret | TokKind::Tilde
                | TokKind::At | TokKind::Bang | TokKind::Other(_) | TokKind::Eof => {
                    let expr = p.parse_pipeline()?;
                    Ok(Stmt::Expr(expr))
                }
            }
        })
    }

    fn parse_let(&mut self, mut mutable: bool) -> Result<Stmt<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `let` or `mut`
        if !mutable && self.eat_kw(Keyword::Mut).is_some() {
            mutable = true;
        }

        let name = self.parse_binding_name("expected variable name")?;
        let ty = if matches!(self.peek(), Some(Token { kind: TokKind::Colon, .. })) {
            self.pos += 1;
            Some(self.parse_type_ann()?)
        } else {
            None
        };

        if !matches!(self.peek(), Some(Token { kind: TokKind::Eq, .. })) {
            return Err(self.err(self.cur_span(), "expected `=` in variable binding"));
        }
        self.pos += 1;

        let value = self.with_flags(ParseFlags::DEFAULT, |p| p.parse_pipeline())?;
        let span = start.merge(value.span);
        Ok(Stmt::Let { name, mutable, ty, value, span })
    }

    fn parse_binding_name(&mut self, msg: &str) -> Result<ARc<'a, str>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let Some(tok) = self.peek() else {
            return Err(self.err(self.cur_span(), msg));
        };
        let (TokKind::Ident(s) | TokKind::Var(s)) = &tok.kind else {
            return Err(self.err(tok.span, msg));
        };
        let name = s.share();
        self.pos += 1;
        Ok(name)
    }

    fn parse_type_ann(&mut self) -> Result<TypeAnn, ShellError<'a>> using alloc: Alloc<'a> {
        let Some(tok) = self.peek() else {
            return Err(self.err(self.cur_span(), "expected type name after `:`"));
        };
        let span = tok.span;
        let word = token_word(tok)
            .ok_or_else(|| self.err(span, "expected type name after `:`"))?;
        let ty = TypeAnn::from_name(word)
            .ok_or_else(|| self.err(span, "unknown type annotation"))?;
        self.pos += 1;
        Ok(ty)
    }

    /// Speculatively parse `$var[.path...] (=|+=|-=|*=|/=|++=) pipeline`.
    fn try_parse_assign(&mut self) -> Result<Option<Stmt<'a>>, ShellError<'a>> using alloc: Alloc<'a> {
        let saved = self.pos;
        let Some(Token { kind: TokKind::Var(var), span: var_span }) = self.peek() else {
            return Ok(None);
        };
        let var = var.share();
        let var_span = *var_span;
        self.pos += 1;

        let mut path = Scoped::new(Vec::new(), alloc);
        let mut target_end = var_span;

        while let Some(tok) = self.peek() {
            if !matches!(tok.kind, TokKind::Dot | TokKind::QuestionDot) {
                break;
            }
            let optional = matches!(tok.kind, TokKind::QuestionDot);
            if path.as_slice().len() >= MAX_PATH_STEPS {
                return Err(self.err_budget(tok.span, "cell path exceeds maximum step count"));
            }
            let dot_span = tok.span;
            self.pos += 1;
            let Some(step) = self.try_parse_path_step(dot_span, optional) else {
                self.pos = saved;
                return Ok(None);
            };
            target_end = step.span;
            path.inner_mut().push(step);
        }

        let op = match self.peek().map(|t| &t.kind) {
            Some(TokKind::Eq) => AssignOp::Set,
            Some(TokKind::PlusEq) => AssignOp::AddSet,
            Some(TokKind::MinusEq) => AssignOp::SubSet,
            Some(TokKind::StarEq) => AssignOp::MulSet,
            Some(TokKind::SlashEq) => AssignOp::DivSet,
            Some(TokKind::PlusPlusEq) => AssignOp::AppendSet,
            Some(_) | None => {
                self.pos = saved;
                return Ok(None);
            }
        };
        self.pos += 1; // consume assignment operator

        let value = self.with_flags(ParseFlags::DEFAULT, |p| p.parse_pipeline())?;
        let target_span = var_span.merge(target_end);
        let span = var_span.merge(value.span);
        Ok(Some(Stmt::Assign {
            target: AssignTarget { var, path, span: target_span },
            op,
            value,
            span,
        }))
    }

    fn parse_def(&mut self) -> Result<Stmt<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `def`
        let Some(name_tok) = self.peek() else {
            return Err(self.err(self.cur_span(), "expected command name after `def`"));
        };
        let Some(name) = self.token_key(name_tok) else {
            return Err(self.err(name_tok.span, "expected command name after `def`"));
        };
        self.pos += 1;

        let mut params = Scoped::new(Vec::new(), alloc);
        if matches!(self.peek(), Some(Token { kind: TokKind::LBracket, .. })) {
            self.pos += 1; // `[`
            loop {
                self.skip_newlines();
                if matches!(self.peek(), Some(Token { kind: TokKind::RBracket, .. })) {
                    self.pos += 1;
                    break;
                }
                if self.is_eof() {
                    return Err(self.err(self.cur_span(), "unterminated parameter list `[...]` in `def`"));
                }
                if params.as_slice().len() >= MAX_PARAMS {
                    return Err(self.err_budget(self.cur_span(), "parameter count limit exceeded"));
                }
                let param = self.parse_param_def()?;
                params.inner_mut().push(param);
                self.skip_newlines();
                if matches!(self.peek(), Some(Token { kind: TokKind::Comma, .. })) {
                    self.pos += 1;
                }
            }
        }

        self.skip_newlines();
        let body = self.parse_braced_block("expected `{` to start `def` body")?;
        let span = start.merge(body.span);
        Ok(Stmt::Def {
            name,
            params,
            body: Rc::new_in(body, alloc),
            span,
        })
    }

    fn parse_param_def(&mut self) -> Result<ParamDef<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.cur_span();

        // Rest parameter: `...rest[: ty]`
        if matches!(self.peek(), Some(Token { kind: TokKind::DotDotDot, .. })) {
            self.pos += 1;
            let name = self.parse_binding_name("expected parameter name after `...`")?;
            let ty = if matches!(self.peek(), Some(Token { kind: TokKind::Colon, .. })) {
                self.pos += 1;
                Some(self.parse_type_ann()?)
            } else {
                None
            };
            let span = start.merge(self.prev_span());
            return Ok(ParamDef {
                name,
                short: None,
                kind: ParamKind::Rest,
                ty,
                default: None,
                span,
            });
        }

        // Flag / named option parameter: `--flag(-f)` or `--opt(-o): int = 5`
        if matches!(self.peek(), Some(Token { kind: TokKind::Minus, .. })) {
            let m1 = self.bump()?.span;
            let is_long = matches!(self.peek(), Some(Token { kind: TokKind::Minus, span, .. }) if span.start == m1.end);
            if !is_long {
                return Err(self.err(m1, "expected `--name` for flag/named parameter in `def`"));
            }
            let m2 = self.bump()?.span;
            let Some(name_tok) = self.peek() else {
                return Err(self.err(self.cur_span(), "expected flag name after `--`"));
            };
            if name_tok.span.start != m2.end {
                return Err(self.err(name_tok.span, "expected flag name immediately after `--`"));
            }
            let name = self
                .token_word_arc(name_tok)
                .ok_or_else(|| self.err(name_tok.span, "expected flag name after `--`"))?;
            self.pos += 1;

            // Optional short alias `(-f)`
            let mut short = None;
            if matches!(self.peek(), Some(Token { kind: TokKind::LParen, .. })) {
                self.pos += 1;
                if !matches!(self.peek(), Some(Token { kind: TokKind::Minus, .. })) {
                    return Err(self.err(self.cur_span(), "expected `-x` inside short flag `(-x)`"));
                }
                self.pos += 1;
                let Some(short_tok) = self.peek() else {
                    return Err(self.err(self.cur_span(), "expected single character short flag"));
                };
                let short_span = short_tok.span;
                let word = token_word(short_tok)
                    .ok_or_else(|| self.err(short_span, "expected single character short flag"))?;
                let mut chars = word.chars();
                let ch = chars
                    .next()
                    .ok_or_else(|| self.err(short_span, "expected single character short flag"))?;
                if chars.next().is_some() {
                    return Err(self.err(short_span, "short flag alias must be a single character"));
                }
                self.pos += 1;
                self.expect_rparen()?;
                short = Some(ch);
            }

            let ty = if matches!(self.peek(), Some(Token { kind: TokKind::Colon, .. })) {
                self.pos += 1;
                Some(self.parse_type_ann()?)
            } else {
                None
            };

            let default = if matches!(self.peek(), Some(Token { kind: TokKind::Eq, .. })) {
                self.pos += 1;
                Some(self.with_flags(ParseFlags::DEFAULT, |p| p.parse_expr())?)
            } else {
                None
            };

            let kind = if ty.is_some() || default.is_some() {
                ParamKind::Named
            } else {
                ParamKind::Flag
            };
            let span = start.merge(self.prev_span());
            return Ok(ParamDef { name, short, kind, ty, default, span });
        }

        // Positional parameter: `a`, `a?`, `a: int`, `a: int = 1`
        let name = self.parse_binding_name("expected parameter name in `def`")?;
        let mut kind = ParamKind::Positional;
        if matches!(self.peek(), Some(Token { kind: TokKind::Question, .. })) {
            self.pos += 1;
            kind = ParamKind::OptionalPositional;
        }
        let ty = if matches!(self.peek(), Some(Token { kind: TokKind::Colon, .. })) {
            self.pos += 1;
            Some(self.parse_type_ann()?)
        } else {
            None
        };
        let default = if matches!(self.peek(), Some(Token { kind: TokKind::Eq, .. })) {
            self.pos += 1;
            kind = ParamKind::OptionalPositional;
            Some(self.with_flags(ParseFlags::DEFAULT, |p| p.parse_expr())?)
        } else {
            None
        };
        let span = start.merge(self.prev_span());
        Ok(ParamDef { name, short: None, kind, ty, default, span })
    }

    fn parse_alias(&mut self) -> Result<Stmt<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `alias`
        let Some(name_tok) = self.peek() else {
            return Err(self.err(self.cur_span(), "expected alias name after `alias`"));
        };
        let name = self
            .token_word_arc(name_tok)
            .ok_or_else(|| self.err(name_tok.span, "expected alias name after `alias`"))?;
        self.pos += 1;

        if !matches!(self.peek(), Some(Token { kind: TokKind::Eq, .. })) {
            return Err(self.err(self.cur_span(), "expected `=` after alias name"));
        }
        self.pos += 1;

        // Capture rest of line (up to Newline or Eof) directly from source text.
        let mut first_span: Option<Span> = None;
        let mut last_span = self.prev_span();
        while let Some(tok) = self.peek() {
            if matches!(tok.kind, TokKind::Newline) {
                break;
            }
            if first_span.is_none() {
                first_span = Some(tok.span);
            }
            last_span = tok.span;
            self.pos += 1;
        }
        let Some(first) = first_span else {
            return Err(self.err(self.cur_span(), "expected expansion text after `=` in `alias`"));
        };
        let exp_span = first.merge(last_span);
        let expansion = Rc::from_str_in(exp_span.slice(self.src).trim(), alloc);
        let span = start.merge(exp_span);
        Ok(Stmt::Alias { name, expansion, span })
    }

    fn parse_for(&mut self) -> Result<Stmt<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `for`
        let var = self.parse_binding_name("expected loop variable name after `for`")?;
        if self.eat_kw(Keyword::In).is_none() {
            return Err(self.err(self.cur_span(), "expected `in` after `for` loop variable"));
        }
        let iter = self.with_flags(
            ParseFlags { stop_at_lbrace: true, ..ParseFlags::DEFAULT },
            |p| p.parse_stage(),
        )?;
        let body = self.parse_braced_block("expected `{` to start `for` loop body")?;
        let span = start.merge(body.span);
        Ok(Stmt::For { var, iter, body, span })
    }

    fn parse_while(&mut self) -> Result<Stmt<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `while`
        let cond = self.with_flags(
            ParseFlags { stop_at_lbrace: true, ..ParseFlags::DEFAULT },
            |p| p.parse_stage(),
        )?;
        let body = self.parse_braced_block("expected `{` to start `while` loop body")?;
        let span = start.merge(body.span);
        Ok(Stmt::While { cond, body, span })
    }

    fn parse_loop(&mut self) -> Result<Stmt<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `loop`
        let body = self.parse_braced_block("expected `{` to start `loop` body")?;
        let span = start.merge(body.span);
        Ok(Stmt::Loop { body, span })
    }

    fn parse_return(&mut self) -> Result<Stmt<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `return`
        let has_val = !matches!(
            self.peek().map(|t| &t.kind),
            None
                | Some(
                    TokKind::Newline
                        | TokKind::Semi
                        | TokKind::RBrace
                        | TokKind::RParen
                        | TokKind::RBracket
                        | TokKind::Pipe
                )
        );
        if has_val {
            let val = self.parse_pipeline()?;
            let span = start.merge(val.span);
            Ok(Stmt::Return { value: Some(val), span })
        } else {
            Ok(Stmt::Return { value: None, span: start })
        }
    }

    /// Parse a pipeline `stage1 | stage2 | ...` (allowing newlines after `|`).
    fn parse_pipeline(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        // Leading `|` continues directly from the previous command's output (`$_` via `DotSubject`):
        // e.g. `| compact | uniq` or `| where size > 1kb | sort -size`.
        let first = if matches!(self.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
            Expr {
                kind: ExprKind::DotSubject,
                span: self.cur_span(),
            }
        } else {
            self.parse_stage()?
        };
        if !matches!(self.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
            return Ok(first);
        }

        let start = first.span;
        let mut end = start;
        let mut stages = Scoped::new(Vec::new(), alloc);
        stages.inner_mut().push(first);

        while matches!(self.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
            self.pos += 1; // consume `|`
            self.skip_newlines();
            if stages.as_slice().len() >= MAX_PIPELINE_STAGES {
                return Err(self.err_budget(self.cur_span(), "pipeline stage limit exceeded"));
            }
            let stage = self.parse_stage()?;
            end = stage.span;
            stages.inner_mut().push(stage);
        }

        Ok(Expr {
            kind: ExprKind::Pipeline(stages),
            span: start.merge(end),
        })
    }

    /// Parse a single pipeline stage: either an expression (control flow, literal, var,
    /// container, unary, binary) or a command call (`ls -la`, `^git status`, `./tool`).
    fn parse_stage(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let span = self.cur_span();
        self.nested(span, |p| {
            let Some(tok) = p.peek() else {
                return Err(p.err(span, "expected expression or command"));
            };

            if p.flags.bare_path_mode {
                return p.parse_expr();
            }

            match &tok.kind {
                // Forced external command `^cmd ...`
                TokKind::Caret => p.parse_call(true),

                // Control-flow & literal/expression starters -> full expression parser
                TokKind::RustCell(_)
                | TokKind::Kw(
                    Keyword::If
                        | Keyword::Match
                        | Keyword::Try
                        | Keyword::True
                        | Keyword::False
                        | Keyword::Null
                        | Keyword::Not,
                )
                | TokKind::Int(_)
                | TokKind::Float(_)
                | TokKind::Size(_)
                | TokKind::Duration(_)
                | TokKind::Str(_)
                | TokKind::Interp(_)
                | TokKind::Var(_)
                | TokKind::Dollar
                | TokKind::LParen
                | TokKind::LBracket
                | TokKind::LBrace
                | TokKind::Minus
                | TokKind::DotDotLt => p.parse_expr(),

                // `../foo` is a command path; `..10` or `..` is a prefix range expression.
                TokKind::DotDot => {
                    let touches_slash = matches!(
                        p.peek_at(1),
                        Some(Token { kind: TokKind::Slash, span: s, .. }) if s.start == tok.span.end
                    );
                    if touches_slash {
                        p.parse_call(false)
                    } else {
                        p.parse_expr()
                    }
                }

                // `./foo` is a command path (unless `./data.json` with a structured data extension);
                // `.` / `.field.0` / `?.field` is an implicit-subject expression operating on `$in` / `$_`.
                TokKind::Dot => {
                    let touches_slash = matches!(
                        p.peek_at(1),
                        Some(Token { kind: TokKind::Slash, span: s, .. }) if s.start == tok.span.end
                    );
                    if touches_slash {
                        if let Some(res) = p.try_parse_implicit_data_file() {
                            res
                        } else {
                            p.parse_call(false)
                        }
                    } else {
                        p.parse_expr()
                    }
                }
                TokKind::QuestionDot => p.parse_expr(),

                // `/bin/ls` or `~/bin/tool` (or implicit structured data file `/path/to/data.json`)
                TokKind::Slash | TokKind::Tilde => {
                    if let Some(res) = p.try_parse_implicit_data_file() {
                        res
                    } else {
                        p.parse_call(false)
                    }
                }

                // Bare word (`nothing` standalone, implicit structured file `Cargo.lock` / `Cargo.toml.package`,
                // or command call)
                TokKind::Ident(s) => {
                    if s.as_ref() == "nothing" && p.next_is_expr_continuation_or_end() {
                        p.parse_expr()
                    } else if let Some(res) = p.try_parse_implicit_data_file() {
                        res
                    } else {
                        p.parse_call(false)
                    }
                }

                TokKind::Kw(
                    Keyword::Let | Keyword::Mut | Keyword::Def | Keyword::Alias | Keyword::Else
                    | Keyword::For | Keyword::In | Keyword::While
                    | Keyword::Loop | Keyword::Break | Keyword::Continue
                    | Keyword::Return | Keyword::Catch | Keyword::And
                    | Keyword::Or | Keyword::Xor | Keyword::NotIn
                    | Keyword::StartsWith | Keyword::EndsWith | Keyword::Mod
                    | Keyword::Rust,
                ) | TokKind::DotDotDot | TokKind::PlusPlusEq | TokKind::PlusPlus
                | TokKind::PlusEq | TokKind::MinusEq | TokKind::StarEq
                | TokKind::SlashEq | TokKind::StarStar | TokKind::SlashSlash
                | TokKind::EqEq | TokKind::BangEq | TokKind::LtEq
                | TokKind::GtEq | TokKind::EqTilde | TokKind::BangTilde
                | TokKind::FatArrow | TokKind::Pipe | TokKind::Semi
                | TokKind::Newline | TokKind::Comma | TokKind::Colon
                | TokKind::Question | TokKind::Eq | TokKind::Plus
                | TokKind::Star | TokKind::Lt | TokKind::Gt | TokKind::RParen
                | TokKind::RBracket | TokKind::RBrace | TokKind::At
                | TokKind::Bang | TokKind::Other(_) | TokKind::Eof => Err(p.err(tok.span, "unexpected token at start of expression")),
            }
        })
    }

    fn next_is_expr_continuation_or_end(&self) -> bool {
        matches!(
            self.peek_at(1).map(|t| &t.kind),
            None | Some(
                TokKind::Newline
                    | TokKind::Semi
                    | TokKind::Pipe
                    | TokKind::RParen
                    | TokKind::RBracket
                    | TokKind::RBrace
                    | TokKind::Comma
                    | TokKind::EqEq
                    | TokKind::BangEq
                    | TokKind::Lt
                    | TokKind::LtEq
                    | TokKind::Gt
                    | TokKind::GtEq
                    | TokKind::Kw(
                        Keyword::And | Keyword::Or | Keyword::Xor | Keyword::In | Keyword::NotIn
                    )
            )
        )
    }

    /// Parse a command call (`cmd arg1 --flag=val ...`) with special Nushell ergonomics for `where`.
    fn parse_call(&mut self, forced_external: bool) -> Result<Expr<'a>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let start = self.cur_span();
        if forced_external {
            self.pos += 1; // consume `^`
        }

        let (head, head_span) = self.parse_bare_word_token("expected command name")?;

        // Special Nushell `where` ergonomics:
        // If head == "where" (not forced_external) and the first arg is NOT a closure `{|...| ...}`,
        // parse the rest of the pipeline stage as a single predicate expression where bare
        // identifiers become `ExprKind::BarePath`.
        if !forced_external
            && head.as_ref() == "where"
            && !self.is_stage_end()
            && !self.is_closure_start()
        {
            let mut args = Scoped::new(Vec::new(), alloc);
            let pred = self.with_flags(
                ParseFlags {
                    bare_path_mode: true,
                    stop_at_lbrace: self.flags.stop_at_lbrace,
                    stop_at_comma: self.flags.stop_at_comma,
                    list_bare_words: false,
                    in_list: false,
                },
                |p| p.parse_expr(),
            )?;
            let span = start.merge(pred.span);
            args.inner_mut().push(CallArg::Positional(pred));
            return Ok(Expr {
                kind: ExprKind::Call(CallExpr { head, head_span, forced_external, args }),
                span,
            });
        }

        // Special `map` ergonomics: `map $"(.name)@(.version)"` or `map . * 2` or `map { .name }`
        // wraps an inline expression (or 0-param `{ ... }` block) into a 0-param closure where
        // `.` and bare fields resolve to each row/item!
        if !forced_external
            && head.as_ref() == "map"
            && !self.is_stage_end()
            && !self.is_closure_start()
        {
            let body_expr = if matches!(self.peek(), Some(Token { kind: TokKind::LBrace, .. })) {
                let open = self.bump()?.span;
                let mut body = self.with_flags(ParseFlags::DEFAULT, |p| p.parse_block(true))?;
                let close = self.expect_rbrace()?;
                let cspan = open.merge(close);
                body.span = cspan;
                Expr {
                    kind: ExprKind::Closure {
                        params: Scoped::new(Vec::new(), alloc),
                        body: Rc::new_in(body, alloc),
                    },
                    span: cspan,
                }
            } else {
                let expr = self.with_flags(
                    ParseFlags {
                        bare_path_mode: true,
                        stop_at_lbrace: self.flags.stop_at_lbrace,
                        stop_at_comma: self.flags.stop_at_comma,
                        list_bare_words: false,
                        in_list: false,
                    },
                    |p| p.parse_expr(),
                )?;
                let espan = expr.span;
                let mut stmts = Scoped::new(Vec::new(), alloc);
                stmts.inner_mut().push(Stmt::Expr(expr));
                Expr {
                    kind: ExprKind::Closure {
                        params: Scoped::new(Vec::new(), alloc),
                        body: Rc::new_in(Block { stmts, span: espan }, alloc),
                    },
                    span: espan,
                }
            };
            let span = start.merge(body_expr.span);
            let mut args = Scoped::new(Vec::new(), alloc);
            args.inner_mut().push(CallArg::Positional(body_expr));
            return Ok(Expr {
                kind: ExprKind::Call(CallExpr { head, head_span, forced_external, args }),
                span,
            });
        }

        let mut args = Scoped::new(Vec::new(), alloc);
        let mut end = head_span;
        let accepts_zero_param_block = !forced_external
            && matches!(head.as_ref(), "each" | "filter" | "any" | "all" | "sort-by");

        while !self.is_stage_end() {
            if args.as_slice().len() >= MAX_CALL_ARGS {
                return Err(self.err_budget(self.cur_span(), "command argument limit exceeded"));
            }
            let arg_span = self.cur_span();
            // Each supported compound word (a path, --flag=value, etc.) is
            // consumed by one parse_call_arg. Never silently turn a touching
            // suffix such as the --flag in 'path'--flag into another argument.
            if arg_span.start == end.end {
                return Err(self.err(
                    arg_span,
                    "separate arguments with whitespace or quote the whole argument",
                ));
            }
            let mut arg = self.nested(arg_span, |p| p.parse_call_arg())?;
            if accepts_zero_param_block {
                if let CallArg::Positional(Expr { kind: ExprKind::Block(body), span: bspan }) = arg {
                    arg = CallArg::Positional(Expr {
                        kind: ExprKind::Closure {
                            params: Scoped::new(Vec::new(), alloc),
                            body: Rc::new_in(body, alloc),
                        },
                        span: bspan,
                    });
                }
            }
            end = call_arg_span(&arg);
            args.inner_mut().push(arg);
        }

        Ok(Expr {
            kind: ExprKind::Call(CallExpr { head, head_span, forced_external, args }),
            span: start.merge(end),
        })
    }

    fn is_stage_end(&self) -> bool {
        matches!(
            self.peek().map(|t| &t.kind),
            None | Some(
                TokKind::Pipe
                    | TokKind::Semi
                    | TokKind::Newline
                    | TokKind::RParen
                    | TokKind::RBracket
                    | TokKind::RBrace
            )
        ) || (self.flags.stop_at_lbrace
            && matches!(self.peek(), Some(Token { kind: TokKind::LBrace, .. })))
            || (self.flags.stop_at_comma
                && matches!(self.peek(), Some(Token { kind: TokKind::Comma, .. })))
    }

    /// True if the upcoming tokens start a closure `{|...| ...}`.
    fn is_closure_start(&self) -> bool {
        if !matches!(self.peek(), Some(Token { kind: TokKind::LBrace, .. })) {
            return false;
        }
        let mut idx = 1;
        while matches!(self.peek_at(idx), Some(Token { kind: TokKind::Newline, .. })) {
            idx += 1;
        }
        matches!(self.peek_at(idx), Some(Token { kind: TokKind::Pipe, .. }))
    }

    fn parse_call_arg(&mut self) -> Result<CallArg<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let Some(tok) = self.peek() else {
            return Err(self.err(self.cur_span(), "expected command argument"));
        };

        // Flags (`--long`, `--long=val`, `-r`, `-la`, `-f=val`) vs negative numbers (`-5`, `-3.14`)
        if matches!(tok.kind, TokKind::Minus) {
            let m1 = tok.span;

            // `--...`
            if let Some(m2) = self.peek_at(1).filter(|t| {
                matches!(t.kind, TokKind::Minus) && t.span.start == m1.end
            }) {
                let m2_end = m2.span.end;
                // `--flag` if touching an ident/keyword word
                if let Some((name, name_span)) = self.peek_at(2)
                    .filter(|t| t.span.start == m2_end)
                    .and_then(|t| self.token_word_arc(t).map(|name| (name, t.span)))
                {
                    self.pos += 3; // `-`, `-`, name
                    let (value, end) = self.parse_optional_flag_eq_value(name_span)?;
                    return Ok(CallArg::Flag {
                        name,
                        short: false,
                        value,
                        span: m1.merge(end),
                    });
                }
                // Standalone `--` separator
                self.pos += 2;
                let span = Span::new(m1.start, m2_end);
                return Ok(CallArg::Positional(Expr {
                    kind: ExprKind::String(Rc::from_str_in("--", alloc)),
                    span,
                }));
            }

            // `-5`, `-3.14`, `-10kb`, `-5sec`: negative numeric literal (not a flag!)
            if self.peek_at(1).is_some_and(|t| {
                t.span.start == m1.end && matches!(
                    t.kind,
                    TokKind::Int(_) | TokKind::Float(_) | TokKind::Size(_) | TokKind::Duration(_)
                )
            }) {
                self.pos += 1; // consume `-`
                let neg_expr = self.parse_negated_literal(m1)?;
                return Ok(CallArg::Positional(neg_expr));
            }

            // `-r`, `-la`, `-f=val`: short flag
            if let Some((name, name_span)) = self.peek_at(1)
                .filter(|t| t.span.start == m1.end)
                .and_then(|t| self.token_word_arc(t).map(|name| (name, t.span)))
            {
                self.pos += 2; // `-`, name
                let (value, end) = self.parse_optional_flag_eq_value(name_span)?;
                return Ok(CallArg::Flag {
                    name,
                    short: true,
                    value,
                    span: m1.merge(end),
                });
            }

            // Standalone `-` (e.g. `cd -`, `cat -`)
            self.pos += 1;
            return Ok(CallArg::Positional(Expr {
                kind: ExprKind::String(Rc::from_str_in("-", alloc)),
                span: m1,
            }));
        }

        let expr = self.parse_arg_expr()?;
        Ok(CallArg::Positional(expr))
    }

    fn parse_optional_flag_eq_value(
        &mut self,
        name_span: Span,
    ) -> Result<(Option<Expr<'a>>, Span), ShellError<'a>> using alloc: Alloc<'a> {
        if matches!(self.peek(), Some(Token { kind: TokKind::Eq, span: eq_span, .. }) if eq_span.start == name_span.end)
        {
            let eq_end = self.bump()?.span.end;
            if !matches!(self.peek(), Some(t) if t.span.start == eq_end) {
                return Err(self.err(
                    Span::new(name_span.start, eq_end),
                    "expected value immediately after `=` in flag",
                ));
            }
            let val = self.parse_arg_expr()?;
            let end = val.span;
            Ok((Some(val), end))
        } else {
            Ok((None, name_span))
        }
    }

    fn parse_negated_literal(&mut self, minus_span: Span) -> Result<Expr<'a>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let Some(tok) = self.peek() else {
            return Err(self.err(minus_span, "expected numeric literal after `-`"));
        };
        self.pos += 1;
        let span = minus_span.merge(tok.span);
        match tok.kind {
            TokKind::Int(n) => {
                let neg = n.checked_neg().ok_or_else(|| {
                    ShellError::new(ErrorKind::Overflow, span, "integer negation overflow", alloc)
                })?;
                Ok(Expr { kind: ExprKind::Int(neg), span })
            }
            TokKind::Float(f) => Ok(Expr { kind: ExprKind::Float(-f), span }),
            TokKind::Size(n) => {
                let neg = n.checked_neg().ok_or_else(|| {
                    ShellError::new(ErrorKind::Overflow, span, "size negation overflow", alloc)
                })?;
                Ok(Expr { kind: ExprKind::Size(neg), span })
            }
            TokKind::Duration(n) => {
                let neg = n.checked_neg().ok_or_else(|| {
                    ShellError::new(
                        ErrorKind::Overflow,
                        span,
                        "duration negation overflow",
                        alloc,
                    )
                })?;
                Ok(Expr { kind: ExprKind::Duration(neg), span })
            }
            TokKind::Kw(_) | TokKind::Ident(_) | TokKind::Var(_) | TokKind::Dollar
            | TokKind::Str(_) | TokKind::Interp(_) | TokKind::RustCell(_)
            | TokKind::DotDotDot | TokKind::DotDotLt | TokKind::DotDot
            | TokKind::PlusPlusEq | TokKind::PlusPlus | TokKind::PlusEq
            | TokKind::MinusEq | TokKind::StarEq | TokKind::SlashEq
            | TokKind::StarStar | TokKind::SlashSlash | TokKind::EqEq
            | TokKind::BangEq | TokKind::LtEq | TokKind::GtEq | TokKind::EqTilde
            | TokKind::BangTilde | TokKind::FatArrow | TokKind::QuestionDot
            | TokKind::Pipe | TokKind::Semi | TokKind::Newline | TokKind::Comma
            | TokKind::Colon | TokKind::Dot | TokKind::Question | TokKind::Eq
            | TokKind::Plus | TokKind::Minus | TokKind::Star | TokKind::Slash
            | TokKind::Lt | TokKind::Gt | TokKind::LParen | TokKind::RParen
            | TokKind::LBracket | TokKind::RBracket | TokKind::LBrace
            | TokKind::RBrace | TokKind::Caret | TokKind::Tilde | TokKind::At
            | TokKind::Bang | TokKind::Other(_) | TokKind::Eof => Err(self.err(span, "expected numeric literal after `-`")),
        }
    }

    /// Parse a single positional command argument or `--flag=<value>` expression.
    fn parse_arg_expr(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let Some(tok) = self.peek() else {
            return Err(self.err(self.cur_span(), "expected argument"));
        };

        match &tok.kind {
            // Parenthesized expression `(1 + 2)` or `(ls | length)` with optional postfix path
            TokKind::LParen => {
                let primary = self.parse_paren_expr()?;
                self.parse_postfix(primary)
            }
            // List / Table `[...]`
            TokKind::LBracket => {
                let primary = self.parse_bracket_expr()?;
                self.parse_postfix(primary)
            }
            // Closure `{|x| ...}`, Record `{a: 1}`, or Block `{ ... }`
            TokKind::LBrace => {
                let primary = self.parse_brace_expr()?;
                self.parse_postfix(primary)
            }
            // Quoted strings `"..."`, `$"..."`, `'...'`, `r#'...'#`
            TokKind::Str(_) | TokKind::Interp(_) => {
                let primary = self.parse_string_token()?;
                self.parse_postfix(primary)
            }
            // Variables `$x`, `$x.a.0?.b` and bare `$.a.b`
            TokKind::Var(_) | TokKind::Dollar => {
                let primary = self.parse_primary()?;
                self.parse_postfix(primary)
            }
            // Negative numeric literal (can appear after `--flag=-5`)
            TokKind::Minus
                if matches!(
                    self.peek_at(1),
                    Some(Token {
                        kind: TokKind::Int(_) | TokKind::Float(_) | TokKind::Size(_) | TokKind::Duration(_),
                        span: s,
                        ..
                    }) if s.start == tok.span.end
                ) =>
            {
                let m = self.bump()?.span;
                self.parse_negated_literal(m)
            }
            // Numeric literals: watch out for ranges `1..10` and path/IP glues `127.0.0.1` / `2026-11-24`
            TokKind::Int(_) | TokKind::Float(_) | TokKind::Size(_) | TokKind::Duration(_) => {
                let tok_end = tok.span.end;
                if let Some(next) = self.peek_at(1).filter(|t| t.span.start == tok_end) {
                    if matches!(next.kind, TokKind::DotDot | TokKind::DotDotLt) {
                        return self.parse_range();
                    }
                    if is_bare_word_glue_token(&next.kind) {
                        let (word, span) = self.parse_bare_word_token("expected argument")?;
                        return Ok(Expr { kind: ExprKind::String(word), span });
                    }
                }
                self.parse_primary()
            }
            // Prefix ranges `..10`, `..<10` vs bare path `..` / `../foo`
            TokKind::DotDot | TokKind::DotDotLt => {
                let tok_end = tok.span.end;
                let touches_slash = matches!(
                    self.peek_at(1),
                    Some(Token { kind: TokKind::Slash, span: s, .. }) if s.start == tok_end
                );
                let touches_num_or_var = matches!(
                    self.peek_at(1),
                    Some(Token {
                        kind: TokKind::Int(_) | TokKind::Var(_) | TokKind::LParen | TokKind::Minus,
                        span: s,
                        ..
                    }) if s.start == tok_end
                );
                if touches_num_or_var && !touches_slash {
                    self.parse_range()
                } else {
                    let (word, span) = self.parse_bare_word_token("expected argument")?;
                    Ok(Expr { kind: ExprKind::String(word), span })
                }
            }
            // `true`, `false`, `null`, `nothing` ONLY when standalone (not glued like `true.txt`)
            TokKind::Kw(Keyword::True | Keyword::False | Keyword::Null) => {
                let tok_end = tok.span.end;
                if self
                    .peek_at(1)
                    .is_some_and(|n| n.span.start == tok_end && is_bare_word_glue_token(&n.kind))
                {
                    let (word, span) = self.parse_bare_word_token("expected argument")?;
                    Ok(Expr { kind: ExprKind::String(word), span })
                } else {
                    self.parse_primary()
                }
            }
            TokKind::Ident(s) if s.as_ref() == "nothing" => {
                let tok_end = tok.span.end;
                if self
                    .peek_at(1)
                    .is_some_and(|n| n.span.start == tok_end && is_bare_word_glue_token(&n.kind))
                {
                    let (word, span) = self.parse_bare_word_token("expected argument")?;
                    Ok(Expr { kind: ExprKind::String(word), span })
                } else {
                    let span = self.bump()?.span;
                    Ok(Expr { kind: ExprKind::Nothing, span })
                }
            }
            // Bare words, paths, globs, URLs (`Cargo.toml`, `./src/main.rs`, `*.rs`, `/tmp/foo`)
            TokKind::Kw(
                Keyword::Let | Keyword::Mut | Keyword::Def | Keyword::Alias | Keyword::If
                | Keyword::Else | Keyword::Match | Keyword::For | Keyword::In
                | Keyword::While | Keyword::Loop | Keyword::Break
                | Keyword::Continue | Keyword::Return | Keyword::Try
                | Keyword::Catch | Keyword::And | Keyword::Or | Keyword::Xor
                | Keyword::Not | Keyword::NotIn | Keyword::StartsWith
                | Keyword::EndsWith | Keyword::Mod | Keyword::Rust,
            ) | TokKind::Ident(_) | TokKind::RustCell(_) | TokKind::DotDotDot
            | TokKind::PlusPlusEq | TokKind::PlusPlus | TokKind::PlusEq
            | TokKind::MinusEq | TokKind::StarEq | TokKind::SlashEq
            | TokKind::StarStar | TokKind::SlashSlash | TokKind::EqEq
            | TokKind::BangEq | TokKind::LtEq | TokKind::GtEq | TokKind::EqTilde
            | TokKind::BangTilde | TokKind::FatArrow | TokKind::QuestionDot
            | TokKind::Pipe | TokKind::Semi | TokKind::Newline | TokKind::Comma
            | TokKind::Colon | TokKind::Dot | TokKind::Question | TokKind::Eq
            | TokKind::Plus | TokKind::Minus | TokKind::Star | TokKind::Slash
            | TokKind::Lt | TokKind::Gt | TokKind::RParen | TokKind::RBracket
            | TokKind::RBrace | TokKind::Caret | TokKind::Tilde | TokKind::At
            | TokKind::Bang | TokKind::Other(_) | TokKind::Eof => {
                let (word, span) = self.parse_bare_word_token("expected argument")?;
                Ok(Expr { kind: ExprKind::String(word), span })
            }
        }
    }

    /// Glue consecutive touching bare-word/path tokens (`Cargo.toml`, `./src/main.rs`, `*.rs`)
    /// into a single `ARc<str>` sliced directly from `self.src`.
    fn parse_bare_word_token(&mut self, msg: &str) -> Result<(ARc<'a, str>, Span), ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let Some(first) = self.peek() else {
            return Err(self.err(self.cur_span(), msg));
        };
        if !is_bare_word_token(&first.kind, self.flags.stop_at_comma) {
            return Err(self.err(first.span, msg));
        }
        let start = first.span.start;
        let mut end = first.span.end;
        self.pos += 1;

        while let Some(next) = self.peek() {
            if next.span.start != end {
                break;
            }
            if !is_bare_word_token(&next.kind, self.flags.stop_at_comma) {
                break;
            }
            end = next.span.end;
            self.pos += 1;
        }

        let span = Span::new(start, end);
        let text = Rc::from_str_in(span.slice(self.src), alloc);
        Ok((text, span))
    }

    // -------------------------------------------------------------------------
    // Expressions & Operator Precedence
    //
    // 1. or
    // 2. xor
    // 3. and
    // 4. == != < <= > >= =~ !~ in not-in starts-with ends-with
    // 5. ++
    // 6. .. ..<
    // 7. + -
    // 8. * / // mod
    // 9. ** (right-associative)
    // 10. unary -, not
    // 11. postfix .field, .0, ?.field, ?.0
    // -------------------------------------------------------------------------

    fn parse_expr(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let span = self.cur_span();
        let parent = self.depth;
        self.depth = parent.saturating_add(EXTRA_EXPR_DEPTH);
        let result = self.nested(span, |p| p.parse_or());
        self.depth = parent;
        result
    }

    fn parse_or(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let mut left = self.parse_xor()?;
        while self.eat_kw(Keyword::Or).is_some() {
            let right = self.parse_xor()?;
            let span = left.span.merge(right.span);
            self.charge_fold(span)?;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Or,
                    left: Scoped::new(Box::new(left), alloc),
                    right: Scoped::new(Box::new(right), alloc),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_xor(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let mut left = self.parse_and()?;
        while self.eat_kw(Keyword::Xor).is_some() {
            let right = self.parse_and()?;
            let span = left.span.merge(right.span);
            self.charge_fold(span)?;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Xor,
                    left: Scoped::new(Box::new(left), alloc),
                    right: Scoped::new(Box::new(right), alloc),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let mut left = self.parse_comparison()?;
        while self.eat_kw(Keyword::And).is_some() {
            let right = self.parse_comparison()?;
            let span = left.span.merge(right.span);
            self.charge_fold(span)?;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::And,
                    left: Scoped::new(Box::new(left), alloc),
                    right: Scoped::new(Box::new(right), alloc),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_comparison(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let mut left = self.parse_append()?;
        loop {
            let op = match self.peek().map(|t| &t.kind) {
                Some(TokKind::EqEq) => BinaryOp::Eq,
                Some(TokKind::BangEq) => BinaryOp::Ne,
                Some(TokKind::Lt) => BinaryOp::Lt,
                Some(TokKind::LtEq) => BinaryOp::Le,
                Some(TokKind::Gt) => BinaryOp::Gt,
                Some(TokKind::GtEq) => BinaryOp::Ge,
                Some(TokKind::EqTilde) => BinaryOp::RegexMatch,
                Some(TokKind::BangTilde) => BinaryOp::RegexNotMatch,
                Some(TokKind::Kw(Keyword::In)) => BinaryOp::In,
                Some(TokKind::Kw(Keyword::NotIn)) => BinaryOp::NotIn,
                Some(TokKind::Kw(Keyword::StartsWith)) => BinaryOp::StartsWith,
                Some(TokKind::Kw(Keyword::EndsWith)) => BinaryOp::EndsWith,
                Some(_) | None => break,
            };
            self.pos += 1;
            let right = self.parse_append()?;
            let span = left.span.merge(right.span);
            self.charge_fold(span)?;
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Scoped::new(Box::new(left), alloc),
                    right: Scoped::new(Box::new(right), alloc),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_append(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let mut left = self.parse_range()?;
        while matches!(self.peek(), Some(Token { kind: TokKind::PlusPlus, .. })) {
            self.pos += 1;
            let right = self.parse_range()?;
            let span = left.span.merge(right.span);
            self.charge_fold(span)?;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Append,
                    left: Scoped::new(Box::new(left), alloc),
                    right: Scoped::new(Box::new(right), alloc),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_range(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        // Prefix ranges: `..10`, `..<10`, `..`
        if matches!(self.peek(), Some(Token { kind: TokKind::DotDot | TokKind::DotDotLt, .. })) {
            let op_tok = self.bump()?;
            let inclusive = matches!(op_tok.kind, TokKind::DotDot);
            if self.can_start_additive() {
                let end_expr = self.parse_additive()?;
                let span = op_tok.span.merge(end_expr.span);
                return Ok(Expr {
                    kind: ExprKind::Range {
                        start: None,
                        step: None,
                        end: Some(Scoped::new(Box::new(end_expr), alloc)),
                        inclusive,
                    },
                    span,
                });
            }
            if !inclusive {
                return Err(self.err(self.cur_span(), "expected end expression after `..<`"));
            }
            return Ok(Expr {
                kind: ExprKind::Range {
                    start: None,
                    step: None,
                    end: None,
                    inclusive: true,
                },
                span: op_tok.span,
            });
        }

        let start_expr = self.parse_additive()?;

        // Infix / postfix ranges: `a..b`, `a..<b`, `a..step..b`, `a..step..<b`, `a..`
        if !matches!(self.peek(), Some(Token { kind: TokKind::DotDot | TokKind::DotDotLt, .. })) {
            return Ok(start_expr);
        }

        let op1 = self.bump()?;
        let op1_inclusive = matches!(op1.kind, TokKind::DotDot);

        if !op1_inclusive {
            let end_expr = self.parse_additive()?;
            let span = start_expr.span.merge(end_expr.span);
            return Ok(Expr {
                kind: ExprKind::Range {
                    start: Some(Scoped::new(Box::new(start_expr), alloc)),
                    step: None,
                    end: Some(Scoped::new(Box::new(end_expr), alloc)),
                    inclusive: false,
                },
                span,
            });
        }

        // `start..` with no end expression
        if !self.can_start_additive() {
            let span = start_expr.span.merge(op1.span);
            return Ok(Expr {
                kind: ExprKind::Range {
                    start: Some(Scoped::new(Box::new(start_expr), alloc)),
                    step: None,
                    end: None,
                    inclusive: true,
                },
                span,
            });
        }

        let mid_expr = self.parse_additive()?;

        // Stepped range: `start..step..end`, `start..step..<end`, `start..step..`
        if matches!(self.peek(), Some(Token { kind: TokKind::DotDot | TokKind::DotDotLt, .. })) {
            let op2 = self.bump()?;
            let inclusive = matches!(op2.kind, TokKind::DotDot);
            if inclusive && !self.can_start_additive() {
                let span = start_expr.span.merge(op2.span);
                return Ok(Expr {
                    kind: ExprKind::Range {
                        start: Some(Scoped::new(Box::new(start_expr), alloc)),
                        step: Some(Scoped::new(Box::new(mid_expr), alloc)),
                        end: None,
                        inclusive: true,
                    },
                    span,
                });
            }
            let end_expr = self.parse_additive()?;
            let span = start_expr.span.merge(end_expr.span);
            return Ok(Expr {
                kind: ExprKind::Range {
                    start: Some(Scoped::new(Box::new(start_expr), alloc)),
                    step: Some(Scoped::new(Box::new(mid_expr), alloc)),
                    end: Some(Scoped::new(Box::new(end_expr), alloc)),
                    inclusive,
                },
                span,
            });
        }

        let span = start_expr.span.merge(mid_expr.span);
        Ok(Expr {
            kind: ExprKind::Range {
                start: Some(Scoped::new(Box::new(start_expr), alloc)),
                step: None,
                end: Some(Scoped::new(Box::new(mid_expr), alloc)),
                inclusive: true,
            },
            span,
        })
    }

    fn can_start_additive(&self) -> bool {
        matches!(
            self.peek().map(|t| &t.kind),
            Some(
                TokKind::Int(_)
                    | TokKind::Float(_)
                    | TokKind::Size(_)
                    | TokKind::Duration(_)
                    | TokKind::Str(_)
                    | TokKind::Interp(_)
                    | TokKind::Var(_)
                    | TokKind::Dollar
                    | TokKind::LParen
                    | TokKind::LBracket
                    | TokKind::LBrace
                    | TokKind::Minus
                    | TokKind::RustCell(_)
                    | TokKind::Kw(
                        Keyword::True
                            | Keyword::False
                            | Keyword::Null
                            | Keyword::Not
                            | Keyword::If
                            | Keyword::Match
                            | Keyword::Try
                    )
            )
        ) || matches!(
            self.peek().map(|t| &t.kind),
            Some(TokKind::Ident(s))
                if self.flags.bare_path_mode
                    || self.flags.list_bare_words
                    || s.as_ref() == "nothing"
        )
    }

    fn parse_additive(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let mut left = self.parse_multiplicative()?;
        loop {
            let op = match self.peek() {
                Some(Token { kind: TokKind::Plus, .. }) => BinaryOp::Add,
                Some(Token { kind: TokKind::Minus, span: mspan, .. }) => {
                    // Inside a comma-less list `[1 -2 3]`, whitespace before `-` followed
                    // immediately (no space) by a numeric literal starts the next list element.
                    if self.flags.in_list
                        && mspan.start > left.span.end
                        && self.peek_at(1).is_some_and(|next| {
                            next.span.start == mspan.end && matches!(
                                next.kind,
                                TokKind::Int(_) | TokKind::Float(_) | TokKind::Size(_) | TokKind::Duration(_)
                            )
                        })
                    {
                        break;
                    }
                    BinaryOp::Sub
                }
                Some(_) | None => break,
            };
            self.pos += 1;
            let right = self.parse_multiplicative()?;
            let span = left.span.merge(right.span);
            self.charge_fold(span)?;
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Scoped::new(Box::new(left), alloc),
                    right: Scoped::new(Box::new(right), alloc),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_multiplicative(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let mut left = self.parse_pow()?;
        loop {
            let op = match self.peek().map(|t| &t.kind) {
                Some(TokKind::Star) => BinaryOp::Mul,
                Some(TokKind::Slash) => BinaryOp::Div,
                Some(TokKind::SlashSlash) => BinaryOp::FloorDiv,
                Some(TokKind::Kw(Keyword::Mod)) => BinaryOp::Mod,
                Some(_) | None => break,
            };
            self.pos += 1;
            let right = self.parse_pow()?;
            let span = left.span.merge(right.span);
            self.charge_fold(span)?;
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Scoped::new(Box::new(left), alloc),
                    right: Scoped::new(Box::new(right), alloc),
                },
                span,
            };
        }
        Ok(left)
    }

    /// Right-associative exponentiation (`2 ** 3 ** 2` == `2 ** (3 ** 2)`).
    fn parse_pow(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let left = self.parse_unary()?;
        if matches!(self.peek(), Some(Token { kind: TokKind::StarStar, .. })) {
            let op_span = self.bump()?.span;
            let right = self.nested(op_span, |p| p.parse_pow())?;
            let span = left.span.merge(right.span);
            return Ok(Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Pow,
                    left: Scoped::new(Box::new(left), alloc),
                    right: Scoped::new(Box::new(right), alloc),
                },
                span,
            });
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        if matches!(self.peek(), Some(Token { kind: TokKind::Minus, .. })) {
            let start = self.bump()?.span;
            let inner = self.nested(start, |p| p.parse_unary())?;
            let span = start.merge(inner.span);
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Neg,
                    expr: Scoped::new(Box::new(inner), alloc),
                },
                span,
            });
        }
        if let Some(start) = self.eat_kw(Keyword::Not) {
            let inner = self.nested(start, |p| p.parse_unary())?;
            let span = start.merge(inner.span);
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Not,
                    expr: Scoped::new(Box::new(inner), alloc),
                },
                span,
            });
        }
        let primary = self.parse_primary()?;
        self.parse_postfix(primary)
    }

    /// Postfix cell-path, projection, flatten, slice, and inline filter:
    /// - `.field`, `.0`, `?.field`, `?.0`, trailing `?`
    /// - `.{name, ver: .version}` (inline column/field pick & reshape)
    /// - `[]` (flatten one level and skip nulls)
    /// - `[0]`, `[-1]`, `[0..10]`, `["key"]` (index / negative index / range slice)
    /// - `[source == null]` (inline row/item filter predicate)
    fn parse_postfix(&mut self, mut base: Expr<'a>) -> Result<Expr<'a>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let mut total_ops = 0usize;

        while let Some(tok) = self.peek() {
            // A separated `.` or `./path` starts a new command argument.
            if tok.span.start != base.span.end
                || !matches!(tok.kind, TokKind::Dot | TokKind::QuestionDot | TokKind::LBracket)
            {
                break;
            }
            if total_ops >= MAX_PATH_STEPS {
                return Err(self.err_budget(tok.span, "postfix chain exceeds maximum step count"));
            }

            // 1. `.{ name, ver: .version }` inline projection
            if matches!(tok.kind, TokKind::Dot)
                && matches!(
                    self.peek_at(1),
                    Some(Token { kind: TokKind::LBrace, span: bspan, .. }) if bspan.start == tok.span.end
                )
            {
                let _dot_span = tok.span;
                self.pos += 2; // consume `.` and `{`
                let fields_res = self.parse_project_fields();
                let (fields, close_span) = fields_res?;
                let span = base.span.merge(close_span);
                self.charge_fold(span)?;
                base = Expr {
                    kind: ExprKind::Project {
                        base: Scoped::new(Box::new(base), alloc),
                        fields,
                    },
                    span,
                };
                total_ops += 1;
                continue;
            }

            // 2. `.field`, `.0`, `?.field`, `?.0`
            if matches!(tok.kind, TokKind::Dot | TokKind::QuestionDot) {
                let optional = matches!(tok.kind, TokKind::QuestionDot);
                let dot_span = tok.span;
                self.pos += 1;
                let Some(step) = self.try_parse_path_step(dot_span, optional) else {
                    return Err(self.err(
                        self.cur_span(),
                        "expected field name or integer index in cell path",
                    ));
                };
                let span = base.span.merge(step.span);
                match &mut base.kind {
                    ExprKind::BarePath(existing) | ExprKind::CellPath { steps: existing, .. } => {
                        if existing.as_slice().len() >= MAX_PATH_STEPS {
                            return Err(self.err_budget(dot_span, "cell path exceeds maximum step count"));
                        }
                        existing.inner_mut().push(step);
                        base.span = span;
                    }
                    ExprKind::Nothing | ExprKind::Bool(_) | ExprKind::Int(_)
                    | ExprKind::Float(_) | ExprKind::String(_)
                    | ExprKind::Size(_) | ExprKind::Duration(_)
                    | ExprKind::Interpolated(_) | ExprKind::List(_)
                    | ExprKind::Record(_) | ExprKind::Table { .. }
                    | ExprKind::Closure { .. } | ExprKind::Var(_)
                    | ExprKind::DotSubject | ExprKind::Flatten { .. }
                    | ExprKind::IndexSlice { .. } | ExprKind::Filter { .. }
                    | ExprKind::Project { .. } | ExprKind::Unary { .. }
                    | ExprKind::Binary { .. } | ExprKind::Range { .. }
                    | ExprKind::Pipeline(_) | ExprKind::Call(_)
                    | ExprKind::If { .. } | ExprKind::Match { .. }
                    | ExprKind::Try { .. } | ExprKind::Block(_)
                    | ExprKind::RustCell { .. } => {
                        let mut steps = Scoped::new(Vec::new(), alloc);
                        steps.inner_mut().push(step);
                        self.charge_fold(span)?;
                        base = Expr {
                            kind: ExprKind::CellPath {
                                base: Scoped::new(Box::new(base), alloc),
                                steps,
                            },
                            span,
                        };
                    }
                }
                total_ops += 1;
                continue;
            }

            // 3. Touching `[...]`: `[]` flatten+skip-nulls, `[idx]`/`[a..b]` slice, or `[pred]` filter
            if matches!(tok.kind, TokKind::LBracket) && tok.span.start == base.span.end {
                let open = tok.span;
                self.pos += 1; // consume `[`
                self.skip_newlines();
                if matches!(self.peek(), Some(Token { kind: TokKind::RBracket, .. })) {
                    let close = self.bump()?.span;
                    let span = base.span.merge(close);
                    self.charge_fold(span)?;
                    base = Expr {
                        kind: ExprKind::Flatten {
                            base: Scoped::new(Box::new(base), alloc),
                        },
                        span,
                    };
                    total_ops += 1;
                    continue;
                }
                let inner = self.nested(open, |p| {
                    p.with_flags(
                        ParseFlags {
                            bare_path_mode: true,
                            stop_at_lbrace: false,
                            stop_at_comma: false,
                            list_bare_words: false,
                            in_list: false,
                        },
                        |p| p.parse_expr(),
                    )
                })?;
                self.skip_newlines();
                let Some(close) = self.peek().and_then(|t| matches!(t.kind, TokKind::RBracket).then_some(t.span)) else {
                    return Err(self.err(self.cur_span(), "expected `]` to close postfix `[...]`"));
                };
                self.pos += 1;
                let span = base.span.merge(close);
                if is_filter_expr(&inner, MAX_PARSE_DEPTH)? {
                    self.charge_fold(span)?;
                    base = Expr {
                        kind: ExprKind::Filter {
                            base: Scoped::new(Box::new(base), alloc),
                            pred: Scoped::new(Box::new(inner), alloc),
                        },
                        span,
                    };
                } else {
                    self.charge_fold(span)?;
                    base = Expr {
                        kind: ExprKind::IndexSlice {
                            base: Scoped::new(Box::new(base), alloc),
                            index: Scoped::new(Box::new(inner), alloc),
                        },
                        span,
                    };
                }
                total_ops += 1;
                continue;
            }

            break;
        }

        Ok(base)
    }

    /// Parse `.{ name, ver: .version }` projection field list up to closing `}`.
    fn parse_project_fields(
        &mut self,
    ) -> Result<(Scoped<'a, Vec<(ARc<'a, str>, Option<Expr<'a>>)>>, Span), ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let mut fields = Scoped::new(Vec::new(), alloc);
        loop {
            self.skip_newlines();
            if matches!(self.peek(), Some(Token { kind: TokKind::RBrace, .. })) {
                let close = self.bump()?.span;
                return Ok((fields, close));
            }
            if self.is_eof() {
                return Err(self.err(self.cur_span(), "unterminated `.{...}` projection"));
            }
            if fields.as_slice().len() >= MAX_CONTAINER_ITEMS {
                return Err(self.err_budget(self.cur_span(), "projection field limit exceeded"));
            }
            let Some(ktok) = self.peek() else {
                return Err(self.err(self.cur_span(), "expected field name in `.{...}`"));
            };
            let Some(key) = self.token_key(ktok) else {
                return Err(self.err(ktok.span, "expected field name in `.{...}`"));
            };
            self.pos += 1;
            let expr = if matches!(self.peek(), Some(Token { kind: TokKind::Colon, .. })) {
                self.pos += 1;
                self.skip_newlines();
                let val = self.with_flags(
                    ParseFlags {
                        bare_path_mode: true,
                        stop_at_lbrace: false,
                        stop_at_comma: true,
                        list_bare_words: false,
                        in_list: false,
                    },
                    |p| p.parse_expr(),
                )?;
                Some(val)
            } else {
                None
            };
            fields.inner_mut().push((key, expr));
            self.skip_newlines();
            if matches!(self.peek(), Some(Token { kind: TokKind::Comma, .. })) {
                self.pos += 1;
            }
        }
    }

    /// Detect a bare structured data file at stage start (`Cargo.lock`, `Cargo.toml.package.version`,
    /// `data.json[n > 10]`, `./items.csv | schema`) and desugar it into an implicit `open "<path>"`
    /// expression with full postfix & binary-expression support!
    fn try_parse_implicit_data_file(&mut self) -> Option<Result<Expr<'a>, ShellError<'a>>>
    using alloc: Alloc<'a>
    {
        let start_pos = self.pos;
        let first_span = self.peek()?.span;
        let mut idx = start_pos;
        let mut last_end = first_span.start;
        let mut after_dot = false;
        let mut data_ext_end = None;

        while let Some(tok) = self.tokens.get(idx) {
            if idx > start_pos && tok.span.start != last_end {
                break;
            }
            let piece_end = tok.span.end;
            match &tok.kind {
                TokKind::Ident(s) => {
                    if after_dot && is_structured_data_ext(s.as_ref()) {
                        data_ext_end = Some((idx + 1, first_span.merge(tok.span)));
                        // Stop at the FIRST structured extension so `Cargo.toml.package.version`
                        // splits cleanly into file `"Cargo.toml"` + postfix `.package.version`!
                        break;
                    }
                }
                TokKind::Kw(_) | TokKind::Int(_) | TokKind::Slash | TokKind::Dot
                | TokKind::DotDot | TokKind::Tilde | TokKind::Minus => {}
                TokKind::Var(_) | TokKind::Dollar | TokKind::Float(_) | TokKind::Size(_)
                | TokKind::Duration(_) | TokKind::Str(_) | TokKind::Interp(_)
                | TokKind::RustCell(_) | TokKind::DotDotDot | TokKind::DotDotLt
                | TokKind::PlusPlusEq | TokKind::PlusPlus | TokKind::PlusEq
                | TokKind::MinusEq | TokKind::StarEq | TokKind::SlashEq
                | TokKind::StarStar | TokKind::SlashSlash | TokKind::EqEq
                | TokKind::BangEq | TokKind::LtEq | TokKind::GtEq
                | TokKind::EqTilde | TokKind::BangTilde | TokKind::FatArrow
                | TokKind::QuestionDot | TokKind::Pipe | TokKind::Semi
                | TokKind::Newline | TokKind::Comma | TokKind::Colon
                | TokKind::Question | TokKind::Eq | TokKind::Plus
                | TokKind::Star | TokKind::Lt | TokKind::Gt | TokKind::LParen
                | TokKind::RParen | TokKind::LBracket | TokKind::RBracket
                | TokKind::LBrace | TokKind::RBrace | TokKind::Caret
                | TokKind::At | TokKind::Bang | TokKind::Other(_) | TokKind::Eof => break,
            }
            after_dot = matches!(tok.kind, TokKind::Dot | TokKind::DotDot);
            last_end = piece_end;
            idx += 1;
        }

        let (end_idx, file_span) = data_ext_end?;
        // Ensure what follows is NOT a whitespace-separated command argument (only postfix `.`/`[`
        // touching the filename, or EOF / delimiters / stage or binary-expression continuations).
        let after = self.tokens.get(end_idx);
        let valid_after = match after {
            None | Some(Token { kind: TokKind::Eof, .. }) => true,
            Some(t)
                if matches!(
                    t.kind,
                    TokKind::Pipe
                        | TokKind::Semi
                        | TokKind::Newline
                        | TokKind::RParen
                        | TokKind::RBracket
                        | TokKind::RBrace
                        | TokKind::Comma
                        | TokKind::EqEq
                        | TokKind::BangEq
                        | TokKind::Lt
                        | TokKind::LtEq
                        | TokKind::Gt
                        | TokKind::GtEq
                        | TokKind::Plus
                        | TokKind::PlusPlus
                        | TokKind::Kw(Keyword::And | Keyword::Or | Keyword::In | Keyword::NotIn)
                ) =>
            {
                true
            }
            Some(t) if t.span.start == file_span.end => {
                matches!(t.kind, TokKind::Dot | TokKind::QuestionDot | TokKind::LBracket)
            }
            Some(_) => false,
        };
        if !valid_after {
            return None;
        }

        self.pos = end_idx;
        // Preserve the source spelling of numeric components, e.g. `./001/data.json`.
        let path_str = Rc::from_str_in(file_span.slice(self.src), alloc);
        let mut args = Scoped::new(Vec::new(), alloc);
        args.inner_mut().push(CallArg::Positional(Expr {
            kind: ExprKind::String(path_str),
            span: file_span,
        }));
        let open_call = Expr {
            kind: ExprKind::Call(CallExpr {
                head: Rc::from_str_in("open", alloc),
                head_span: file_span,
                forced_external: false,
                args,
            }),
            span: file_span,
        };
        Some(self.parse_postfix(open_call))
    }

    fn try_parse_path_step(&mut self, dot_span: Span, mut optional: bool) -> Option<PathStep<'a>>
    using alloc: Alloc<'a>
    {
        let tok = self.peek()?;
        if tok.span.start != dot_span.end {
            return None;
        }
        let mut step_end = tok.span;
        let key = if let TokKind::Int(n) = tok.kind {
            let Ok(idx) = usize::try_from(n) else { return None };
            PathKey::Index(idx)
        } else {
            PathKey::Field(self.token_key(tok)?)
        };
        self.pos += 1;

        // Also accept trailing `?` on a step (e.g. `$x.a.0?`).
        if matches!(self.peek(), Some(Token { kind: TokKind::Question, span: qspan, .. }) if qspan.start == step_end.end)
        {
            optional = true;
            step_end = self.cur_span();
            self.pos += 1;
        }

        Some(PathStep {
            key,
            optional,
            span: dot_span.merge(step_end),
        })
    }

    fn parse_primary(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let Some(tok) = self.peek() else {
            return Err(self.err(self.cur_span(), "expected expression"));
        };
        let span = tok.span;

        match &tok.kind {
            TokKind::Kw(Keyword::Null) => {
                self.pos += 1;
                Ok(Expr { kind: ExprKind::Nothing, span })
            }
            TokKind::Kw(Keyword::True) => {
                self.pos += 1;
                Ok(Expr { kind: ExprKind::Bool(true), span })
            }
            TokKind::Kw(Keyword::False) => {
                self.pos += 1;
                Ok(Expr { kind: ExprKind::Bool(false), span })
            }
            TokKind::Int(n) => {
                let n = *n;
                self.pos += 1;
                Ok(Expr { kind: ExprKind::Int(n), span })
            }
            TokKind::Float(f) => {
                let f = *f;
                self.pos += 1;
                Ok(Expr { kind: ExprKind::Float(f), span })
            }
            TokKind::Size(n) => {
                let n = *n;
                self.pos += 1;
                Ok(Expr { kind: ExprKind::Size(n), span })
            }
            TokKind::Duration(n) => {
                let n = *n;
                self.pos += 1;
                Ok(Expr { kind: ExprKind::Duration(n), span })
            }
            TokKind::Str(_) | TokKind::Interp(_) => self.parse_string_token(),
            TokKind::Var(name) => {
                let name = name.share();
                self.pos += 1;
                Ok(Expr { kind: ExprKind::Var(name), span })
            }
            // Implicit-subject leading `.` / `.field.0` / `?.field` / `.{a, b}` (operates on row, `$in`, or `$_`).
            TokKind::Dot | TokKind::QuestionDot => {
                let optional = matches!(tok.kind, TokKind::QuestionDot);
                self.pos += 1;
                let base = Expr { kind: ExprKind::DotSubject, span };
                // Leading `.{name, ver: .version}` projection directly on `$_` / `$in`
                if !optional
                    && matches!(
                        self.peek(),
                        Some(Token { kind: TokKind::LBrace, span: bspan, .. }) if bspan.start == span.end
                    )
                {
                    self.pos += 1; // consume `{`
                    let (fields, close) = self.parse_project_fields()?;
                    return Ok(Expr {
                        kind: ExprKind::Project {
                            base: Scoped::new(Box::new(base), alloc),
                            fields,
                        },
                        span: span.merge(close),
                    });
                }
                let touches_step = self
                    .peek()
                    .is_some_and(|next| next.span.start == span.end);
                if optional || touches_step {
                    if let Some(step) = self.try_parse_path_step(span, optional) {
                        let full_span = span.merge(step.span);
                        let mut steps = Scoped::new(Vec::new(), alloc);
                        steps.inner_mut().push(step);
                        return Ok(Expr {
                            kind: ExprKind::CellPath {
                                base: Scoped::new(Box::new(base), alloc),
                                steps,
                            },
                            span: full_span,
                        });
                    }
                    if optional {
                        return Err(self.err(
                            self.cur_span(),
                            "expected field name or integer index after `?.`",
                        ));
                    }
                }
                Ok(base)
            }
            // Bare cell-path literal `$.a.b` or `$?.a`
            TokKind::Dollar => {
                self.pos += 1;
                let mut steps = Scoped::new(Vec::new(), alloc);
                let mut end = span;
                while let Some(t) = self.peek() {
                    if t.span.start != end.end || !matches!(t.kind, TokKind::Dot | TokKind::QuestionDot) {
                        break;
                    }
                    let optional = matches!(t.kind, TokKind::QuestionDot);
                    if steps.as_slice().len() >= MAX_PATH_STEPS {
                        return Err(self.err_budget(t.span, "cell path exceeds maximum step count"));
                    }
                    let dspan = t.span;
                    self.pos += 1;
                    let Some(step) = self.try_parse_path_step(dspan, optional) else {
                        return Err(self.err(
                            self.cur_span(),
                            "expected field name or integer index after `$.`",
                        ));
                    };
                    end = step.span;
                    steps.inner_mut().push(step);
                }
                if steps.as_slice().is_empty() {
                    return Err(self.err(span, "expected variable name or `.field` after `$`"));
                }
                Ok(Expr {
                    kind: ExprKind::BarePath(steps),
                    span: span.merge(end),
                })
            }
            TokKind::RustCell(code) => {
                let code = Scoped::new(String::from_str(code.as_str()), alloc);
                self.pos += 1;
                Ok(Expr { kind: ExprKind::RustCell { code }, span })
            }
            TokKind::LParen => self.parse_paren_expr(),
            TokKind::LBracket => self.parse_bracket_expr(),
            TokKind::LBrace => self.parse_brace_expr(),
            TokKind::Kw(Keyword::If) => self.parse_if(),
            TokKind::Kw(Keyword::Match) => self.parse_match(),
            TokKind::Kw(Keyword::Try) => self.parse_try(),
            TokKind::Ident(name) => {
                if name.as_ref() == "nothing" {
                    self.pos += 1;
                    Ok(Expr { kind: ExprKind::Nothing, span })
                } else if self.flags.bare_path_mode {
                    let name = name.share();
                    self.pos += 1;
                    let mut steps = Scoped::new(Vec::new(), alloc);
                    steps.inner_mut().push(PathStep {
                        key: PathKey::Field(name),
                        optional: false,
                        span,
                    });
                    Ok(Expr { kind: ExprKind::BarePath(steps), span })
                } else if self.flags.list_bare_words {
                    let name = name.share();
                    self.pos += 1;
                    Ok(Expr { kind: ExprKind::String(name), span })
                } else {
                    Err(self.err(span, "expected expression"))
                }
            }
            TokKind::Kw(
                Keyword::Let | Keyword::Mut | Keyword::Def | Keyword::Alias | Keyword::Else
                | Keyword::For | Keyword::In | Keyword::While | Keyword::Loop
                | Keyword::Break | Keyword::Continue | Keyword::Return
                | Keyword::Catch | Keyword::And | Keyword::Or | Keyword::Xor
                | Keyword::Not | Keyword::NotIn | Keyword::StartsWith
                | Keyword::EndsWith | Keyword::Mod | Keyword::Rust,
            ) | TokKind::DotDotDot | TokKind::DotDotLt | TokKind::DotDot
            | TokKind::PlusPlusEq | TokKind::PlusPlus | TokKind::PlusEq
            | TokKind::MinusEq | TokKind::StarEq | TokKind::SlashEq
            | TokKind::StarStar | TokKind::SlashSlash | TokKind::EqEq
            | TokKind::BangEq | TokKind::LtEq | TokKind::GtEq | TokKind::EqTilde
            | TokKind::BangTilde | TokKind::FatArrow | TokKind::Pipe | TokKind::Semi
            | TokKind::Newline | TokKind::Comma | TokKind::Colon | TokKind::Question
            | TokKind::Eq | TokKind::Plus | TokKind::Minus | TokKind::Star
            | TokKind::Slash | TokKind::Lt | TokKind::Gt | TokKind::RParen
            | TokKind::RBracket | TokKind::RBrace | TokKind::Caret | TokKind::Tilde
            | TokKind::At | TokKind::Bang | TokKind::Other(_) | TokKind::Eof => Err(self.err(span, "expected expression")),
        }
    }

    fn parse_string_token(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let tok = self.bump()?;
        let span = tok.span;
        match &tok.kind {
            TokKind::Str(s) => Ok(Expr { kind: ExprKind::String(s.share()), span }),
            TokKind::Interp(raw_parts) => {
                if raw_parts.as_slice().len() > MAX_CONTAINER_ITEMS {
                    return Err(self.err_budget(span, "string interpolation part limit exceeded"));
                }
                let mut parts = Scoped::new(Vec::with_capacity(raw_parts.as_slice().len()), alloc);
                for part in raw_parts.as_slice() {
                    match part {
                        LexInterpPart::Literal(s, _) => {
                            parts.inner_mut().push(InterpPart::Literal(s.share()));
                        }
                        LexInterpPart::Tokens(inner, ispan) => {
                            if inner.as_slice().is_empty() {
                                return Err(self.err(
                                    *ispan,
                                    "empty interpolation `()` in double-quoted string; escape with `\\(`",
                                ));
                            }
                            let expr = self.nested(*ispan, |p| {
                                let mut sub = Parser::new(p.src, inner.as_slice(), p.depth);
                                sub.skip_newlines();
                                let e = sub.parse_pipeline()?;
                                p.folds = sub.folds;
                                sub.skip_newlines();
                                if let Some(extra) = sub.peek() {
                                    return Err(sub.err(
                                        extra.span,
                                        "unexpected token inside string interpolation",
                                    ));
                                }
                                Ok(e)
                            })?;
                            parts.inner_mut().push(InterpPart::Expr(expr));
                        }
                    }
                }
                Ok(Expr { kind: ExprKind::Interpolated(parts), span })
            }
            TokKind::Kw(_) | TokKind::Ident(_) | TokKind::Var(_) | TokKind::Dollar
            | TokKind::Int(_) | TokKind::Float(_) | TokKind::Size(_)
            | TokKind::Duration(_) | TokKind::RustCell(_) | TokKind::DotDotDot
            | TokKind::DotDotLt | TokKind::DotDot | TokKind::PlusPlusEq
            | TokKind::PlusPlus | TokKind::PlusEq | TokKind::MinusEq
            | TokKind::StarEq | TokKind::SlashEq | TokKind::StarStar
            | TokKind::SlashSlash | TokKind::EqEq | TokKind::BangEq | TokKind::LtEq
            | TokKind::GtEq | TokKind::EqTilde | TokKind::BangTilde
            | TokKind::FatArrow | TokKind::QuestionDot | TokKind::Pipe
            | TokKind::Semi | TokKind::Newline | TokKind::Comma | TokKind::Colon
            | TokKind::Dot | TokKind::Question | TokKind::Eq | TokKind::Plus
            | TokKind::Minus | TokKind::Star | TokKind::Slash | TokKind::Lt
            | TokKind::Gt | TokKind::LParen | TokKind::RParen | TokKind::LBracket
            | TokKind::RBracket | TokKind::LBrace | TokKind::RBrace | TokKind::Caret
            | TokKind::Tilde | TokKind::At | TokKind::Bang | TokKind::Other(_)
            | TokKind::Eof => Err(self.err(span, "expected string literal")),
        }
    }

    fn parse_paren_expr(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let open = self.bump()?.span; // `(`
        let inner_flags = ParseFlags {
            bare_path_mode: self.flags.bare_path_mode,
            stop_at_lbrace: false,
            stop_at_comma: false,
            list_bare_words: false,
            in_list: false,
        };
        let mut expr = self.nested(open, |p| {
            p.with_flags(inner_flags, |p| {
                p.skip_newlines();
                let mut first = p.parse_stage()?;
                p.skip_newlines();
                // Allow multi-line pipelines inside `(...)` with `|` at start of next line too.
                if matches!(p.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
                    let pstart = first.span;
                    let mut pend = pstart;
                    let mut stages = Scoped::new(Vec::new(), alloc);
                    stages.inner_mut().push(first);
                    while matches!(p.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
                        p.pos += 1;
                        p.skip_newlines();
                        if stages.as_slice().len() >= MAX_PIPELINE_STAGES {
                            return Err(p.err_budget(p.cur_span(), "pipeline stage limit exceeded"));
                        }
                        let st = p.parse_stage()?;
                        pend = st.span;
                        stages.inner_mut().push(st);
                        p.skip_newlines();
                    }
                    first = Expr {
                        kind: ExprKind::Pipeline(stages),
                        span: pstart.merge(pend),
                    };
                }
                Ok(first)
            })
        })?;
        self.skip_newlines();
        let close = self.expect_rparen()?;
        expr.span = open.merge(close);
        Ok(expr)
    }

    /// Parse `[1 2 3]` / `[1, 2, 3]` list OR `[[a b]; [1 2] [3 4]]` table literal.
    fn parse_bracket_expr(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let open = self.bump()?.span; // `[`
        self.nested(open, |p| {
            p.skip_newlines();
            if matches!(p.peek(), Some(Token { kind: TokKind::RBracket, .. })) {
                let close = p.bump()?.span;
                return Ok(Expr {
                    kind: ExprKind::List(Scoped::new(Vec::new(), alloc)),
                    span: open.merge(close),
                });
            }

            // Speculatively check for table literal: `[[col1 col2]; [v1 v2] ...]`
            if matches!(p.peek(), Some(Token { kind: TokKind::LBracket, .. })) {
                if let Some(table) = p.try_parse_table_after_open(open)? {
                    return Ok(table);
                }
            }

            // Normal list literal: `[expr1 expr2 ...]` or `[expr1, expr2, ...]`
            let elem_flags = ParseFlags {
                bare_path_mode: p.flags.bare_path_mode,
                stop_at_lbrace: false,
                stop_at_comma: false,
                list_bare_words: !p.flags.bare_path_mode,
                in_list: true,
            };
            let mut items = Scoped::new(Vec::new(), alloc);
            p.with_flags(elem_flags, |p| {
                loop {
                    p.skip_newlines();
                    if matches!(p.peek(), Some(Token { kind: TokKind::RBracket, .. })) {
                        break;
                    }
                    if p.is_eof() {
                        return Err(p.err(open, "unterminated `[...]` list literal"));
                    }
                    if items.as_slice().len() >= MAX_CONTAINER_ITEMS {
                        return Err(p.err_budget(p.cur_span(), "list literal item limit exceeded"));
                    }
                    let item = p.parse_expr()?;
                    items.inner_mut().push(item);
                    p.skip_newlines();
                    if matches!(p.peek(), Some(Token { kind: TokKind::Comma, .. })) {
                        p.pos += 1;
                    }
                }
                Ok(())
            })?;
            let close = p.expect_rbracket()?;
            Ok(Expr {
                kind: ExprKind::List(items),
                span: open.merge(close),
            })
        })
    }

    fn try_parse_table_after_open(&mut self, open: Span) -> Result<Option<Expr<'a>>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        let saved = self.pos;
        self.pos += 1; // inner `[`
        let mut headers = Scoped::new(Vec::new(), alloc);
        loop {
            self.skip_newlines();
            if matches!(self.peek(), Some(Token { kind: TokKind::RBracket, .. })) {
                self.pos += 1;
                break;
            }
            let Some(tok) = self.peek() else {
                self.pos = saved;
                return Ok(None);
            };
            let Some(col) = self.token_key(tok) else {
                self.pos = saved;
                return Ok(None);
            };
            if headers.as_slice().len() >= MAX_CONTAINER_ITEMS {
                return Err(self.err_budget(tok.span, "table header column limit exceeded"));
            }
            headers.inner_mut().push(col);
            self.pos += 1;
            self.skip_newlines();
            if matches!(self.peek(), Some(Token { kind: TokKind::Comma, .. })) {
                self.pos += 1;
            }
        }

        self.skip_newlines();
        if !matches!(self.peek(), Some(Token { kind: TokKind::Semi, .. })) {
            self.pos = saved;
            return Ok(None);
        }
        self.pos += 1; // consume `;`

        // Committed to table literal! Parse row lists `[e1 e2 ...]` until outer `]`.
        let elem_flags = ParseFlags {
            bare_path_mode: self.flags.bare_path_mode,
            stop_at_lbrace: false,
            stop_at_comma: false,
            list_bare_words: !self.flags.bare_path_mode,
            in_list: true,
        };
        let mut rows = Scoped::new(Vec::new(), alloc);
        self.with_flags(elem_flags, |p| {
            loop {
                p.skip_newlines();
                if matches!(p.peek(), Some(Token { kind: TokKind::RBracket, .. })) {
                    break;
                }
                if p.is_eof() {
                    return Err(p.err(open, "unterminated `[[...]; ...]` table literal"));
                }
                if rows.as_slice().len() >= MAX_CONTAINER_ITEMS {
                    return Err(p.err_budget(p.cur_span(), "table row limit exceeded"));
                }
                if !matches!(p.peek(), Some(Token { kind: TokKind::LBracket, .. })) {
                    return Err(p.err(p.cur_span(), "expected `[` for table row"));
                }
                let row_open = p.bump()?.span;
                let mut row = Scoped::new(Vec::new(), alloc);
                loop {
                    p.skip_newlines();
                    if matches!(p.peek(), Some(Token { kind: TokKind::RBracket, .. })) {
                        p.pos += 1;
                        break;
                    }
                    if p.is_eof() {
                        return Err(p.err(row_open, "unterminated table row `[...]`"));
                    }
                    if row.as_slice().len() >= MAX_CONTAINER_ITEMS {
                        return Err(p.err_budget(p.cur_span(), "table row cell limit exceeded"));
                    }
                    row.inner_mut().push(p.parse_expr()?);
                    p.skip_newlines();
                    if matches!(p.peek(), Some(Token { kind: TokKind::Comma, .. })) {
                        p.pos += 1;
                    }
                }
                rows.inner_mut().push(row);
                p.skip_newlines();
                if matches!(p.peek(), Some(Token { kind: TokKind::Comma, .. })) {
                    p.pos += 1;
                }
            }
            Ok(())
        })?;

        let close = self.expect_rbracket()?;
        Ok(Some(Expr {
            kind: ExprKind::Table { headers, rows },
            span: open.merge(close),
        }))
    }

    /// Parse `{|x, y| ... }` closure, `{a: 1, b: 2}` record, or `{ ... }` block.
    fn parse_brace_expr(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let open = self.bump()?.span; // `{`
        self.nested(open, |p| {
            p.skip_newlines();

            // Empty `{}` -> empty Record
            if matches!(p.peek(), Some(Token { kind: TokKind::RBrace, .. })) {
                let close = p.bump()?.span;
                return Ok(Expr {
                    kind: ExprKind::Record(Scoped::new(Vec::new(), alloc)),
                    span: open.merge(close),
                });
            }

            // Closure: `{|x, y| body }` or `{|| body }`
            if matches!(p.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
                p.pos += 1; // opening `|`
                let mut params = Scoped::new(Vec::new(), alloc);
                loop {
                    if matches!(p.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
                        p.pos += 1; // closing `|`
                        break;
                    }
                    if p.is_eof() {
                        return Err(p.err(open, "unterminated closure parameter list `|...|`"));
                    }
                    if params.as_slice().len() >= MAX_PARAMS {
                        return Err(p.err_budget(p.cur_span(), "closure parameter limit exceeded"));
                    }
                    let pname = p.parse_binding_name("expected closure parameter name")?;
                    // Optional `: TypeAnn` inside closure params `{|x: int| ...}`
                    if matches!(p.peek(), Some(Token { kind: TokKind::Colon, .. })) {
                        p.pos += 1;
                        p.parse_type_ann()?;
                    }
                    params.inner_mut().push(pname);
                    if matches!(p.peek(), Some(Token { kind: TokKind::Comma, .. })) {
                        p.pos += 1;
                    }
                }
                let mut body = p.with_flags(ParseFlags::DEFAULT, |p| p.parse_block(true))?;
                let close = p.expect_rbrace()?;
                body.span = open.merge(close);
                return Ok(Expr {
                    kind: ExprKind::Closure {
                        params,
                        body: Rc::new_in(body, alloc),
                    },
                    span: open.merge(close),
                });
            }

            // Record: starts with `(ident | keyword | string) ':'`
            let is_record = matches!(
                (p.peek().map(|t| &t.kind), p.peek_at(1).map(|t| &t.kind)),
                (
                    Some(TokKind::Ident(_) | TokKind::Kw(_) | TokKind::Str(_)),
                    Some(TokKind::Colon),
                )
            );

            if is_record {
                let mut entries = Scoped::new(Vec::new(), alloc);
                p.with_flags(ParseFlags::DEFAULT, |p| {
                    loop {
                        p.skip_newlines();
                        if matches!(p.peek(), Some(Token { kind: TokKind::RBrace, .. })) {
                            break;
                        }
                        if p.is_eof() {
                            return Err(p.err(open, "unterminated `{...}` record literal"));
                        }
                        if entries.as_slice().len() >= MAX_CONTAINER_ITEMS {
                            return Err(
                                p.err_budget(p.cur_span(), "record literal field limit exceeded")
                            );
                        }
                        let Some(key_tok) = p.peek() else {
                            return Err(p.err(p.cur_span(), "expected record key"));
                        };
                        let Some(key) = p.token_key(key_tok) else {
                            return Err(p.err(key_tok.span, "expected record key"));
                        };
                        p.pos += 1;
                        if !matches!(p.peek(), Some(Token { kind: TokKind::Colon, .. })) {
                            return Err(p.err(p.cur_span(), "expected `:` after record key"));
                        }
                        p.pos += 1;
                        p.skip_newlines();
                        let val = p.parse_expr()?;
                        entries.inner_mut().push((key, val));
                        p.skip_newlines();
                        if matches!(p.peek(), Some(Token { kind: TokKind::Comma, .. })) {
                            p.pos += 1;
                        }
                    }
                    Ok(())
                })?;
                let close = p.expect_rbrace()?;
                return Ok(Expr {
                    kind: ExprKind::Record(entries),
                    span: open.merge(close),
                });
            }

            // Otherwise: block expression `{ stmt1; stmt2 }`
            let mut block = p.with_flags(ParseFlags::DEFAULT, |p| p.parse_block(true))?;
            let close = p.expect_rbrace()?;
            block.span = open.merge(close);
            Ok(Expr {
                kind: ExprKind::Block(block),
                span: open.merge(close),
            })
        })
    }

    fn parse_if(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `if`
        self.nested(start, |p| {
            let cond = p.with_flags(
                ParseFlags { stop_at_lbrace: true, ..ParseFlags::DEFAULT },
                |p| p.parse_stage(),
            )?;
            let then_block = p.parse_braced_block("expected `{` after `if` condition")?;
            let mut end = then_block.span;

            // Peek past optional newlines to see if an `else` branch follows.
            let saved = p.pos;
            p.skip_newlines();
            let else_branch = if p.eat_kw(Keyword::Else).is_some() {
                p.skip_newlines();
                let eb = if p.peek_is_kw(Keyword::If) {
                    p.parse_if()?
                } else {
                    let blk = p.parse_braced_block("expected `{` or `if` after `else`")?;
                    let bspan = blk.span;
                    Expr { kind: ExprKind::Block(blk), span: bspan }
                };
                end = eb.span;
                Some(Scoped::new(Box::new(eb), alloc))
            } else {
                p.pos = saved;
                None
            };

            Ok(Expr {
                kind: ExprKind::If {
                    cond: Scoped::new(Box::new(cond), alloc),
                    then_block,
                    else_branch,
                },
                span: start.merge(end),
            })
        })
    }

    fn parse_match(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `match`
        self.nested(start, |p| {
            let scrutinee = p.with_flags(
                ParseFlags { stop_at_lbrace: true, ..ParseFlags::DEFAULT },
                |p| p.parse_stage(),
            )?;
            let open = p.expect_lbrace("expected `{` to start `match` arms")?;
            let mut arms = Scoped::new(Vec::new(), alloc);

            loop {
                p.skip_newlines();
                if matches!(p.peek(), Some(Token { kind: TokKind::RBrace, .. })) {
                    break;
                }
                if p.is_eof() {
                    return Err(p.err(open, "unterminated `match { ... }` expression"));
                }
                if arms.as_slice().len() >= MAX_MATCH_ARMS {
                    return Err(p.err_budget(p.cur_span(), "match arm limit exceeded"));
                }
                let arm_start = p.cur_span();
                let pattern = p.parse_pattern()?;
                let guard = if p.eat_kw(Keyword::If).is_some() {
                    Some(p.with_flags(ParseFlags::DEFAULT, |p| p.parse_expr())?)
                } else {
                    None
                };
                if !matches!(p.peek(), Some(Token { kind: TokKind::FatArrow, .. })) {
                    return Err(p.err(p.cur_span(), "expected `=>` in `match` arm"));
                }
                p.pos += 1;
                p.skip_newlines();

                let body = p.with_flags(
                    ParseFlags { stop_at_comma: true, ..ParseFlags::DEFAULT },
                    |p| p.parse_pipeline(),
                )?;
                let arm_span = arm_start.merge(body.span);
                arms.inner_mut().push(MatchArm { pattern, guard, body, span: arm_span });

                p.skip_newlines();
                if matches!(p.peek(), Some(Token { kind: TokKind::Comma, .. })) {
                    p.pos += 1;
                }
            }

            let close = p.expect_rbrace()?;
            Ok(Expr {
                kind: ExprKind::Match {
                    scrutinee: Scoped::new(Box::new(scrutinee), alloc),
                    arms,
                },
                span: start.merge(close),
            })
        })
    }

    fn parse_pattern(&mut self) -> Result<Pattern<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let first = self.parse_pattern_atom()?;
        if !matches!(self.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
            return Ok(first);
        }
        let mut pats = Scoped::new(Vec::new(), alloc);
        pats.inner_mut().push(first);
        while matches!(self.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
            self.pos += 1;
            if pats.as_slice().len() >= MAX_MATCH_ARMS {
                return Err(self.err_budget(self.cur_span(), "or-pattern branch limit exceeded"));
            }
            pats.inner_mut().push(self.parse_pattern_atom()?);
        }
        Ok(Pattern::Or(pats))
    }

    fn parse_pattern_atom(&mut self) -> Result<Pattern<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let Some(tok) = self.peek() else {
            return Err(self.err(self.cur_span(), "expected pattern in `match` arm"));
        };
        let span = tok.span;

        match &tok.kind {
            TokKind::Kw(Keyword::Null) => {
                self.pos += 1;
                Ok(Pattern::Literal(Expr { kind: ExprKind::Nothing, span }))
            }
            TokKind::Kw(Keyword::True) => {
                self.pos += 1;
                Ok(Pattern::Literal(Expr { kind: ExprKind::Bool(true), span }))
            }
            TokKind::Kw(Keyword::False) => {
                self.pos += 1;
                Ok(Pattern::Literal(Expr { kind: ExprKind::Bool(false), span }))
            }
            TokKind::Str(s) => {
                let s = s.share();
                self.pos += 1;
                Ok(Pattern::Literal(Expr { kind: ExprKind::String(s), span }))
            }
            TokKind::Int(n) => {
                let start_n = *n;
                self.pos += 1;
                self.finish_int_pattern(start_n, span)
            }
            TokKind::Minus => {
                let mspan = self.bump()?.span;
                let neg = self.parse_negated_literal(mspan)?;
                if let ExprKind::Int(start_n) = neg.kind {
                    self.finish_int_pattern(start_n, neg.span)
                } else {
                    Ok(Pattern::Literal(neg))
                }
            }
            TokKind::Float(f) => {
                let f = *f;
                self.pos += 1;
                Ok(Pattern::Literal(Expr { kind: ExprKind::Float(f), span }))
            }
            TokKind::Size(n) => {
                let n = *n;
                self.pos += 1;
                Ok(Pattern::Literal(Expr { kind: ExprKind::Size(n), span }))
            }
            TokKind::Duration(n) => {
                let n = *n;
                self.pos += 1;
                Ok(Pattern::Literal(Expr { kind: ExprKind::Duration(n), span }))
            }
            TokKind::Var(s) => {
                let s = s.share();
                self.pos += 1;
                Ok(Pattern::Binding(s))
            }
            TokKind::Ident(s) => {
                let s = s.share();
                self.pos += 1;
                match s.as_ref() {
                    "_" => Ok(Pattern::Wildcard),
                    "nothing" => Ok(Pattern::Literal(Expr { kind: ExprKind::Nothing, span })),
                    _ => Ok(Pattern::Binding(s)),
                }
            }
            TokKind::Kw(
                Keyword::Let | Keyword::Mut | Keyword::Def | Keyword::Alias | Keyword::If
                | Keyword::Else | Keyword::Match | Keyword::For | Keyword::In
                | Keyword::While | Keyword::Loop | Keyword::Break
                | Keyword::Continue | Keyword::Return | Keyword::Try
                | Keyword::Catch | Keyword::And | Keyword::Or | Keyword::Xor
                | Keyword::Not | Keyword::NotIn | Keyword::StartsWith
                | Keyword::EndsWith | Keyword::Mod | Keyword::Rust,
            ) | TokKind::Dollar | TokKind::Interp(_) | TokKind::RustCell(_)
            | TokKind::DotDotDot | TokKind::DotDotLt | TokKind::DotDot
            | TokKind::PlusPlusEq | TokKind::PlusPlus | TokKind::PlusEq
            | TokKind::MinusEq | TokKind::StarEq | TokKind::SlashEq
            | TokKind::StarStar | TokKind::SlashSlash | TokKind::EqEq
            | TokKind::BangEq | TokKind::LtEq | TokKind::GtEq | TokKind::EqTilde
            | TokKind::BangTilde | TokKind::FatArrow | TokKind::QuestionDot
            | TokKind::Pipe | TokKind::Semi | TokKind::Newline | TokKind::Comma
            | TokKind::Colon | TokKind::Dot | TokKind::Question | TokKind::Eq
            | TokKind::Plus | TokKind::Star | TokKind::Slash | TokKind::Lt
            | TokKind::Gt | TokKind::LParen | TokKind::RParen | TokKind::LBracket
            | TokKind::RBracket | TokKind::LBrace | TokKind::RBrace | TokKind::Caret
            | TokKind::Tilde | TokKind::At | TokKind::Bang | TokKind::Other(_)
            | TokKind::Eof => Err(self.err(span, "expected pattern in `match` arm")),
        }
    }

    fn finish_int_pattern(&mut self, start: i64, start_span: Span) -> Result<Pattern<'a>, ShellError<'a>>
    using alloc: Alloc<'a>
    {
        if matches!(self.peek(), Some(Token { kind: TokKind::DotDot | TokKind::DotDotLt, .. })) {
            let op = self.bump()?;
            let inclusive = matches!(op.kind, TokKind::DotDot);
            let end = self.parse_signed_int_pattern()?;
            Ok(Pattern::Range { start, end, inclusive })
        } else {
            Ok(Pattern::Literal(Expr {
                kind: ExprKind::Int(start),
                span: start_span,
            }))
        }
    }

    fn parse_signed_int_pattern(&mut self) -> Result<i64, ShellError<'a>> using alloc: Alloc<'a> {
        let Some(tok) = self.peek() else {
            return Err(self.err(self.cur_span(), "expected integer range bound in pattern"));
        };
        if let TokKind::Int(n) = tok.kind {
            self.pos += 1;
            return Ok(n);
        }
        if matches!(tok.kind, TokKind::Minus) {
            self.pos += 1;
            let expr = self.parse_negated_literal(tok.span)?;
            if let ExprKind::Int(n) = expr.kind {
                return Ok(n);
            }
            return Err(self.err(expr.span, "expected integer range bound in pattern"));
        }
        Err(self.err(tok.span, "expected integer range bound in pattern"))
    }

    fn parse_try(&mut self) -> Result<Expr<'a>, ShellError<'a>> using alloc: Alloc<'a> {
        let start = self.bump()?.span; // `try`
        self.nested(start, |p| {
            let try_block = p.parse_braced_block("expected `{` after `try`")?;
            let mut end = try_block.span;

            let saved = p.pos;
            p.skip_newlines();
            let (catch_var, catch_block) = if p.eat_kw(Keyword::Catch).is_some() {
                p.skip_newlines();
                let open = p.expect_lbrace("expected `{` after `catch`")?;
                p.skip_newlines();
                let mut var = None;
                if matches!(p.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
                    p.pos += 1; // opening `|`
                    if !matches!(p.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
                        let name = p.parse_binding_name("expected error variable name in `catch {|e| ...}`")?;
                        if matches!(p.peek(), Some(Token { kind: TokKind::Colon, .. })) {
                            p.pos += 1;
                            p.parse_type_ann()?;
                        }
                        var = Some(name);
                    }
                    if !matches!(p.peek(), Some(Token { kind: TokKind::Pipe, .. })) {
                        return Err(p.err(p.cur_span(), "expected `|` after `catch` binding"));
                    }
                    p.pos += 1; // closing `|`
                }
                let mut block = p.with_flags(ParseFlags::DEFAULT, |p| p.parse_block(true))?;
                let close = p.expect_rbrace()?;
                block.span = open.merge(close);
                end = block.span;
                (var, Some(block))
            } else {
                p.pos = saved;
                (None, None)
            };

            Ok(Expr {
                kind: ExprKind::Try {
                    try_block,
                    catch_var,
                    catch_block,
                },
                span: start.merge(end),
            })
        })
    }
}

/// Borrow a token as a word (identifier or keyword) for names, field keys, or flags.
fn token_word<'x>(tok: &'x Token<'_>) -> Option<&'x str> {
    if let TokKind::Ident(s) = &tok.kind {
        Some(s.as_ref())
    } else if let TokKind::Kw(kw) = &tok.kind {
        Some(kw.as_str())
    } else {
        None
    }
}

/// Tokens that can be part of an unquoted bare-word command name or argument
/// (`Cargo.toml`, `./src/main.rs`, `*.rs`, `https://a.b/c?x=1`, `FOO=bar`).
fn is_bare_word_token(kind: &TokKind<'_>, stop_at_comma: bool) -> bool {
    if stop_at_comma && matches!(kind, TokKind::Comma) {
        return false;
    }
    !matches!(
        kind,
        TokKind::Pipe
            | TokKind::Semi
            | TokKind::Newline
            | TokKind::LParen
            | TokKind::RParen
            | TokKind::LBracket
            | TokKind::RBracket
            | TokKind::LBrace
            | TokKind::RBrace
            | TokKind::Str(_)
            | TokKind::Interp(_)
            | TokKind::RustCell(_)
            | TokKind::Eof
    )
}

/// Tokens that, when immediately touching a literal (e.g. `127.0.0.1`, `2026-11-24`, `true.txt`),
/// signal that the whole run is a bare path/word argument rather than a scalar literal.
fn is_bare_word_glue_token(kind: &TokKind<'_>) -> bool {
    matches!(
        kind,
        TokKind::Dot
            | TokKind::Slash
            | TokKind::Minus
            | TokKind::Ident(_)
            | TokKind::Kw(_)
            | TokKind::Star
            | TokKind::Colon
            | TokKind::At
            | TokKind::Tilde
            | TokKind::Eq
            | TokKind::Plus
            | TokKind::Question
            | TokKind::Other(_)
    )
}

fn stmt_span(stmt: &Stmt<'_>) -> Span {
    match stmt {
        Stmt::Let { span, .. }
        | Stmt::Assign { span, .. }
        | Stmt::Def { span, .. }
        | Stmt::Alias { span, .. }
        | Stmt::For { span, .. }
        | Stmt::While { span, .. }
        | Stmt::Loop { span, .. }
        | Stmt::Break(span)
        | Stmt::Continue(span)
        | Stmt::Return { span, .. } => *span,
        Stmt::Expr(e) => e.span,
    }
}

fn call_arg_span(arg: &CallArg<'_>) -> Span {
    match arg {
        CallArg::Positional(e) => e.span,
        CallArg::Flag { span, .. } => *span,
    }
}

fn is_structured_data_ext(ext: &str) -> bool {
    ext.eq_ignore_ascii_case("toml")
        || ext.eq_ignore_ascii_case("lock")
        || ext.eq_ignore_ascii_case("json")
        || ext.eq_ignore_ascii_case("jsonl")
        || ext.eq_ignore_ascii_case("ndjson")
        || ext.eq_ignore_ascii_case("csv")
        || ext.eq_ignore_ascii_case("tsv")
}

/// Distinguish an inline row-filter predicate (`[source == null]`, `[size > 1mb]`, `[.active]`)
/// from an index/slice expression (`[0]`, `[-1]`, `[0..10]`, `["key"]`, `[$i]`).
fn is_filter_expr<'a>(expr: &Expr<'a>, remaining: usize) -> Result<bool, ShellError<'a>>
using alloc: Alloc<'a>
{
    let Some(next) = remaining.checked_sub(1) else {
        return Err(ShellError::new(ErrorKind::Budget, expr.span, "filter expression depth exceeded", alloc));
    };
    Ok(match &expr.kind {
        ExprKind::BarePath(_) | ExprKind::DotSubject => true,
        ExprKind::Unary { op: UnaryOp::Not, .. } => true,
        ExprKind::Unary { op: UnaryOp::Neg, expr: inner } => is_filter_expr(inner.inner(), next)?,
        ExprKind::Binary { op, left, right } => {
            matches!(
                op,
                BinaryOp::Eq
                    | BinaryOp::Ne
                    | BinaryOp::Lt
                    | BinaryOp::Le
                    | BinaryOp::Gt
                    | BinaryOp::Ge
                    | BinaryOp::RegexMatch
                    | BinaryOp::RegexNotMatch
                    | BinaryOp::StartsWith
                    | BinaryOp::EndsWith
                    | BinaryOp::In
                    | BinaryOp::NotIn
                    | BinaryOp::And
                    | BinaryOp::Or
                    | BinaryOp::Xor
            ) || is_filter_expr(left.inner(), next)?
                || is_filter_expr(right.inner(), next)?
        }
        ExprKind::CellPath { base, .. }
        | ExprKind::Flatten { base }
        | ExprKind::IndexSlice { base, .. }
        | ExprKind::Filter { base, .. }
        | ExprKind::Project { base, .. } => is_filter_expr(base.inner(), next)?,
        ExprKind::Nothing | ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::Float(_)
        | ExprKind::String(_) | ExprKind::Size(_) | ExprKind::Duration(_)
        | ExprKind::Interpolated(_) | ExprKind::List(_) | ExprKind::Record(_)
        | ExprKind::Table { .. } | ExprKind::Closure { .. } | ExprKind::Var(_)
        | ExprKind::Range { .. } | ExprKind::Pipeline(_) | ExprKind::Call(_)
        | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Try { .. }
        | ExprKind::Block(_) | ExprKind::RustCell { .. } => false,
    })
}
