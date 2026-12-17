//! The part of rustc's `Parser` (`compiler/rustc_parse/src/parser/mod.rs` at rust-lang/rust
//! 12433c307, MIT or Apache-2.0) rustfmt drives over a macro's arguments: a cursor over rustc's
//! tokens with `token`, `prev_token`, `bump`, `eat` and `look_ahead`, and `parse_expr`,
//! `parse_ty`, `parse_pat_no_top_alt` and `parse_item`, which parse the fragment starting at the
//! current token with rust-analyzer's parser and lower it with rustc's spans. A fragment
//! rust-analyzer parses with an error, or whose end falls inside one of rustc's tokens (half of
//! a `>>`), is an error, as a fragment rustc cannot parse is.

use core::cell::Cell;
use std::borrow::Cow;
use std::rc::Rc;

use parser::{PrefixEntryPoint, Step, TopEntryPoint};
use syntax::view::{self as ra, AstNode};
use syntax::{LexedStr, Parse, SyntaxTreeBuilder};

use crate::ast::token::{NonterminalKind, NtExprKind, Token, TokenKind};
use crate::ast::tokenstream::{TokenStream, TokenTree};
use crate::ast::{self, ThinVec};
use crate::parse::lower::{DelimIndex, Lower};
use crate::parse::session::ParseSess;
use crate::span::{BytePos, Ident, Pos, Span, kw};

/// What `eat`, `check` and `expect` look for: rustc's `ExpTokenPair` and `ExpKeywordPair`.
#[derive(Clone, Copy)]
pub(crate) enum Exp {
    Tok(TokenKind),
    Kw(crate::span::Symbol),
}

/// A macro argument that did not parse as what rustfmt tried; rustfmt cancels it and tries the
/// next kind of argument.
#[derive(Debug)]
pub(crate) struct PErr {
    pub(crate) span: Span,
    message: Cow<'static, str>,
}

impl PErr {
    pub(crate) fn cancel(self) {
        blaze_trace::trace!(span = ?self.span, "macro argument: {}", self.message);
    }
}

pub(crate) type PResult<T> = Result<T, PErr>;

/// rustc's `ForceCollect`, `AllowConstBlockItems`, `FollowedByType` and `InnerAttrPolicy`: the
/// arguments rustfmt passes, which change nothing here.
#[derive(Clone, Copy)]
pub(crate) enum ForceCollect {
    No,
}
#[derive(Clone, Copy)]
pub(crate) enum AllowConstBlockItems {
    Yes,
    DoesNotMatter,
}
#[derive(Clone, Copy)]
pub(crate) enum FollowedByType {
    No,
}
#[derive(Clone, Copy)]
pub(crate) enum InnerAttrPolicy {
    Permitted,
}

#[derive(Clone)]
pub(crate) struct Parser<'a> {
    pub(crate) psess: &'a ParseSess,
    tokens: Rc<[Token]>,
    delims: Rc<DelimIndex>,
    // Speculative expression/type/pattern/item parses share one work limit.
    remaining_bytes: Rc<Cell<usize>>,
    /// The index of `token` in `tokens`; `tokens.len()` at the end.
    pos: usize,
    pub(crate) token: Token,
    pub(crate) prev_token: Token,
}

impl<'a> Parser<'a> {
    pub(crate) fn new(psess: &'a ParseSess, stream: &TokenStream) -> Parser<'a> {
        let mut tokens = Vec::new();
        flatten(stream, &mut tokens);
        let delims = Rc::new(DelimIndex::new(stream));
        let bytes = tokens.first().zip(tokens.last()).map_or(0, |(first, last)| {
            BytePos(last.span.hi().0.saturating_sub(first.span.lo().0)).to_usize()
        });
        let dummy = Token::new(TokenKind::Eof, Span::default());
        let mut parser = Parser {
            psess,
            tokens: tokens.into(),
            delims,
            remaining_bytes: Rc::new(Cell::new(bytes.saturating_mul(64))),
            pos: 0,
            token: dummy,
            prev_token: dummy,
        };
        parser.token = parser.token_at(0, dummy.span);
        parser
    }

    /// The token at `i`, or rustc's end-of-stream token, which takes the span of the token
    /// before it.
    fn token_at(&self, i: usize, fallback: Span) -> Token {
        match self.tokens.get(i) {
            Some(t) => *t,
            None => Token::new(
                TokenKind::Eof,
                self.tokens.last().map_or(fallback, |t| t.span),
            ),
        }
    }

    pub(crate) fn bump(&mut self) {
        self.prev_token = self.token;
        if self.pos < self.tokens.len() {
            self.pos += 1;
        }
        self.token = self.token_at(self.pos, self.prev_token.span);
    }

    pub(crate) fn look_ahead<R>(&self, dist: usize, looker: impl FnOnce(&Token) -> R) -> R {
        looker(&self.token_at(self.pos.saturating_add(dist), self.token.span))
    }

    pub(crate) fn check(&self, exp: Exp) -> bool {
        match exp {
            Exp::Tok(kind) => self.token.kind == kind,
            Exp::Kw(kw) => self.token.is_keyword(kw),
        }
    }

    pub(crate) fn eat(&mut self, exp: Exp) -> bool {
        let found = self.check(exp);
        if found {
            self.bump();
        }
        found
    }

    pub(crate) fn eat_keyword(&mut self, exp: Exp) -> bool {
        self.eat(exp)
    }

    pub(crate) fn require_token(&mut self, exp: Exp) -> PResult<()> {
        if self.eat(exp) {
            Ok(())
        } else {
            Err(self.err("expected a different token"))
        }
    }

    fn err(&self, message: impl Into<Cow<'static, str>>) -> PErr {
        PErr {
            span: self.token.span,
            message: message.into(),
        }
    }

    pub(crate) fn nonterminal_may_begin_with(kind: NonterminalKind, token: &Token) -> bool {
        match kind {
            NonterminalKind::Expr(NtExprKind::Expr2021 { .. }) => {
                token.can_begin_expr() && !token.is_keyword(kw::Let) && !token.is_keyword(kw::Const)
            }
            NonterminalKind::Expr(NtExprKind::Expr) => {
                (token.can_begin_expr() || token.is_keyword(kw::Underscore))
                    && !token.is_keyword(kw::Let)
            }
            NonterminalKind::Ty => token.can_begin_type(),
            NonterminalKind::Pat(pat_kind) => token.can_begin_pattern(pat_kind),
            NonterminalKind::Item | NonterminalKind::Stmt | NonterminalKind::TT => !matches!(
                token.kind,
                TokenKind::CloseParen | TokenKind::CloseBrace | TokenKind::CloseBracket
            ),
            NonterminalKind::Block
            | NonterminalKind::Ident
            | NonterminalKind::Lifetime
            | NonterminalKind::Literal
            | NonterminalKind::Meta
            | NonterminalKind::Path
            | NonterminalKind::Vis
            | NonterminalKind::Guard => false,
        }
    }

    // ---- fragments ----

    pub(crate) fn parse_expr(&mut self) -> PResult<Box<ast::Expr>> {
        self.fragment(
            PrefixEntryPoint::Expr,
            TopEntryPoint::Expr,
            |lower, root| ra::Expr::cast(root).map(|e| lower.expr(e)),
        )
    }

    pub(crate) fn parse_ty(&mut self) -> PResult<Box<ast::Ty>> {
        self.fragment(PrefixEntryPoint::Ty, TopEntryPoint::Type, |lower, root| {
            ra::Type::cast(root).map(|t| lower.ty(t))
        })
    }

    pub(crate) fn parse_pat_no_top_alt(
        &mut self,
        _expected: Option<()>,
        _loc: Option<()>,
    ) -> PResult<ast::Pat> {
        self.fragment(
            PrefixEntryPoint::Pat,
            TopEntryPoint::Pattern,
            |lower, root| ra::Pat::cast(root).map(|p| lower.pat_val(p)),
        )
    }

    pub(crate) fn parse_item(
        &mut self,
        _: ForceCollect,
        _: AllowConstBlockItems,
    ) -> PResult<Option<Box<ast::Item>>> {
        if self.token.kind == TokenKind::Eof {
            return Ok(None);
        }
        self.fragment(
            PrefixEntryPoint::Item,
            TopEntryPoint::MacroItems,
            |lower, root| {
                // MacroItems accepts inner attributes alongside the item.
                // The return type cannot represent those siblings.
                let mut item = None;
                for child in root.children_with_tokens() {
                    match child {
                        syntax::NodeOrToken::Token(t)
                            if t.kind() == syntax::SyntaxKind::WHITESPACE => {}
                        syntax::NodeOrToken::Token(_) => return None,
                        syntax::NodeOrToken::Node(node) => {
                            if item.is_some() {
                                return None;
                            }
                            item = Some(ra::Item::cast(node)?);
                        }
                    }
                }
                Some(lower.item(item?))
            },
        )
    }

    /// Parses the fragment starting at the current token with `prefix`, reparses exactly its
    /// text with `top` and lowers that tree; the cursor then moves past the fragment.
    fn fragment<T>(
        &mut self,
        prefix: PrefixEntryPoint,
        top: TopEntryPoint,
        lower: impl FnOnce(&Lower<'_>, ra::Node<'_>) -> Option<T>,
    ) -> PResult<T> {
        let Some(tokens) = self.tokens.get(self.pos..) else {
            return Err(self.err("invalid fragment cursor"));
        };
        if tokens.is_empty() || self.token.kind == TokenKind::Eof {
            return Err(self.err("expected a fragment, found the end"));
        }
        let lo = self.token.span.lo();
        let edition = self.psess.edition();
        let ra_edition = edition.to_ra();
        let file = self.psess.span_to_file_contents(self.token.span);
        // Lexing the whole remaining suffix for each argument is quadratic.
        // Grow at token boundaries until the parser has real lookahead past
        // the fragment or the window reaches the actual end of the stream.
        let mut width = tokens.len().min(16);
        let (text, k, prev_token) = loop {
            let window = tokens
                .get(..width)
                .ok_or_else(|| self.err("invalid fragment window"))?;
            let end = window
                .last()
                .ok_or_else(|| self.err("empty fragment window"))?
                .span
                .hi();
            let text = file.snippet(Span::with_root_ctxt(lo, end))
                .map_err(|cause| self.err(format!("macro argument outside its file: {cause:?}")))?;
            let remaining = self.remaining_bytes.get().checked_sub(text.len())
                .ok_or_else(|| self.err("macro fragment parsing budget exhausted"))?;
            self.remaining_bytes.set(remaining);
            let lexed = LexedStr::new(ra_edition, text);
            let input = lexed.to_input(ra_edition);
            let parse_prefix = |input: &parser::Input| {
                let mut consumed = 0usize;
                let mut failure = None;
                for step in prefix.parse(input).iter() {
                    match step {
                        Step::Token { n_input_tokens, .. } => consumed += usize::from(n_input_tokens),
                        Step::FloatSplit { .. } => consumed += 1,
                        Step::Error { msg } => {
                            failure.get_or_insert_with(|| msg.to_owned());
                        }
                        Step::Enter { .. } | Step::Exit => {}
                    }
                }
                // A truncated named call may reach the window boundary only
                // on retry. Get real lookahead before reporting an error.
                if width < tokens.len()
                    && input.len().saturating_sub(consumed) < parser::Tokens::PAD
                {
                    Ok(None)
                } else if let Some(reason) = failure {
                    Err(reason)
                } else {
                    Ok(Some(consumed))
                }
            };
            let parsed = parse_prefix(&input).or_else(|reason| {
                let next = named_argument_input(&input)?;
                parse_prefix(&next).map_err(|_| reason)
            });
            let Some(consumed) = parsed.map_err(|reason| self.err(reason))? else {
                width = tokens.len().min(width.saturating_mul(2));
                continue;
            };
            if consumed == 0 {
                return Err(self.err("a fragment rust-analyzer could not parse"));
            }
            let Some(last) = (0..lexed.len())
                .filter(|&i| !lexed.kind(i).is_trivia())
                .nth(consumed - 1)
            else {
                return Err(self.err("a fragment past the end"));
            };
            if let Some((i, reason)) = lexed.errors().find(|&(i, _)| i <= last) {
                return Err(self.err(format!("fragment token {i}: {reason}")));
            }
            let frag_end = lexed.text_range(last).end;
            let end_pos = lo.checked_add(frag_end)
                .ok_or_else(|| self.err("fragment offset exceeds source map address space"))?;
            let Some((k, token)) = window.iter().enumerate().find(|(_, t)| t.span.hi() == end_pos)
            else {
                return Err(self.err("a fragment ending inside a token"));
            };
            let fragment = text.get(..frag_end).ok_or_else(|| self.err("invalid fragment span"))?;
            break (fragment, self.pos + k, *token);
        };
        let parse = parse_ra(text, ra_edition, top)
            .map_err(|(at, reason)| self.err(format!("fragment byte {at}: {reason}")))?;
        let root = parse.root();
        if root.kind() == syntax::SyntaxKind::ERROR {
            return Err(self.err("a fragment rust-analyzer could not reparse"));
        }
        let lowering = Lower::new(lo, edition, &self.delims);
        let value = lower(&lowering, root);
        lowering.finish().map_err(|unsupported| PErr {
            span: unsupported.span,
            message: Cow::Owned(unsupported.message),
        })?;
        let value = value.ok_or_else(|| self.err("a fragment of another kind"))?;

        self.prev_token = prev_token;
        self.pos = k + 1;
        self.token = self.token_at(self.pos, self.prev_token.span);
        Ok(value)
    }

    // ---- by hand ----

    pub(crate) fn parse_ident(&mut self) -> PResult<Ident> {
        match self.token.ident() {
            Some((ident, _)) if !self.token.is_reserved_ident() => {
                self.bump();
                Ok(ident)
            }
            Some(_) | None => Err(self.err("expected an identifier")),
        }
    }

    /// rustc's `parse_visibility`.
    pub(crate) fn parse_visibility(&mut self, _: FollowedByType) -> PResult<ast::Visibility> {
        if !self.token.is_keyword(kw::Pub) {
            return Ok(ast::Visibility {
                kind: ast::VisibilityKind::Inherited,
                span: self.token.span.shrink_to_lo(),
            });
        }
        self.bump();
        let lo = self.prev_token.span;
        if self.token.kind == TokenKind::OpenParen {
            let in_path = self.look_ahead(1, |t| t.is_keyword(kw::In));
            let short = self.look_ahead(2, |t| t.kind == TokenKind::CloseParen)
                && self.look_ahead(1, |t| {
                    t.is_keyword(kw::Crate)
                        || t.is_keyword(kw::Super)
                        || t.is_keyword(kw::SelfLower)
                });
            if in_path || short {
                self.bump();
                if in_path {
                    self.bump();
                }
                let path = self.parse_mod_path()?;
                self.require_token(Exp::Tok(TokenKind::CloseParen))?;
                let kind = ast::VisibilityKind::Restricted {
                    path: Box::new(path),
                    id: ast::DUMMY_NODE_ID,
                    shorthand: !in_path,
                };
                return Ok(ast::Visibility {
                    kind,
                    span: lo.to(self.prev_token.span),
                });
            }
        }
        Ok(ast::Visibility {
            kind: ast::VisibilityKind::Public,
            span: lo,
        })
    }

    /// A path of plain segments, as in attributes and `pub(in ..)`.
    fn parse_mod_path(&mut self) -> PResult<ast::Path> {
        let lo = self.token.span;
        let mut segments = ThinVec::new();
        if self.eat(Exp::Tok(TokenKind::PathSep)) {
            segments.push(ast::PathSegment::path_root(lo.shrink_to_lo()));
        }
        loop {
            match self.token.ident() {
                Some((ident, _)) => {
                    self.bump();
                    segments.push(ast::PathSegment::from_ident(ident));
                }
                None => return Err(self.err("expected a path segment")),
            }
            if !self.eat(Exp::Tok(TokenKind::PathSep)) {
                break;
            }
        }
        Ok(ast::Path {
            span: lo.to(self.prev_token.span),
            segments,
        })
    }

    /// Steps over `#[..]` or `#![..]`; rustfmt only needs to get past it.
    pub(crate) fn parse_attribute(&mut self, _: InnerAttrPolicy) -> PResult<()> {
        if !self.eat(Exp::Tok(TokenKind::Pound)) {
            return Err(self.err("expected `#`"));
        }
        self.eat(Exp::Tok(TokenKind::Bang));
        if self.token.kind != TokenKind::OpenBracket {
            return Err(self.err("expected `[`"));
        }
        self.skip_delimited();
        Ok(())
    }

    /// Steps over a `cfg` predicate: a path and its arguments, delimited or `= expr`.
    pub(crate) fn parse_attr_item(&mut self, _: ForceCollect) -> PResult<()> {
        self.eat(Exp::Kw(kw::Unsafe));
        self.parse_mod_path()?;
        if matches!(
            self.token.kind,
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace
        ) {
            self.skip_delimited();
        } else if self.eat(Exp::Tok(TokenKind::Eq)) {
            self.parse_expr()?;
        }
        Ok(())
    }

    /// The current token is an opening delimiter: moves past its closing one.
    fn skip_delimited(&mut self) {
        let mut depth = 0usize;
        loop {
            if self.token.kind.open_delim().is_some() {
                depth += 1;
            } else if self.token.kind.close_delim().is_some() {
                depth = depth.saturating_sub(1);
            } else if self.token.kind == TokenKind::Eof {
                return;
            }
            self.bump();
            if depth == 0 {
                return;
            }
        }
    }

    /// rustc's `parse_meta_item_inner`: a literal, or a path with `= lit` or `(..)` after it.
    pub(crate) fn parse_meta_item_inner(&mut self) -> PResult<ast::MetaItemInner> {
        if let TokenKind::Literal(lit) = self.token.kind {
            let span = self.token.span;
            self.bump();
            return ast::MetaItemLit::from_token_lit(lit, span)
                .map(ast::MetaItemInner::Lit)
                .map_err(|cause| PErr { span, message: format!("invalid literal: {cause:?}").into() });
        }
        let lo = self.token.span;
        let path = self.parse_mod_path()?;
        let kind = if self.eat(Exp::Tok(TokenKind::Eq)) {
            let TokenKind::Literal(lit) = self.token.kind else {
                return Err(self.err("expected a literal"));
            };
            let span = self.token.span;
            self.bump();
            ast::MetaItemKind::NameValue(
                ast::MetaItemLit::from_token_lit(lit, span)
                    .map_err(|cause| PErr { span, message: format!("invalid literal: {cause:?}").into() })?,
            )
        } else if self.eat(Exp::Tok(TokenKind::OpenParen)) {
            let mut items = ThinVec::new();
            while self.token.kind != TokenKind::CloseParen {
                items.push(self.parse_meta_item_inner()?);
                if !self.eat(Exp::Tok(TokenKind::Comma)) {
                    break;
                }
            }
            self.require_token(Exp::Tok(TokenKind::CloseParen))?;
            ast::MetaItemKind::List(items)
        } else {
            ast::MetaItemKind::Word
        };
        Ok(ast::MetaItemInner::MetaItem(ast::MetaItem {
            unsafety: ast::Safety::Default,
            path,
            kind,
            span: lo.to(self.prev_token.span),
        }))
    }
}

/// The stream's tokens in order, each delimited group as its opening token, contents and
/// closing token.
fn flatten(stream: &TokenStream, out: &mut Vec<Token>) {
    for tt in stream.iter() {
        match tt {
            TokenTree::Token(t, _) => out.push(*t),
            TokenTree::Delimited(dspan, _, delim, inner) => {
                out.push(Token::new(delim.as_open_token_kind(), dspan.open));
                flatten(inner, out);
                out.push(Token::new(delim.as_close_token_kind(), dspan.close));
            }
        }
    }
}

/// Named arguments need a nonempty extension set. SCHEDULE satisfies that
/// check without changing the meaning of calls such as `&uniq(x)`.
fn named_argument_input(input: &parser::Input) -> Result<parser::Input, String> {
    let mut next = parser::Input::with_capacity(input.len());
    for word in input.words().iter().take(input.len()) {
        let from = next.len();
        next.extend_from_words(core::slice::from_ref(word))
            .map_err(|cause| format!("invalid formatter token {from}: {cause:?}"))?;
        // at_ret_effect_bang checks the bang itself. Preserve return-type macros.
        if parser::word_kind(*word) != parser::SyntaxKind::BANG {
            next.mark_extensions(from, parser::Extensions::SCHEDULE);
        }
    }
    Ok(next)
}

/// rust-analyzer's tree of `text` parsed from `entry`, to be walked through [`Parse::root`], or
/// the first error its lexer or parser reports, with its offset in `text`. Its validation pass is
/// not run: what that flags (`self` inside a path, inner attributes on a block in expression
/// position) rustc's parser accepts.
pub(crate) fn parse_ra(
    text: &str,
    edition: syntax::Edition,
    entry: TopEntryPoint,
) -> Result<Parse<ra::Untyped>, (usize, String)> {
    let lexed = LexedStr::new(edition, text);
    if let Some((i, msg)) = lexed.errors().next() {
        return Err((lexed.text_range(i).start, msg.to_owned())); // alloc: the one error, reported
    }
    struct FmtSink<'a> {
        text: &'a str,
        builder: SyntaxTreeBuilder,
        error: Option<(usize, String)>,
        parse_error: bool,
        offset: usize,
        depth: usize,
        saw_root: bool,
    }
    impl parser::TreeSink for FmtSink<'_> {
        fn start_node(&mut self, kind: parser::SyntaxKind) {
            if self.error.is_some() {
                return;
            }
            if self.depth == 0 {
                if self.saw_root {
                    self.error = Some((self.offset, "multiple parser roots".into()));
                    return;
                }
                self.saw_root = true;
            }
            // Even flat postfix and binary chains produce recursively owned ASTs.
            // Bound both lowering and drop before building an over-deep tree.
            // Opaque macro and attribute token trees are already bounded by
            // the lexer and never recursively lowered as expressions.
            if self.depth >= 512 && kind != parser::SyntaxKind::TOKEN_TREE {
                self.error = Some((self.offset, "blaze fmt syntax nesting limit exceeded".into()));
                return;
            }
            if super::lower::unsupported_syntax(kind) {
                self.error = Some((self.offset, format!("unsupported syntax in blaze fmt: {kind:?}")));
                return;
            }
            self.depth += 1;
            self.builder.start_node(kind);
        }
        fn finish_node(&mut self) {
            if self.error.is_none() {
                let Some(depth) = self.depth.checked_sub(1) else {
                    self.error = Some((self.offset, "unmatched parser node exit".into()));
                    return;
                };
                self.depth = depth;
                self.builder.finish_node();
            }
        }
        fn token(&mut self, kind: parser::SyntaxKind, offset: usize, len: usize) {
            if self.error.is_some() {
                return;
            }
            let end = offset.saturating_add(len);
            let Some(text) = self.text.get(offset..end)
                .filter(|_| self.depth != 0 && offset == self.offset)
            else {
                self.error = Some((self.offset, "invalid parser token range".into()));
                return;
            };
            if super::lower::unsupported_syntax(kind)
                || (kind == syntax::SyntaxKind::MUT_KW && text != "mut")
            {
                self.error = Some((offset, format!("unsupported syntax in blaze fmt: {kind:?}")));
                return;
            }
            self.offset = end;
            self.builder.token(kind, text);
        }
        fn lazy(&mut self, kind: parser::SyntaxKind, offset: usize, _len: usize) {
            self.error.get_or_insert_with(|| (offset, format!("a lazy {kind:?} in a full parse")));
        }
        fn error(&mut self, msg: parser::Message, pos: usize) {
            self.parse_error = true;
            self.error.get_or_insert_with(|| (pos, msg.into_owned())); // alloc: the first error, reported
        }
    }
    let input = lexed.to_input(edition);
    let make_sink = || FmtSink {
        text,
        builder: SyntaxTreeBuilder::default(),
        error: None,
        parse_error: false,
        offset: 0,
        depth: 0,
        saw_root: false,
    };
    let mut sink = make_sink();
    let mut complete = entry.parse_into_tree(&input, &lexed, false, &mut sink);
    // Blaze extensions can change the meaning of valid Rust return-type macros.
    // Retry only grammar errors and keep the Rust diagnostic if both parses fail.
    if sink.parse_error && let Some(error) = sink.error.take() {
        let next = named_argument_input(&input).map_err(|cause| (0, cause))?;
        sink = make_sink();
        complete = entry.parse_into_tree(&next, &lexed, false, &mut sink);
        if sink.parse_error {
            return Err(error);
        }
    }
    match sink.error {
        Some(error) => Err(error),
        None if !complete || !sink.saw_root || sink.offset != text.len() || sink.depth != 0 => {
            Err((sink.offset, "incomplete parser output".into()))
        }
        None => Ok(sink.builder.finish_view()),
    }
}
