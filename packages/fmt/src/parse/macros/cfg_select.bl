// Follows `src/tools/rustfmt/src/parse/macros/cfg_select.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

//! See [`cfg_select!` reference](
//! https://doc.rust-lang.org/nightly/reference/conditional-compilation.html#the-cfg_select-macro
//! ) for grammar.

use core::panic::AssertUnwindSafe;
use std::panic::catch_unwind;

use crate::ast;
use crate::ast::token;
use crate::ast::token::{Token, TokenKind};
use crate::ast::tokenstream::TokenStream;
use crate::parse::stream::{Exp, ForceCollect, Parser};
use crate::span::{Span, kw};
use blaze_trace::debug;

use crate::comment::contains_comment;
use crate::expr::is_unsafe_block;
use crate::parse::session::ParseSess;
use crate::rewrite::RewriteContext;
use crate::spanned::Spanned;

pub(crate) fn parse_items_from_cfg_select<'a>(
    psess: &'a ParseSess,
    mac: &'a ast::MacCall,
) -> Result<Vec<ast::Item>, String> {
    catch_unwind(AssertUnwindSafe(|| {
        parse_items_from_cfg_select_inner(psess, mac)
    }))
    .map_err(|payload| super::cfg_parse_failure("cfg_select!", payload))?
    .map_err(String::from)
}

fn parse_items_from_cfg_select_inner<'a>(
    psess: &'a ParseSess,
    mac: &'a ast::MacCall,
) -> Result<Vec<ast::Item>, &'static str> {
    let mut parser = Parser::new(psess, &mac.args.tokens);

    if parser.token == TokenKind::OpenBrace {
        return Err("Expression position cfg_select! not yet supported");
    }

    let mut items = vec![];

    while parser.token.kind != TokenKind::Eof {
        if !parser.eat_keyword(Exp::Kw(kw::Underscore)) {
            parser.parse_attr_item(ForceCollect::No).map_err(|e| {
                e.cancel();
                "Failed to parse attr item"
            })?;
        }

        if !parser.eat(Exp::Tok(TokenKind::FatArrow)) {
            return Err("Expected a fat arrow");
        }

        super::parse_cfg_block(&mut parser, &mut items, super::CfgMacro::Select)?;
        parser.eat(Exp::Tok(TokenKind::Comma));
        if parser.eat(Exp::Tok(TokenKind::Eof)) {
            break;
        }
    }

    Ok(items)
}

/// LHS predicate of a `cfg_select!` arm.
pub(crate) enum CfgSelectFormatPredicate {
    /// Example: the `unix` in `unix => {}`. Notably, outer or inner attributes are not permitted.
    Cfg(ast::MetaItemInner),
    /// `_` in `_ => {}`.
    Wildcard(Span),
}

impl Spanned for CfgSelectFormatPredicate {
    fn span(&self) -> crate::span::Span {
        match self {
            Self::Cfg(meta_item_inner) => meta_item_inner.span(),
            Self::Wildcard(span) => *span,
        }
    }
}

/// Each `$predicate => $production` arm in `cfg_select!`.
pub(crate) struct CfgSelectArm {
    /// The `$predicate` part.
    pub(crate) predicate: CfgSelectFormatPredicate,
    /// Span of `=>`.
    pub(crate) arrow: Token,
    /// The RHS `$production` expression.
    pub(crate) expr: Box<ast::Expr>,
    /// `cfg_select!` arms `$production`s can be optionally `,` terminated, like `match` arms.
    /// The `,` is not needed when `$production` is itself braced `{}`.
    pub(crate) trailing_comma: Option<Span>,
}

impl PartialEq for &CfgSelectArm {
    fn eq(&self, other: &Self) -> bool {
        // consider the arms equal if they have the same span
        self.span() == other.span()
    }
}

impl Spanned for CfgSelectArm {
    fn span(&self) -> Span {
        self.predicate
            .span()
            .with_hi(if let Some(comma) = self.trailing_comma {
                comma.hi()
            } else {
                self.expr.span.hi()
            })
    }
}

impl core::fmt::Debug for CfgSelectArm {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match &self.predicate {
            CfgSelectFormatPredicate::Cfg(cfg_entry) => cfg_entry.fmt(f)?,
            CfgSelectFormatPredicate::Wildcard(t) => t.fmt(f)?,
        };
        write!(f, "=> {:?}", self.expr)
    }
}

impl CfgSelectArm {
    /// Is the cfg_select! arm written with two consecutive blocks.
    /// For example `$predicate => {{}}`. If so, extract the inner block.
    /// rustfmt will preserve the double block syntax.
    pub(crate) fn double_block_inner(&self, context: &RewriteContext<'_>) -> Option<&ast::Expr> {
        // In order to see if we can reach in and grab the inner block we'll
        // check the following properties of the outer block:
        // 1. It has a single statement that's also a block
        // 2. It doesn't have a label
        // 3. It isn't an unsafe block
        // 4. It doesn't have any attributes
        let ast::ExprKind::Block(b, None) = &self.expr.kind else {
            return None;
        };
        if b.stmts.len() != 1 || is_unsafe_block(b) || !self.expr.attrs.is_empty() {
            return None;
        }
        let ast::StmtKind::Expr(e) = &b.stmts.first()?.kind else {
            return None;
        };
        if !matches!(e.kind, ast::ExprKind::Block(..)) {
            return None;
        }
        let pre = b.span.shrink_to_lo().between(e.span());
        let post = e.span().shrink_to_hi().between(b.span.shrink_to_hi());
        if contains_comment(context.snippet_provider.span_to_snippet(pre)?)
            || contains_comment(context.snippet_provider.span_to_snippet(post)?)
        {
            return None;
        }
        Some(e)
    }
}

// FIXME(ytmimi) would be nice if rustfmt didn't need to implement parsing logic on its own
// and could instead just call rustc_attr_parsing::parse_cfg_select, but this is fine for now.
pub(crate) fn parse_cfg_select_arms(
    psess: &ParseSess,
    ts: &TokenStream,
) -> Option<Vec<CfgSelectArm>> {
    let result = catch_unwind(AssertUnwindSafe(|| parse_cfg_select_arms_inner(psess, ts)));
    match result {
        Ok(arms) => arms,
        Err(payload) => {
            debug!("{}", super::cfg_parse_failure("cfg_select! arms", payload));
            None
        }
    }
}

fn parse_cfg_select_arms_inner(psess: &ParseSess, ts: &TokenStream) -> Option<Vec<CfgSelectArm>> {
    let mut cfg_select_predicates = vec![];
    let mut parser = Parser::new(psess, ts);

    while parser.token != token::Eof {
        let predicate = if parser.eat_keyword(Exp::Kw(kw::Underscore)) {
            CfgSelectFormatPredicate::Wildcard(parser.prev_token.span)
        } else {
            let Ok(meta_item) = parser.parse_meta_item_inner().map_err(|e| e.cancel()) else {
                debug!("Failed to parse cfg entry in cfg_select! predicate");
                return None;
            };

            CfgSelectFormatPredicate::Cfg(meta_item)
        };

        if let Err(e) = parser.require_token(Exp::Tok(TokenKind::FatArrow)) {
            e.cancel();
            debug!("Expected to find a `=>` after cfg_select! predicate.");
            return None;
        };

        let arrow = parser.prev_token;

        let Ok(expr) = parser.parse_expr().map_err(|e| e.cancel()) else {
            debug!("Couldn't parse cfg_select! arm body after `=>`.");
            return None;
        };

        let braced = parser.prev_token.kind == TokenKind::CloseBrace;
        let trailing_comma = if parser.eat(Exp::Tok(TokenKind::Comma)) {
            Some(parser.prev_token.span)
        } else if !braced && parser.token.kind != TokenKind::Eof {
            return None;
        } else {
            None
        };

        let arm = CfgSelectArm {
            predicate,
            arrow,
            expr,
            trailing_comma,
        };

        // The double-block rewrite emits only the predicate and body, and
        // reconstructs the arrow and comma. Keep comments in these gaps.
        let file = psess.span_to_file_contents(arm.arrow.span);
        let gap = arm.predicate.span().between(arm.expr.span());
        if !matches!(file.snippet(gap), Ok(text) if !contains_comment(text)) {
            return None;
        }
        if let Some(comma) = arm.trailing_comma {
            let gap = arm.expr.span().between(comma);
            if !matches!(file.snippet(gap), Ok(text) if !contains_comment(text)) {
                return None;
            }
        }
        cfg_select_predicates.push(arm);
    }
    Some(cfg_select_predicates)
}
