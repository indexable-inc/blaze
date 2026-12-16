// Follows `src/tools/rustfmt/src/parse/macros/lazy_static.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::ast;
use crate::ast::token;
use crate::ast::tokenstream::TokenStream;
use crate::parse::stream::{FollowedByType, PErr, Parser, exp};
use crate::span::symbol;

use crate::rewrite::RewriteContext;

pub(crate) fn parse_lazy_static(
    context: &RewriteContext<'_>,
    ts: &TokenStream,
) -> Option<Vec<(ast::Visibility, symbol::Ident, Box<ast::Ty>, Box<ast::Expr>)>> {
    let mut result = vec![];
    let mut parser = Parser::new(context.psess, ts);
    while parser.token.kind != token::Eof {
        let vis = parser
            .parse_visibility(FollowedByType::No)
            .map_err(PErr::cancel)
            .ok()?;
        if !parser.eat_keyword(exp!(Static)) || !parser.eat_keyword(exp!(Ref)) {
            return None;
        }
        let id = parser.parse_ident().map_err(PErr::cancel).ok()?;
        // The rewriter prints the identifier via Display, which guesses rawness.
        if context.snippet_provider.span_to_snippet(id.span)? != id.to_string()
            || !parser.eat(exp!(Colon))
        {
            return None;
        }
        let ty = parser.parse_ty().map_err(PErr::cancel).ok()?;
        if !parser.eat(exp!(Eq)) {
            return None;
        }
        let expr = parser.parse_expr().map_err(PErr::cancel).ok()?;
        if !parser.eat(exp!(Semi)) {
            return None;
        }
        result.push((vis, id, ty, expr));
    }

    (!result.is_empty()).then_some(result)
}
