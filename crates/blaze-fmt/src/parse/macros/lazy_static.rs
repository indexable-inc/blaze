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
        // Parse a `lazy_static!` item.
        // FIXME: These `eat_*` calls should be required to avoid
        // silently formatting malformed lazy-statics.
        let vis = parser
            .parse_visibility(FollowedByType::No)
            .map_err(PErr::cancel)
            .ok()?;
        let _ = parser.eat_keyword(exp!(Static));
        let _ = parser.eat_keyword(exp!(Ref));
        let id = parser.parse_ident().map_err(PErr::cancel).ok()?;
        let _ = parser.eat(exp!(Colon));
        let ty = parser.parse_ty().map_err(PErr::cancel).ok()?;
        let _ = parser.eat(exp!(Eq));
        let expr = parser.parse_expr().map_err(PErr::cancel).ok()?;
        let _ = parser.eat(exp!(Semi));
        result.push((vis, id, ty, expr));
    }

    Some(result)
}
