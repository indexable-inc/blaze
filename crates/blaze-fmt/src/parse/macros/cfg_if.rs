// Follows `src/tools/rustfmt/src/parse/macros/cfg_if.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use core::panic::AssertUnwindSafe;
use std::panic::catch_unwind;

use crate::ast;
use crate::ast::token::TokenKind;
use crate::parse::stream::{Exp, InnerAttrPolicy, Parser};
use crate::span::symbol::kw;

use crate::parse::session::ParseSess;

pub(crate) fn parse_cfg_if<'a>(
    psess: &'a ParseSess,
    mac: &'a ast::MacCall,
) -> Result<Vec<ast::Item>, String> {
    catch_unwind(AssertUnwindSafe(|| parse_cfg_if_inner(psess, mac)))
        .map_err(|payload| super::cfg_parse_failure("cfg_if!", payload))?
        .map_err(String::from)
}

fn parse_cfg_if_inner<'a>(
    psess: &'a ParseSess,
    mac: &'a ast::MacCall,
) -> Result<Vec<ast::Item>, &'static str> {
    let mut parser = Parser::new(psess, &mac.args.tokens);

    let mut items = vec![];
    let mut process_if_cfg = true;

    while parser.token.kind != TokenKind::Eof {
        if process_if_cfg {
            if !parser.eat_keyword(Exp::Kw(kw::If)) {
                return Err("Expected `if`");
            }

            if !matches!(parser.token.kind, TokenKind::Pound) {
                return Err("Failed to parse attributes");
            }

            // Inner attributes are not actually syntactically permitted here, but we don't
            // care about inner vs outer attributes in this position. Our purpose with this
            // special case parsing of cfg_if macros is to ensure we can correctly resolve
            // imported modules that may have a custom `path` defined.
            //
            // As such, we just need to advance the parser past the attribute and up to
            // to the opening brace.
            // See also https://github.com/rust-lang/rust/pull/79433
            parser
                .parse_attribute(InnerAttrPolicy::Permitted)
                .map_err(|e| {
                    e.cancel();
                    "Failed to parse attributes"
                })?;
        }

        super::parse_cfg_block(&mut parser, &mut items, super::CfgMacro::If)?;
        if parser.eat(Exp::Tok(TokenKind::Eof)) {
            break;
        }

        if !process_if_cfg {
            return Err("Unexpected tokens after the final branch");
        }
        if !parser.eat_keyword(Exp::Kw(kw::Else)) {
            return Err("Expected `else`");
        }
        if parser.token.kind == TokenKind::Eof {
            return Err("Expected a branch after `else`");
        }

        process_if_cfg = parser.token.is_keyword(kw::If);
    }

    Ok(items)
}
