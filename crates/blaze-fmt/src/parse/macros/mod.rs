// Follows `src/tools/rustfmt/src/parse/macros/mod.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::ast;
use crate::ast::token::{Delimiter, NonterminalKind, NtExprKind::*, NtPatKind::*, TokenKind};
use crate::ast::tokenstream::TokenStream;
use crate::parse::stream::{AllowConstBlockItems, ForceCollect, Parser, exp};
use crate::span::symbol;

use crate::macros::MacroArg;
use crate::rewrite::RewriteContext;

pub(crate) mod cfg_if;
pub(crate) mod cfg_select;
pub(crate) mod lazy_static;

#[derive(Clone, Copy)]
enum CfgMacro {
    If,
    Select,
}

/// Collect module declarations in one cfg_if! or cfg_select! branch.
fn parse_cfg_block(
    parser: &mut Parser<'_>,
    items: &mut Vec<ast::Item>,
    kind: CfgMacro,
) -> Result<(), &'static str> {
    if !parser.eat(exp!(OpenBrace)) {
        return Err("Expected an opening brace");
    }
    let mode = match kind {
        CfgMacro::If => AllowConstBlockItems::Yes,
        CfgMacro::Select => AllowConstBlockItems::DoesNotMatter,
    };
    while parser.token != TokenKind::CloseBrace && parser.token.kind != TokenKind::Eof {
        match parser.parse_item(ForceCollect::No, mode) {
            Ok(Some(item)) => {
                if matches!(item.kind, ast::ItemKind::Mod(..)) {
                    items.push(*item);
                }
            }
            Ok(None) if matches!(kind, CfgMacro::Select) => parser.bump(),
            Ok(None) => continue,
            Err(err) => {
                err.cancel();
                return Err(match kind {
                    CfgMacro::If => {
                        "Expected item inside cfg_if block, but failed to parse it as an item"
                    }
                    CfgMacro::Select => {
                        "Expected item inside cfg_select block, but failed to parse it as an item"
                    }
                });
            }
        }
    }
    if !parser.eat(exp!(CloseBrace)) {
        return Err("Expected a closing brace");
    }
    Ok(())
}

fn parse_macro_arg(parser: &mut Parser<'_>) -> Option<MacroArg> {
    macro_rules! parse_macro_arg {
        ($nt_kind:expr, $method:ident($($arg:expr),*), $value:ident => $wrap:expr) => {
            if Parser::nonterminal_may_begin_with($nt_kind, &parser.token)
                || matches!(parser.token.kind, TokenKind::DocComment(..))
            {
                let mut trial = (*parser).clone();
                match trial.$method($($arg),*) {
                    Ok($value) => {
                        *parser = trial;
                        return Some($wrap);
                    }
                    Err(e) => e.cancel(),
                }
            }
        };
    }

    parse_macro_arg!(NonterminalKind::Expr(Expr), parse_expr(), x => MacroArg::Expr(x));
    parse_macro_arg!(NonterminalKind::Ty, parse_ty(), x => MacroArg::Ty(x));
    parse_macro_arg!(
        NonterminalKind::Pat(PatParam { inferred: false }),
        parse_pat_no_top_alt(None, None),
        x => MacroArg::Pat(Box::new(x))
    );
    parse_macro_arg!(
        NonterminalKind::Item,
        parse_item(ForceCollect::No, AllowConstBlockItems::Yes),
        x => MacroArg::Item(x?)
    );

    None
}

pub(crate) struct ParsedMacroArgs {
    pub(crate) vec_with_semi: bool,
    pub(crate) trailing_comma: bool,
    pub(crate) args: Vec<MacroArg>,
}

fn check_keyword<'a, 'b: 'a>(parser: &'a mut Parser<'b>) -> Option<MacroArg> {
    if parser.token.is_reserved_ident()
        && parser.look_ahead(1, |t| *t == TokenKind::Eof || *t == TokenKind::Comma)
    {
        let keyword = parser.token.ident().unwrap().0.name;
        parser.bump();
        Some(MacroArg::Keyword(
            symbol::Ident::with_dummy_span(keyword),
            parser.prev_token.span,
        ))
    } else {
        None
    }
}

pub(crate) fn parse_macro_args(
    context: &RewriteContext<'_>,
    tokens: &TokenStream,
    style: Delimiter,
    forced_bracket: bool,
) -> Option<ParsedMacroArgs> {
    let mut parser = Parser::new(context.psess, tokens);
    let mut args = Vec::new();
    let mut vec_with_semi = false;
    let mut trailing_comma = false;

    if Delimiter::Brace != style {
        loop {
            args.push(check_keyword(&mut parser).or_else(|| parse_macro_arg(&mut parser))?);

            match parser.token.kind {
                TokenKind::Eof => break,
                TokenKind::Comma => (),
                TokenKind::Semi => {
                    // Try to parse `vec![expr; expr]`
                    if !forced_bracket {
                        return None;
                    }
                    parser.bump();
                    if parser.token.kind == TokenKind::Eof {
                        return None;
                    }
                    args.push(parse_macro_arg(&mut parser)?);
                    parser.bump();
                    if parser.token != TokenKind::Eof || args.len() != 2 {
                        return None;
                    }
                    vec_with_semi = true;
                    break;
                }
                _ if args.last().map_or(false, MacroArg::is_item) => continue,
                _ => return None,
            }

            parser.bump();

            if parser.token == TokenKind::Eof {
                trailing_comma = true;
                break;
            }
        }
    }

    Some(ParsedMacroArgs {
        vec_with_semi,
        trailing_comma,
        args,
    })
}

pub(crate) fn parse_expr(
    context: &RewriteContext<'_>,
    tokens: &TokenStream,
) -> Option<Box<ast::Expr>> {
    let mut parser = Parser::new(context.psess, tokens);
    parser.parse_expr().ok()
}
