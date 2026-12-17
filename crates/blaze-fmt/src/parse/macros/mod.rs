// Follows `src/tools/rustfmt/src/parse/macros/mod.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::ast;
use crate::ast::token::{Delimiter, NonterminalKind, NtExprKind::Expr, NtPatKind::PatParam, TokenKind};
use crate::ast::tokenstream::TokenStream;
use crate::parse::stream::{Exp, AllowConstBlockItems, ForceCollect, Parser};
use crate::span::{BytePos, Pos, symbol};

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

fn cfg_parse_failure(name: &str, payload: Box<dyn core::any::Any + Send>) -> String {
    let reason = payload.downcast_ref::<String>().map(String::as_str)
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("non-string panic payload");
    format!("failed to parse {name}: {reason}")
}

/// Collect module declarations in one cfg_if! or cfg_select! branch.
fn parse_cfg_block(
    parser: &mut Parser<'_>,
    items: &mut Vec<ast::Item>,
    kind: CfgMacro,
) -> Result<(), &'static str> {
    if !parser.eat(Exp::Tok(TokenKind::OpenBrace)) {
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
            Ok(None) => return Err("Expected an item before the closing brace"),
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
    if !parser.eat(Exp::Tok(TokenKind::CloseBrace)) {
        return Err("Expected a closing brace");
    }
    Ok(())
}

fn parse_macro_arg(parser: &mut Parser<'_>) -> Option<MacroArg> {
    fn attempt<'a, T>(
        parser: &mut Parser<'a>,
        kind: NonterminalKind,
        parse: impl FnOnce(&mut Parser<'a>) -> crate::parse::stream::PResult<T>,
    ) -> Option<T> {
        if !Parser::nonterminal_may_begin_with(kind, &parser.token)
            && !matches!(parser.token.kind, TokenKind::DocComment(..))
        {
            return None;
        }
        let mut trial = (*parser).clone();
        match parse(&mut trial) {
            Ok(value) => {
                *parser = trial;
                Some(value)
            }
            Err(err) => {
                err.cancel();
                None
            }
        }
    }

    if let Some(expr) = attempt(parser, NonterminalKind::Expr(Expr), Parser::parse_expr) {
        return Some(MacroArg::Expr(expr));
    }
    if let Some(ty) = attempt(parser, NonterminalKind::Ty, Parser::parse_ty) {
        return Some(MacroArg::Ty(ty));
    }
    let pat = NonterminalKind::Pat(PatParam { inferred: false });
    if let Some(pat) = attempt(parser, pat, |p| p.parse_pat_no_top_alt(None, None)) {
        return Some(MacroArg::Pat(Box::new(pat)));
    }
    attempt(parser, NonterminalKind::Item, |p| {
        p.parse_item(ForceCollect::No, AllowConstBlockItems::Yes)
    })?.map(MacroArg::Item)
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
        let (ident, ast::token::IdentKind::Normal) = parser.token.ident()? else {
            return None;
        };
        parser.bump();
        Some(MacroArg::Keyword(
            symbol::Ident::with_dummy_span(ident.name),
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

            if parser.token.kind == TokenKind::Eof {
                break;
            }
            if parser.eat(Exp::Tok(TokenKind::Semi)) {
                if !forced_bracket || !matches!(args.as_slice(), [MacroArg::Expr(_)]) {
                    return None;
                }
                let count = parser.parse_expr().map_err(|e| e.cancel()).ok()?;
                if parser.token.kind != TokenKind::Eof {
                    return None;
                }
                args.push(MacroArg::Expr(count));
                vec_with_semi = true;
                break;
            }
            if args.last().is_some_and(MacroArg::is_item) {
                // The item visitor emits no separators.
                if parser.token.kind == TokenKind::Comma {
                    return None;
                }
                continue;
            }
            if !parser.eat(Exp::Tok(TokenKind::Comma)) {
                return None;
            }

            if parser.token == TokenKind::Eof {
                trailing_comma = true;
                break;
            }
        }
    }

    if vec_with_semi || args.iter().any(MacroArg::is_item) {
        if !vec_with_semi && !args.iter().all(MacroArg::is_item) {
            return None;
        }
        check_macro_trivia(context, tokens, vec_with_semi)?;
    }
    Some(ParsedMacroArgs {
        vec_with_semi,
        trailing_comma,
        args,
    })
}

/// These rewrites rebuild the invocation without copying its surrounding
/// trivia. The token stream excludes comments, including at either edge.
fn check_macro_trivia(
    context: &RewriteContext<'_>,
    tokens: &TokenStream,
    check_body: bool,
) -> Option<()> {
    fn before_gap(text: &str) -> Option<&str> {
        let before = text.trim_end();
        // A line comment can end in a fake opener or bang.
        if text.get(before.len()..)?.contains('\n') && before.rsplit('\n').next()?.contains("//") {
            return None;
        }
        Some(before)
    }
    let first = tokens.get(0)?.span();
    let last = tokens.get(tokens.len() - 1)?.span();
    let file = context.psess.span_to_file_contents(first);
    let src = file.src.as_ref()?;
    let lo = BytePos(first.lo().0.checked_sub(file.start_pos.0)?).to_usize();
    let hi = BytePos(last.hi().0.checked_sub(file.start_pos.0)?).to_usize();
    let before = before_gap(src.get(..lo)?)?;
    let after = src.get(hi..)?.trim_start();
    if !before.ends_with(['(', '[', '{']) || !after.starts_with([')', ']', '}']) {
        return None;
    }
    let bang = before_gap(before.get(..before.len() - 1)?)?;
    let name = before_gap(bang.strip_suffix('!')?)?;
    // The item visitor copies trivia between items and formats doc attributes.
    if name.ends_with('/') || (check_body && crate::comment::contains_comment(src.get(lo..hi)?)) {
        return None;
    }
    Some(())
}

pub(crate) fn parse_expr(
    context: &RewriteContext<'_>,
    tokens: &TokenStream,
) -> Option<Box<ast::Expr>> {
    check_macro_trivia(context, tokens, true)?;
    let mut parser = Parser::new(context.psess, tokens);
    let expr = parser.parse_expr().map_err(|e| e.cancel()).ok()?;
    // try!(expr,) is valid, but converting just a prefix would erase tokens.
    parser.eat(Exp::Tok(TokenKind::Comma));
    if parser.token.kind != TokenKind::Eof {
        return None;
    }
    Some(expr)
}
