use super::{
    CompletedMarker, PATH_NAME_REF_KINDS, Parser, Sink, TokenSet, delimited, expressions,
    generic_args, items, name_ref_mod_path, opt_ret_type, types,
};
use crate::SyntaxKind::{
    AS_KW, COLON, COLON2, COMMA, CRATE_KW, DOT, DOT2, EQ, GENERIC_ARG_LIST, IDENT, L_ANGLE, L_CURLY,
    L_PAREN, PARENTHESIZED_ARG_LIST, PATH, PATH_SEGMENT, POUND, RETURN_TYPE_SYNTAX, R_ANGLE,
    R_BRACK, R_PAREN, SELF_KW, SELF_TYPE_KW, STAR, SUPER_KW, TYPE_ANCHOR,
};

pub(super) const PATH_FIRST: TokenSet =
    TokenSet::new(&[IDENT, SELF_KW, SUPER_KW, CRATE_KW, SELF_TYPE_KW, COLON, L_ANGLE]);

pub(super) fn is_path_start<S: Sink>(p: &Parser<'_, S>) -> bool {
    is_use_path_start(p) || p.at(L_ANGLE) || p.at(SELF_TYPE_KW)
}

pub(super) fn is_use_path_start<S: Sink>(p: &Parser<'_, S>) -> bool {
    let kind = p.current();
    matches!(kind, IDENT | SELF_KW | SUPER_KW | CRATE_KW) || (kind == COLON && p.at(COLON2))
}

pub(super) fn use_path<S: Sink>(p: &mut Parser<'_, S>) {
    path(p, Mode::Use);
}

pub(super) fn vis_path<S: Sink>(p: &mut Parser<'_, S>) {
    path(p, Mode::Vis);
}

pub(super) fn attr_path<S: Sink>(p: &mut Parser<'_, S>) {
    path(p, Mode::Attr);
}

pub(crate) fn type_path<S: Sink>(p: &mut Parser<'_, S>) {
    path(p, Mode::Type);
}

pub(super) fn expr_path<S: Sink>(p: &mut Parser<'_, S>) {
    path(p, Mode::Expr);
}

pub(crate) fn type_path_for_qualifier<S: Sink>(
    p: &mut Parser<'_, S>,
    qual: CompletedMarker,
) -> CompletedMarker {
    path_for_qualifier(p, Mode::Type, qual)
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Mode {
    Use,
    Attr,
    Type,
    Expr,
    Vis,
}

fn path<S: Sink>(p: &mut Parser<'_, S>, mode: Mode) -> Option<CompletedMarker> {
    let path = p.start();
    if path_segment(p, mode, true).is_none() {
        path.abandon(p);
        return None;
    }
    let qual = path.complete(p, PATH);
    Some(path_for_qualifier(p, mode, qual))
}

fn path_for_qualifier<S: Sink>(
    p: &mut Parser<'_, S>,
    mode: Mode,
    mut qual: CompletedMarker,
) -> CompletedMarker {
    loop {
        if p.at(COLON2) && !(mode == Mode::Use && matches!(p.nth(2), STAR | L_CURLY)) {
            let path = qual.precede(p);
            p.bump(COLON2);
            path_segment(p, mode, false);
            let path = path.complete(p, PATH);
            qual = path;
        } else if mode == Mode::Type
            && p.blaze_comptime_enabled()
            && p.at(DOT)
            && !p.at(DOT2)
            && p.nth_at(1, IDENT)
        {
            // Blaze comptime field-type projection in type position (`f.ty`, `Option<f.ty>`),
            // strictly gated on Blaze editions / extensions.
            let path = qual.precede(p);
            p.bump(DOT);
            path_segment(p, mode, false);
            let path = path.complete(p, PATH);
            qual = path;
        } else {
            return qual;
        }
    }
}

const EXPR_PATH_SEGMENT_RECOVERY_SET: TokenSet =
    expressions::EXPR_RECOVERY_SET.union(items::ITEM_RECOVERY_SET);
const TYPE_PATH_SEGMENT_RECOVERY_SET: TokenSet = types::TYPE_RECOVERY_SET;

fn path_segment<S: Sink>(p: &mut Parser<'_, S>, mode: Mode, first: bool) -> Option<CompletedMarker> {
    let m = p.start();
    // test qual_paths
    // type X = <A as B>::Output;
    // fn foo() { <usize as Default>::default(); }
    if first && p.at(L_ANGLE) {
        let m = p.start();
        p.bump(L_ANGLE);
        // test_err angled_path_without_qual
        // type X = <()>;
        // type Y = <A as B>;
        p.without_cast_type(|p| {
            types::type_(p);
            if p.eat(AS_KW) {
                if is_use_path_start(p) {
                    types::path_type_bounds(p, true);
                } else {
                    p.error("expected a trait");
                }
            }
        });
        p.expect_token(R_ANGLE);
        m.complete(p, TYPE_ANCHOR);
        if !p.at(COLON2) {
            p.error("expected `::`");
        }
    } else {
        let mut empty = if first { !p.eat(COLON2) } else { true };
        if p.at_ts(PATH_NAME_REF_KINDS) {
            // test crate_path
            // use crate::foo;
            name_ref_mod_path(p);
            opt_path_args(p, mode);
        } else {
            let recover_set = match mode {
                Mode::Use => items::ITEM_RECOVERY_SET,
                Mode::Attr => {
                    items::ITEM_RECOVERY_SET.union(TokenSet::new(&[R_BRACK, EQ, POUND]))
                }
                Mode::Vis => items::ITEM_RECOVERY_SET.union(TokenSet::new(&[R_PAREN])),
                Mode::Type => TYPE_PATH_SEGMENT_RECOVERY_SET,
                Mode::Expr => EXPR_PATH_SEGMENT_RECOVERY_SET,
            };
            empty &= p.err_recover(
                "expected identifier, `self`, `super`, `crate`, or `Self`",
                recover_set,
            );
            if empty {
                // test_err empty_segment
                // use crate::;
                m.abandon(p);
                return None;
            }
        }
    }
    Some(m.complete(p, PATH_SEGMENT))
}

pub(crate) fn opt_path_type_args<S: Sink>(p: &mut Parser<'_, S>) {
    // test typepathfn_with_coloncolon
    // type F = Start::(Middle) -> (Middle)::End;
    // type GenericArg = S<Start(Middle)::End>;
    let m;
    if p.at(COLON2) && matches!(p.nth(2), L_ANGLE | L_PAREN) {
        m = p.start();
        p.bump(COLON2);
    } else if (p.current() == L_ANGLE && p.nth(1) != EQ) || p.current() == L_PAREN {
        m = p.start();
    } else {
        return;
    }
    let current = p.current();
    if current == L_ANGLE {
        // test_err generic_arg_list_recover
        // type T = T<0, ,T>;
        // type T = T::<0, ,T>;
        p.with_unions(true, |p| {
            delimited(
                p,
                L_ANGLE,
                R_ANGLE,
                COMMA,
                || "expected generic argument".into(),
                generic_args::GENERIC_ARG_FIRST,
                generic_args::generic_arg,
            )
        });
        m.complete(p, GENERIC_ARG_LIST);
    } else if p.nth_at(1, DOT2) {
        // test return_type_syntax_in_path
        // fn foo<T>()
        // where
        //     T::method(..): Send,
        //     method(..): Send,
        //     method::(..): Send,
        // {}
        p.bump(L_PAREN);
        p.bump(DOT2);
        p.expect_token(R_PAREN);
        m.complete(p, RETURN_TYPE_SYNTAX);
    } else {
        // test path_fn_trait_args
        // type F = Box<Fn(i32) -> ()>;
        // type F = Box<::Fn(i32) -> ()>;
        // type F = Box<Fn::(i32) -> ()>;
        // type F = Box<::Fn::(i32) -> ()>;
        p.with_unions(true, |p| {
            delimited(
                p,
                L_PAREN,
                R_PAREN,
                COMMA,
                || "expected type".into(),
                types::TYPE_FIRST,
                |p| {
                    let progress =
                        types::TYPE_FIRST.contains(p.current()) || types::at_record_type(p);
                    generic_args::type_arg(p);
                    progress
                },
            )
        });
        m.complete(p, PARENTHESIZED_ARG_LIST);
        opt_ret_type(p);
        types::opt_slash_effect_row(p);
    }
}

fn opt_path_args<S: Sink>(p: &mut Parser<'_, S>, mode: Mode) {
    match mode {
        Mode::Use | Mode::Attr | Mode::Vis => {}
        Mode::Type => opt_path_type_args(p),
        Mode::Expr => generic_args::opt_generic_arg_list_expr(p),
    }
}
