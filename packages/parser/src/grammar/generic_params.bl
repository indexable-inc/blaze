use crate::grammar::attributes::OUTER_ATTR_FIRST;

use super::{
    CompletedMarker, Marker, Parser, Sink, TokenSet, attributes, delimited, depth_limit_error,
    expressions, generic_args, items, lifetime, name, name_ref_or_upper_self, paths, types, verify,
};
use crate::SyntaxKind::{
    ASYNC_KW, BANG, BY_KW, COLON, COMMA, COMPTIME_KW, CONST_KW, CONST_PARAM, EQ, ERROR, FOR_KW,
    GENERIC_PARAM_LIST, IDENT, IMPL_KW, IN_KW, LIFETIME_IDENT, LIFETIME_PARAM, L_ANGLE, L_BRACK, L_CURLY,
    L_PAREN, PLUS, QUESTION, R_ANGLE, R_BRACK, R_PAREN, SELF_TYPE_KW, SEMICOLON, SLASH, TILDE,
    TYPE_BOUND, TYPE_BOUND_LIST, TYPE_KW, TYPE_PARAM, USE_BOUND_GENERIC_ARGS, USE_KW, WHERE_CLAUSE,
    WHERE_KW, WHERE_PRED,
};

pub(super) fn opt_generic_param_list<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at(L_ANGLE) {
        generic_param_list(p);
    }
}

// test generic_param_list
// fn f<T: Clone>() {}

// test_err generic_param_list_recover
// fn f<T: Clone,, U:, V>() {}
pub(super) fn generic_param_list<S: Sink>(p: &mut Parser<'_, S>) {
    if p.with_depth(generic_param_list_here).is_none() {
        depth_limit_error(p);
    }
}

fn generic_param_list_here<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_ANGLE));
    let m = p.start();
    delimited(
        p,
        L_ANGLE,
        R_ANGLE,
        COMMA,
        || "expected generic parameter".into(),
        GENERIC_PARAM_FIRST.union(OUTER_ATTR_FIRST),
        |p| {
            // test generic_param_attribute
            // fn foo<#[lt_attr] 'a, #[t_attr] T>() {}
            let m = p.start();
            attributes::outer_attrs(p);
            generic_param(p, m)
        },
    );

    m.complete(p, GENERIC_PARAM_LIST);
}

const GENERIC_PARAM_FIRST: TokenSet = TokenSet::new(&[IDENT, IN_KW, LIFETIME_IDENT, CONST_KW]);

pub(super) fn comptime_param<S: Sink>(p: &Parser<'_, S>, at: usize) -> bool {
    p.blaze_enabled_at(at) && p.nth(at) == IDENT && p.nth_at_contextual_kw(at, COMPTIME_KW)
        && p.nth(at + 1) == IDENT && p.nth(at + 2) == COLON
}

pub(super) fn variance<S: Sink>(p: &Parser<'_, S>, at: usize) -> bool {
    p.blaze_enabled_at(at) && matches!(p.nth(at), IN_KW | IDENT) && p.nth(at + 1) == IDENT
}

fn generic_param<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> bool {
    if p.at(LIFETIME_IDENT) {
        lifetime_param(p, m);
    } else if p.at(CONST_KW) || comptime_param(p, 0) {
        const_param(p, m);
    } else if p.at(IDENT) || variance(p, 0) {
        type_param(p, m);
    } else {
        m.abandon(p);
        p.err_and_bump("expected generic parameter");
        return false;
    }
    true
}

// test lifetime_param
// fn f<'a: 'b>() {}
fn lifetime_param<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at(LIFETIME_IDENT));
    lifetime(p);
    if p.eat(COLON) {
        lifetime_bounds(p);
    }
    m.complete(p, LIFETIME_PARAM);
}

// test type_param
// fn f<T: Clone>() {}
fn type_param<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    if variance(p, 0) {
        p.bump_any();
    }
    name(p);
    if p.at(COLON) {
        bounds(p);
    }
    if p.at(EQ) {
        // test type_param_default
        // struct S<T = i32>;
        p.bump(EQ);
        types::type_(p);
    }
    m.complete(p, TYPE_PARAM);
}

// test const_param
// struct S<const N: u32>;
fn const_param<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    if !p.eat(CONST_KW) {
        p.bump_remap(COMPTIME_KW);
    }
    name(p);
    if p.at(COLON) {
        types::ascription(p);
    } else {
        p.error("missing type for const parameter");
    }

    if p.eat(EQ) {
        // test const_param_default_literal
        // struct A<const N: i32 = -1>;

        // test const_param_default_expression
        // struct A<const N: i32 = { 1 }>;

        // test const_param_default_path
        // struct A<const N: i32 = i32::MAX>;
        generic_args::const_arg(p);
    }

    m.complete(p, CONST_PARAM);
}

fn lifetime_bounds<S: Sink>(p: &mut Parser<'_, S>) {
    let marker = p.start();
    while {
        if !matches!(p.current(), LIFETIME_IDENT | R_ANGLE | COMMA) {
            p.error("expected lifetime");
        }

        type_bound(p)
    } {
        if !p.eat(PLUS) {
            break;
        }
    }
    marker.complete(p, TYPE_BOUND_LIST);
}

// test type_param_bounds
// struct S<T: 'a + ?Sized + (Copy) + [const] Drop>;
pub(super) fn bounds<S: Sink>(p: &mut Parser<'_, S>) {
    p.expect_token(COLON);
    bounds_without_colon(p);
}

pub(super) fn bounds_without_colon<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    bounds_without_colon_m(p, m);
}

pub(super) fn bounds_without_colon_m<S: Sink>(p: &mut Parser<'_, S>, marker: Marker) -> CompletedMarker {
    while type_bound(p) {
        if !p.eat(PLUS) {
            break;
        }
    }
    marker.complete(p, TYPE_BOUND_LIST)
}

fn type_bound<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    match p.with_depth(type_bound_here) {
        Some(parsed) => parsed,
        None => {
            depth_limit_error(p);
            false
        }
    }
}

fn type_bound_here<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    let m = p.start();
    let has_paren = p.eat(L_PAREN);
    if p.at(LIFETIME_IDENT) {
        lifetime(p);
    } else if p.at(USE_KW) && p.nth_at(1, L_ANGLE) {
        // test precise_capturing
        // fn captures<'a: 'a, 'b: 'b, T>() -> impl Sized + use<'b, T, Self> {}

        // test_err precise_capturing_invalid
        // type T = impl use<self, 1>;
        p.bump_any();
        let m = p.start();
        delimited(
            p,
            L_ANGLE,
            R_ANGLE,
            COMMA,
            || "expected identifier or lifetime".into(),
            TokenSet::new(&[SELF_TYPE_KW, IDENT, LIFETIME_IDENT]),
            |p| {
                if p.at(LIFETIME_IDENT) {
                    lifetime(p);
                } else {
                    name_ref_or_upper_self(p);
                }
                true
            },
        );
        m.complete(p, USE_BOUND_GENERIC_ARGS);
    } else {
        if p.at(FOR_KW) {
            // test for_binder_bound
            // fn foo<T: for<'a> [const] async Trait>() {}
            types::for_binder(p);
        }
        let bound = if has_paren {
            p.without_cast_type(path_type_bound)
        } else {
            path_type_bound(p)
        };
        if bound.is_err() {
            m.abandon(p);
            return false;
        }
    }
    if has_paren {
        p.expect_token(R_PAREN);
    }
    m.complete(p, TYPE_BOUND);

    true
}

/// rustc's `parse_trait_bound_modifiers` and the path after them. The modifiers' names are
/// rustc's `as_str`, for its `PolarityAndModifiers` error.
fn path_type_bound<S: Sink>(p: &mut Parser<'_, S>) -> Result<(), ()> {
    let constness = if p.eat(TILDE) {
        p.expect_token(CONST_KW);
        "[const]"
    } else if p.eat(L_BRACK) {
        // test maybe_const_trait_bound
        // const fn foo(_: impl [const] Trait) {}
        p.expect_token(CONST_KW);
        p.expect_token(R_BRACK);
        "[const]"
    } else if p.eat(CONST_KW) {
        // test const_trait_bound
        // const fn foo(_: impl const Trait) {}
        "const"
    } else {
        ""
    };
    // test async_trait_bound
    // fn async_foo(_: impl async Fn(&i32)) {}
    let asyncness = if p.eat(ASYNC_KW) { "async" } else { "" };
    // test question_for_type_trait_bound
    // fn f<T>() where T: for<> ?Sized {}

    // test negative_trait_bound
    // fn f<T: !Copy>() where T: ?Sized + !Send {}
    let polarity = if p.eat(QUESTION) {
        "?"
    } else if p.eat(BANG) {
        "!"
    } else {
        ""
    };
    // test_err polarity_and_modifiers_trait_bound
    // fn f<T: const ?Sized, U: [const] async !Trait, V: async ?Sized>() {}
    if !polarity.is_empty() && !(constness.is_empty() && asyncness.is_empty()) {
        let glue = if !constness.is_empty() && !asyncness.is_empty() { " " } else { "" };
        // alloc: error path only, rustc's formatted `PolarityAndModifiers` message
        p.error(format!(
            "`{constness}{glue}{asyncness}` trait not allowed with `{polarity}` trait polarity modifier"
        ));
    }

    // test_err invalid_question_for_type_trait_bound
    // fn f<T>() where T: ?for<> Sized {}

    if paths::is_use_path_start(p) {
        types::path_type_bounds(p, false);
        // test_err type_bounds_macro_call_recovery
        // fn foo<T: T![], T: T!, T: T!{}>() -> Box<T! + T!{}> {}
        if p.at(BANG) {
            let m = p.start();
            p.bump(BANG);
            p.error("unexpected `!` in type path, macro calls are not allowed here");
            if p.at_ts(TokenSet::new(&[L_CURLY, L_BRACK, L_PAREN])) {
                items::token_tree(p);
            }
            m.complete(p, ERROR);
        }
        Ok(())
    } else {
        Err(())
    }
}

// test where_clause
// fn foo()
// where
//    'a: 'b + 'c,
//    T: Clone + Copy + 'static,
//    Iterator::Item: 'a,
//    <T as Iterator>::Item: 'a
// {}
pub(super) fn opt_where_clause<S: Sink>(p: &mut Parser<'_, S>) {
    opt_where_clause_with_delegation(p, false);
}

pub(super) fn opt_where_clause_with_delegation<S: Sink>(
    p: &mut Parser<'_, S>,
    can_delegate: bool,
) {
    if !p.at(WHERE_KW) {
        return;
    }
    let m = p.start();
    p.bump(WHERE_KW);

    let mut at_clause = at_where_tail(p);
    while !at_clause && is_where_predicate(p) {
        where_predicate(p);

        let comma = p.eat(COMMA);
        // Without a comma there is no new predicate named `by`. Leave
        // even `by ::path` and `by <T as Trait>::VALUE` to the impl parser.
        if verify::clause_after_predicate(p, comma)
            || (can_delegate && !comma && p.at_contextual_kw(BY_KW))
            || matches!(p.current(), L_CURLY | SEMICOLON | EQ | SLASH)
        {
            break;
        }
        at_clause = at_where_tail(p);
        if !comma && !at_clause {
            p.error("expected comma");
        }
    }

    m.complete(p, WHERE_CLAUSE);

    fn at_where_tail<S: Sink>(p: &Parser<'_, S>) -> bool {
        items::at_using_clause(p)
            || (p.at_contextual_kw(BY_KW)
                && expressions::EXPR_FIRST.contains(p.nth(1))
                && verify::follows_clause_keyword(p))
    }

    fn is_where_predicate<S: Sink>(p: &mut Parser<'_, S>) -> bool {
        let kind = p.current();
        if kind == CONST_KW {
            p.nth_at(1, L_CURLY)
        } else if kind == L_CURLY {
            types::at_record_type_arg(p)
        } else {
            kind != IMPL_KW && types::TYPE_FIRST.contains(kind)
                && (kind != TYPE_KW || !verify::at_type_item(p))
        }
    }
}

fn where_predicate<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    if p.at(CONST_KW) && p.nth_at(1, L_CURLY) {
        // `where const { COND }` is checked for the comptime feature during lowering.
        expressions::const_block(p);
    } else {
        if p.at(LIFETIME_IDENT) {
            lifetime(p);
        } else {
            if p.at(FOR_KW) {
                // test where_pred_for
                // fn for_trait<F>()
                // where
                //    for<'a> F: Fn(&'a str)
                // { }
                types::for_binder(p);
            }
            types::type_(p);
        }
        if p.at(COLON) {
            bounds(p);
        } else {
            p.error("expected colon");
        }
    }
    m.complete(p, WHERE_PRED);
}
