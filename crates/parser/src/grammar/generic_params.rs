use crate::grammar::attributes::OUTER_ATTR_FIRST;

use super::*;

pub(super) fn opt_generic_param_list<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at(T![<]) {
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
    assert!(p.at(T![<]));
    let m = p.start();
    delimited(
        p,
        T![<],
        T![>],
        T![,],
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

const GENERIC_PARAM_FIRST: TokenSet = TokenSet::new(&[IDENT, LIFETIME_IDENT, T![const]]);

fn generic_param<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> bool {
    match p.current() {
        LIFETIME_IDENT => lifetime_param(p, m),
        IDENT => type_param(p, m),
        T![const] => const_param(p, m),
        _ => {
            m.abandon(p);
            p.err_and_bump("expected generic parameter");
            return false;
        }
    }
    true
}

// test lifetime_param
// fn f<'a: 'b>() {}
fn lifetime_param<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at(LIFETIME_IDENT));
    lifetime(p);
    if p.eat(T![:]) {
        lifetime_bounds(p);
    }
    m.complete(p, LIFETIME_PARAM);
}

// test type_param
// fn f<T: Clone>() {}
fn type_param<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at(IDENT));
    name(p);
    if p.at(T![:]) {
        bounds(p);
    }
    if p.at(T![=]) {
        // test type_param_default
        // struct S<T = i32>;
        p.bump(T![=]);
        types::type_(p);
    }
    m.complete(p, TYPE_PARAM);
}

// test const_param
// struct S<const N: u32>;
fn const_param<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(T![const]);
    name(p);
    if p.at(T![:]) {
        types::ascription(p);
    } else {
        p.error("missing type for const parameter");
    }

    if p.eat(T![=]) {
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
        if !matches!(p.current(), LIFETIME_IDENT | T![>] | T![,]) {
            p.error("expected lifetime");
        }

        type_bound(p)
    } {
        if !p.eat(T![+]) {
            break;
        }
    }
    marker.complete(p, TYPE_BOUND_LIST);
}

// test type_param_bounds
// struct S<T: 'a + ?Sized + (Copy) + [const] Drop>;
pub(super) fn bounds<S: Sink>(p: &mut Parser<'_, S>) {
    p.expect(T![:]);
    bounds_without_colon(p);
}

pub(super) fn bounds_without_colon<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    bounds_without_colon_m(p, m);
}

pub(super) fn bounds_without_colon_m<S: Sink>(p: &mut Parser<'_, S>, marker: Marker) -> CompletedMarker {
    while type_bound(p) {
        if !p.eat(T![+]) {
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
    let has_paren = p.eat(T!['(']);
    match p.current() {
        LIFETIME_IDENT => lifetime(p),
        // test for_binder_bound
        // fn foo<T: for<'a> [const] async Trait>() {}
        T![for] => {
            types::for_binder(p);
            if path_type_bound(p).is_err() {
                m.abandon(p);
                return false;
            }
        }
        // test precise_capturing
        // fn captures<'a: 'a, 'b: 'b, T>() -> impl Sized + use<'b, T, Self> {}

        // test_err precise_capturing_invalid
        // type T = impl use<self, 1>;
        T![use] if p.nth_at(1, T![<]) => {
            p.bump_any();
            let m = p.start();
            delimited(
                p,
                T![<],
                T![>],
                T![,],
                || "expected identifier or lifetime".into(),
                TokenSet::new(&[T![Self], IDENT, LIFETIME_IDENT]),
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
        }
        _ => {
            if path_type_bound(p).is_err() {
                m.abandon(p);
                return false;
            }
        }
    }
    if has_paren {
        p.expect(T![')']);
    }
    m.complete(p, TYPE_BOUND);

    true
}

/// rustc's `parse_trait_bound_modifiers` and the path after them. The modifiers' names are
/// rustc's `as_str`, for its `PolarityAndModifiers` error.
fn path_type_bound<S: Sink>(p: &mut Parser<'_, S>) -> Result<(), ()> {
    let constness = if p.eat(T![~]) {
        p.expect(T![const]);
        "[const]"
    } else if p.eat(T!['[']) {
        // test maybe_const_trait_bound
        // const fn foo(_: impl [const] Trait) {}
        p.expect(T![const]);
        p.expect(T![']']);
        "[const]"
    } else if p.eat(T![const]) {
        // test const_trait_bound
        // const fn foo(_: impl const Trait) {}
        "const"
    } else {
        ""
    };
    // test async_trait_bound
    // fn async_foo(_: impl async Fn(&i32)) {}
    let asyncness = if p.eat(T![async]) { "async" } else { "" };
    // test question_for_type_trait_bound
    // fn f<T>() where T: for<> ?Sized {}

    // test negative_trait_bound
    // fn f<T: !Copy>() where T: ?Sized + !Send {}
    let polarity = if p.eat(T![?]) {
        "?"
    } else if p.eat(T![!]) {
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
        if p.at(T![!]) {
            let m = p.start();
            p.bump(T![!]);
            p.error("unexpected `!` in type path, macro calls are not allowed here");
            if p.at_ts(TokenSet::new(&[T!['{'], T!['['], T!['(']])) {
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
    if !p.at(T![where]) {
        return;
    }
    let m = p.start();
    p.bump(T![where]);

    let mut at_clause = at_where_tail(p);
    while !at_clause && is_where_predicate(p) {
        where_predicate(p);

        let comma = p.eat(T![,]);
        // Without a comma there is no new predicate named `by`. Leave
        // even `by ::path` and `by <T as Trait>::VALUE` to the impl parser.
        if verify::clause_after_predicate(p, comma)
            || (can_delegate && !comma && p.at_contextual_kw(T![by]))
            || matches!(p.current(), T!['{'] | T![;] | T![=])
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
            || (p.at_contextual_kw(T![by])
                && expressions::EXPR_FIRST.contains(p.nth(1))
                && verify::follows_clause_keyword(p))
    }

    fn is_where_predicate<S: Sink>(p: &mut Parser<'_, S>) -> bool {
        match p.current() {
            LIFETIME_IDENT => true,
            T![impl] => false,
            // `where const { .. }`; a `const` before anything else starts no predicate.
            T![const] => p.nth_at(1, T!['{']),
            // `where { pos: f32, ..R }: Bound` under `#![blaze::records]`; never matches a fn body `{`.
            T!['{'] => types::at_record_type_arg(p),
            token => types::TYPE_FIRST.contains(token),
        }
    }
}

fn where_predicate<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    match p.current() {
        LIFETIME_IDENT => {
            lifetime(p);
            if p.at(T![:]) {
                bounds(p);
            } else {
                p.error("expected colon");
            }
        }
        T![impl] => {
            p.error("expected lifetime or type");
        }
        // `where const { COND }` (blaze's `#![feature(blaze_comptime)]`,
        // docs/plan/design/ownership.md): the predicate is a `const` block, a `bool` over
        // the generic parameters that holds when it evaluates to `true`. No Rust program has
        // it: no type starts with `const`, so rustc refuses the token here. Lowering refuses
        // it without the feature.
        T![const] if p.nth_at(1, T!['{']) => {
            expressions::const_block(p);
        }
        _ => {
            if p.at(T![for]) {
                // test where_pred_for
                // fn for_trait<F>()
                // where
                //    for<'a> F: Fn(&'a str)
                // { }
                types::for_binder(p);
            }

            types::type_(p);

            if p.at(T![:]) {
                bounds(p);
            } else {
                p.error("expected colon");
            }
        }
    }
    m.complete(p, WHERE_PRED);
}
