use super::{
    PATH_NAME_REF_KINDS, Parser, Sink, TokenSet, delimited, depth_limit_error, expressions,
    generic_params, items, lifetime, name_ref_mod_path, paths, types,
};
use crate::SyntaxKind::{
    ASSOC_TYPE_ARG, BANG, BYTE, BYTE_STRING, CHAR, COLON, COLON2, COMMA, CONST_ARG, C_STRING, EQ,
    FALSE_KW, FLOAT_NUMBER, GENERIC_ARG_LIST, IDENT, INT_NUMBER, LIFETIME_ARG, LIFETIME_IDENT,
    L_ANGLE, L_CURLY, MACRO_CALL, MACRO_TYPE, MINUS, NEQ, PATH, PATH_EXPR, PATH_SEGMENT, PATH_TYPE,
    PLUS, PREFIX_EXPR, R_ANGLE, STRING, TRUE_KW, TYPE_ARG,
};

// test_err generic_arg_list_recover_expr
// const _: () = T::<0, ,T>;
// const _: () = T::<0, ,T>();
pub(super) fn opt_generic_arg_list_expr<S: Sink>(p: &mut Parser<'_, S>) {
    let m;
    if p.at(COLON2) && p.nth(2) == L_ANGLE {
        m = p.start();
        p.bump(COLON2);
    } else {
        return;
    }

    p.with_unions(true, |p| {
        delimited(
            p,
            L_ANGLE,
            R_ANGLE,
            COMMA,
            || "expected generic argument".into(),
            GENERIC_ARG_FIRST,
            generic_arg,
        )
    });
    m.complete(p, GENERIC_ARG_LIST);
}

pub(crate) const GENERIC_ARG_FIRST: TokenSet = TokenSet::new(&[
    LIFETIME_IDENT,
    IDENT,
    L_CURLY,
    TRUE_KW,
    FALSE_KW,
    MINUS,
    INT_NUMBER,
    FLOAT_NUMBER,
    CHAR,
    BYTE,
    STRING,
    BYTE_STRING,
    C_STRING,
])
.union(types::TYPE_FIRST);

// Despite its name, it can also be used for generic param list.
const GENERIC_ARG_RECOVERY_SET: TokenSet = TokenSet::new(&[R_ANGLE, COMMA]);

// test generic_arg
// type T = S<i32, dyn T, fn()>;
pub(crate) fn generic_arg<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    match p.with_depth(generic_arg_here) {
        Some(res) => res,
        None => {
            depth_limit_error(p);
            false
        }
    }
}

fn generic_arg_here<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    let kind = p.current();
    if kind == LIFETIME_IDENT && !p.nth_at(1, PLUS) {
        lifetime_arg(p);
    } else if kind == L_CURLY && types::at_record_type_arg(p) {
        type_arg(p);
    } else if types::at_literal_union_arg(p) {
        p.with_generic_closer(true, type_arg);
    } else if matches!(kind, L_CURLY | TRUE_KW | FALSE_KW | MINUS) || kind.is_literal() {
        const_arg(p);
    } else if kind == IDENT
        && (types::fn_ptr_modifier(p).is_some()
            || (!p.current_edition().at_least_2018() && types::is_dyn_weak(p)))
    {
        // test edition_2015_dyn_prefix_inside_generic_arg 2015
        // type A = Foo<dyn T>;
        p.with_generic_closer(true, type_arg);
    } else if PATH_NAME_REF_KINDS.contains(kind) {
        // test generic_arg_bounds
        // type Plain = Foo<Item, Item::Item, Item: Bound, Item = Item>;
        // type GenericArgs = Foo<Item<T>, Item::<T>, Item<T>: Bound, Item::<T>: Bound, Item<T> = Item, Item::<T> = Item>;
        // type ParenthesizedArgs = Foo<Item(T), Item::(T), Item(T): Bound, Item::(T): Bound, Item(T) = Item, Item::(T) = Item>;
        // type RTN = Foo<Item(..), Item(..), Item(..): Bound, Item(..): Bound, Item(..) = Item, Item(..) = Item>;

        // test macro_inside_generic_arg
        // type A = Foo<syn::Token![_]>;
        let m = p.start();
        name_ref_mod_path(p);
        paths::opt_path_type_args(p);
        if p.eat(EQ) {
            if types::TYPE_FIRST.contains(p.current()) || types::at_record_type_arg(p)
                || types::at_literal_union_arg(p)
            {
                // test assoc_type_eq
                // type T = StreamingIterator<Item<'a> = &'a T>;
                p.with_generic_closer(true, types::type_);
            } else if p.at_ts(GENERIC_ARG_RECOVERY_SET) {
                // Although `const_arg()` recovers as expected, we want to
                // handle those here to give the following message because
                // we don't know whether this associated item is a type or
                // const at this point.

                // test_err recover_from_missing_assoc_item_binding
                // fn f() -> impl Iterator<Item = , Item = > {}
                p.error("missing associated item binding");
            } else {
                // test assoc_const_eq
                // fn foo<F: Foo<N=3>>() {}
                // const TEST: usize = 3;
                // fn bar<F: Foo<N={TEST}>>() {}
                const_arg(p);
            }
            m.complete(p, ASSOC_TYPE_ARG);
        } else if p.at(COLON) && !p.at(COLON2) {
            // test assoc_type_bound
            // type T = StreamingIterator<Item<'a>: Clone>;
            // type T = StreamingIterator<Item(T): Clone>;
            generic_params::bounds(p);
            m.complete(p, ASSOC_TYPE_ARG);
        } else {
            // Normal path type (mirror `path_or_macro_type`).
            let m = m.complete(p, PATH_SEGMENT).precede(p).complete(p, PATH);
            let m = paths::type_path_for_qualifier(p, m);
            let m = if p.at(BANG) && !p.at(NEQ) {
                let m = m.precede(p);
                items::macro_call_after_excl(p);
                m.complete(p, MACRO_CALL).precede(p).complete(p, MACRO_TYPE)
            } else {
                m.precede(p).complete(p, PATH_TYPE)
            };
            p.with_generic_closer(true, |p| {
                types::finish_path_type(p, m, true).precede(p).complete(p, TYPE_ARG);
            });
        }
    } else if p.at_ts(types::TYPE_FIRST) {
        p.with_generic_closer(true, type_arg);
    } else {
        return false;
    }
    true
}

// test lifetime_arg
// type T = S<'static>;
fn lifetime_arg<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    lifetime(p);
    m.complete(p, LIFETIME_ARG);
}

pub(super) fn const_arg_expr<S: Sink>(p: &mut Parser<'_, S>) {
    // The tests in here are really for `const_arg`, which wraps the content
    // CONST_ARG.
    if p.at(L_CURLY) {
        // test const_arg_block
        // type T = S<{90 + 2}>;
        expressions::block_expr(p);
    } else if p.current().is_literal() || matches!(p.current(), TRUE_KW | FALSE_KW) {
        // test const_arg_literal
        // type T = S<"hello", 0xdeadbeef>;

        // test const_arg_bool_literal
        // type T = S<true>;
        expressions::literal(p);
    } else if p.at(MINUS) {
        // test const_arg_negative_number
        // type T = S<-92>;
        let lm = p.start();
        p.bump(MINUS);
        if expressions::literal(p).is_none() {
            p.error("expected a literal after `-`");
        }
        lm.complete(p, PREFIX_EXPR);
    } else if paths::is_path_start(p) {
        let lm = p.start();
        paths::expr_path(p);
        lm.complete(p, PATH_EXPR);
    } else {
        // test_err recover_from_missing_const_default
        // struct A<const N: i32 = , const M: i32 =>;
        p.err_recover("expected a generic const argument", GENERIC_ARG_RECOVERY_SET);
    }
}

// test const_arg
// type T = S<92>;
pub(super) fn const_arg<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    const_arg_expr(p);
    m.complete(p, CONST_ARG);
}

pub(crate) fn type_arg<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    types::type_(p);
    m.complete(p, TYPE_ARG);
}
