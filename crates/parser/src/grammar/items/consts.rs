use crate::SyntaxKind::{
    COLON, CONST, CONST_KW, EQ, L_ANGLE, MUT_KW, SEMICOLON, STATIC, STATIC_KW, TYPE_KW, UNDERSCORE,
};
use crate::grammar::{Marker, Parser, Sink, assoc_name, expressions, generic_params, name, types};

// test const_item
// const C: u32 = 92;
pub(super) fn konst<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.eat(TYPE_KW);
    p.bump(CONST_KW);
    const_or_static(p, m, true);
}

pub(super) fn static_<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(STATIC_KW);
    const_or_static(p, m, false);
}

fn const_or_static<S: Sink>(p: &mut Parser<'_, S>, m: Marker, is_const: bool) {
    p.eat(MUT_KW);

    if is_const && p.eat(UNDERSCORE) {
        // test anonymous_const
        // const _: u32 = 0;
    } else if is_const {
        assoc_name(p);
    } else {
        // test_err anonymous_static
        // static _: i32 = 5;
        name(p);
    }

    // FIXME: Recover on statics with generic params/where clause.
    if !is_const && p.at(L_ANGLE) {
        // test_err generic_static
        // static C<i32>: u32 = 0;
        p.error("`static` may not have generic parameters");
    }
    // test generic_const
    // const C<i32>: u32 = 0;
    // impl Foo {
    //     const C<'a>: &'a () = &();
    // }
    generic_params::opt_generic_param_list(p);

    if p.at(COLON) {
        types::ascription(p);
    } else if is_const {
        // test_err missing_const_type
        // const C = 0;
        p.error("missing type for `const`");
    } else {
        // test_err missing_static_type
        // static C = 0;
        p.error("missing type for `static`");
    }
    if p.eat(EQ) {
        p.without_comptime_for(|p| {
            expressions::expr(p);
        });
    }

    if is_const {
        // test const_where_clause
        // const C<i32>: u32 = 0
        // where i32: Copy;
        // trait Foo {
        //     const C: i32 where i32: Copy;
        // }
        generic_params::opt_where_clause(p);
    }
    // test_err static_where_clause
    // static C: u32 = 0
    // where i32: Copy;

    p.expect_token(SEMICOLON);
    m.complete(p, if is_const { CONST } else { STATIC });
}
