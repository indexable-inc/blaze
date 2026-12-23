use super::ITEM_RECOVERY_SET;
use crate::SyntaxKind::{
    COLON, COMMA, CONST_ARG, ENUM, ENUM_KW, EOF, EQ, ERROR, IDENT, L_CURLY, L_PAREN, MUT_KW,
    MUT_RESTRICTION, RECORD_FIELD, RECORD_FIELD_LIST, R_CURLY, R_PAREN, SEMICOLON, STRUCT,
    STRUCT_KW, TUPLE_FIELD, TUPLE_FIELD_LIST, UNDERSCORE, UNION, UNION_KW, UNSAFE_KW, VARIANT,
    VARIANT_LIST, WHERE_KW,
};
use crate::grammar::{
    Marker, Parser, Sink, TokenSet, VISIBILITY_FIRST, attributes::{self, OUTER_ATTR_FIRST},
    delimited, error_block, expressions, generic_params, name, name_r, opt_visibility,
    opt_visibility_inner, types,
};

// test struct_item
// struct S {}
pub(super) fn strukt<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(STRUCT_KW);
    struct_or_union(p, m, true);
}

// test union_item
// struct U { i: i32, f: f32 }
pub(super) fn union<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at_contextual_kw(UNION_KW));
    p.bump_remap(UNION_KW);
    struct_or_union(p, m, false);
}

fn struct_or_union<S: Sink>(p: &mut Parser<'_, S>, m: Marker, is_struct: bool) {
    name_r(p, ITEM_RECOVERY_SET);
    generic_params::opt_generic_param_list(p);
    if p.at(WHERE_KW) {
        generic_params::opt_where_clause(p);
        if p.at(L_CURLY) {
            record_field_list(p);
        } else if !p.eat(SEMICOLON) {
            p.error("expected `;` or `{`");
        }
    } else if p.at(L_CURLY) {
        record_field_list(p);
    } else if is_struct && p.at(SEMICOLON) {
        // test unit_struct
        // struct S;
        p.bump(SEMICOLON);
    } else if is_struct && p.at(L_PAREN) {
        // test tuple_struct
        // struct S(String, usize);
        tuple_field_list(p);
        // test tuple_struct_where
        // struct S<T>(T) where T: Clone;
        generic_params::opt_where_clause(p);
        p.expect_token(SEMICOLON);
    } else {
        p.error(if is_struct { "expected `;`, `{`, or `(`" } else { "expected `{`" });
    }
    m.complete(p, if is_struct { STRUCT } else { UNION });
}

pub(super) fn enum_<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(ENUM_KW);
    name_r(p, ITEM_RECOVERY_SET);
    generic_params::opt_generic_param_list(p);
    generic_params::opt_where_clause(p);
    if p.at(L_CURLY) {
        variant_list(p);
    } else {
        p.error("expected `{`");
    }
    m.complete(p, ENUM);
}

pub(crate) fn variant_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_CURLY));
    let m = p.start_list(VARIANT_LIST);
    p.bump(L_CURLY);
    while !p.at(EOF) && !p.at(R_CURLY) {
        if p.at(L_CURLY) {
            error_block(p, "expected enum variant");
            continue;
        }
        variant(p);
        if !p.at(R_CURLY) {
            p.expect_token(COMMA);
        }
    }
    p.expect_token(R_CURLY);
    m.complete(p, VARIANT_LIST);

    fn variant<S: Sink>(p: &mut Parser<'_, S>) {
        let m = p.start();
        attributes::outer_attrs(p);
        if p.at(IDENT) {
            name(p);
        } else if p.at(UNDERSCORE) {
            p.bump(UNDERSCORE);
        } else {
            m.abandon(p);
            // test_err enum_variant_attrs_without_variant
            // enum E {#[attr]}
            if !p.at(R_CURLY) {
                p.err_and_bump("expected enum variant");
            } else {
                p.error("expected enum variant");
            }
            return;
        }
        if p.at(L_CURLY) {
            record_field_list(p);
        } else if p.at(L_PAREN) {
            tuple_field_list(p);
        }

        // test variant_discriminant
        // enum E { X(i32) = 10 }
        if p.eat(EQ) {
            let m = p.start();
            expressions::expr(p);
            m.complete(p, CONST_ARG);
        }
        m.complete(p, VARIANT);
    }
}

// test record_field_list
// struct S { a: i32, b: f32, unsafe c: u8 }
pub(crate) fn record_field_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_CURLY));
    let m = p.start_list(RECORD_FIELD_LIST);
    p.bump(L_CURLY);
    while !p.at(R_CURLY) && !p.at(EOF) {
        if p.at(L_CURLY) {
            error_block(p, "expected field");
            continue;
        }
        record_field(p);
        if !p.at(R_CURLY) {
            p.expect_token(COMMA);
        }
    }
    p.expect_token(R_CURLY);
    m.complete(p, RECORD_FIELD_LIST);

    fn record_field<S: Sink>(p: &mut Parser<'_, S>) {
        let m = p.start();
        // test record_field_attrs
        // struct S { #[attr] f: f32 }
        attributes::outer_attrs(p);
        opt_visibility(p, false);

        if p.at(MUT_KW) && p.nth(1) == L_PAREN {
            // test record_mut_restrictions_before
            // struct Foo { mut(super) unsafe i: i32 }
            let m = p.start();
            p.bump(MUT_KW);
            if !opt_visibility_inner(p, false) {
                p.error("expected a mut restriction");
            }
            m.complete(p, MUT_RESTRICTION);
        }

        // We accept mut restriction both after and before `unsafe`, as the order is undecided yet.
        if p.eat(UNSAFE_KW) && p.at(MUT_KW) && p.nth(1) == L_PAREN {
            // test record_mut_restrictions_after
            // struct Foo { unsafe mut(super) i: i32 }
            let m = p.start();
            p.bump(MUT_KW);
            if !opt_visibility_inner(p, false) {
                p.error("expected a mut restriction");
            }
            m.complete(p, MUT_RESTRICTION);
        }

        if p.at(IDENT) {
            name(p);
            p.expect_token(COLON);
            types::type_maybe_refined(p);
            // test record_field_default_values
            // struct S { f: f32 = 0.0 }
            if p.eat(EQ) {
                let m = p.start();
                expressions::expr(p);
                m.complete(p, CONST_ARG);
            }
            m.complete(p, RECORD_FIELD);
        } else {
            m.abandon(p);
            // test_err record_field_attrs_without_field
            // struct S {#[attr]}
            // struct S {#[attr],}
            if !p.at(R_CURLY) {
                p.err_and_bump("expected field declaration");
            } else {
                p.error("expected field declaration");
            }
        }
    }
}

const TUPLE_FIELD_FIRST: TokenSet =
    types::TYPE_FIRST.union(OUTER_ATTR_FIRST).union(VISIBILITY_FIRST);

// test_err tuple_field_list_recovery
// struct S(struct S;
// struct S(A,,B);
fn tuple_field_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_PAREN));
    let m = p.start_list(TUPLE_FIELD_LIST);
    delimited(
        p,
        L_PAREN,
        R_PAREN,
        COMMA,
        || "expected tuple field".into(),
        TUPLE_FIELD_FIRST,
        |p| {
            let m = p.start();
            // test tuple_field_attrs
            // struct S (#[attr] f32);
            attributes::outer_attrs(p);
            let has_vis = opt_visibility(p, true);

            if p.at(MUT_KW) && p.nth(1) == L_PAREN {
                // test tuple_mut_restrictions
                // struct Foo(pub(crate) mut(super) i32);
                let m = p.start();
                p.bump(MUT_KW);
                if !opt_visibility_inner(p, false) {
                    p.error("expected a mut restriction");
                }
                m.complete(p, MUT_RESTRICTION);
            }

            if !p.at_ts(types::TYPE_FIRST) && !types::at_record_type(p) && !types::at_literal_union_member(p) {
                p.error("expected a type");
                if has_vis {
                    m.complete(p, ERROR);
                } else {
                    m.abandon(p);
                }
                return false;
            }
            types::type_maybe_refined(p);
            m.complete(p, TUPLE_FIELD);
            true
        },
    );

    m.complete(p, TUPLE_FIELD_LIST);
}
