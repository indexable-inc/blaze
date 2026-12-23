mod adt;
mod consts;
mod traits;
mod use_item;

pub(crate) use self::{
    adt::{record_field_list, variant_list},
    expressions::{match_arm_list, record_expr_field_list},
    traits::{impl_item, trait_item, trait_item_list},
    use_item::use_tree_list,
};
use super::{
    BlockLike, Marker, Parser, Sink, TokenSet, abi, assoc_name, assoc_name_r, attributes,
    depth_limit_error, error_block, error_let_stmt, expressions, generic_params, name, name_r,
    name_ref, name_ref_or_self, opt_no_arrow_ret_type, opt_rename, opt_visibility,
    opt_visibility_inner, params, paths, types, verify,
};
use crate::SyntaxKind::{
    self, ARRAY_EXPR, ASYNC_KW, AUTO_KW, BANG, BLOCK_EXPR, BUILTIN_KW, COLON, COLON2, COMMA,
    COMPTIME_KW, CONST_KW, CRATE_KW, DEFAULT_KW, DOT2, ENUM_KW, EOF, EQ, ERROR, EXTERN_BLOCK,
    EXTERN_CRATE, EXTERN_ITEM_LIST, EXTERN_KW, FAT_ARROW, FINAL_KW, FN, FN_KW, FOR_EXPR, FOR_KW,
    GEN_KW, GLOBAL_ASM_KW, IDENT, IF_KW, IMPL_KW, IMPL_RESTRICTION, IN_KW, ITEM_LIST,
    LAZY_BODY, LET_KW, L_ANGLE, L_BRACK, L_CURLY, L_PAREN, MACHINE_DEF, MACHINE_KW, MACHINE_STATE,
    MACHINE_TRANSITION, MACRO_CALL, MACRO_DEF, MACRO_KW, MACRO_RULES, MACRO_RULES_KW, MINUS, MODULE,
    MOD_KW, MOVE_KW, MUT_KW, ON_KW, PIPE, PIPE2, POUND, PUB_KW, R_ANGLE, R_BRACK, R_CURLY,
    R_PAREN, SAFE_KW, SELF_KW, SEMICOLON, STATE_KW, STATIC_KW, STRUCT_KW, SUPER_KW,
    THIN_ARROW, TOKEN_TREE, TRAIT_KW, TUPLE_PAT, TYPE_ALIAS, TYPE_KW, UNDERSCORE, UNION_KW,
    UNSAFE_KW, USE_KW, USING_CLAUSE, USING_KW, USING_PARAM, WHERE_KW,
};

// test mod_contents
// fn foo() {}
// macro_rules! foo {}
// foo::bar!();
// super::baz! {}
// struct S;
pub(super) fn mod_contents<S: Sink>(p: &mut Parser<'_, S>, stop_on_r_curly: bool) {
    attributes::inner_attrs(p);
    while !(p.at(EOF) || (p.at(R_CURLY) && stop_on_r_curly)) {
        // We can set `is_in_extern=true`, because it only allows `safe fn`, and there is no ambiguity here.
        item_or_macro(p, stop_on_r_curly, true, false);
    }
}

pub(super) const ITEM_RECOVERY_SET: TokenSet = TokenSet::new(&[
    FN_KW,
    STRUCT_KW,
    ENUM_KW,
    IMPL_KW,
    TRAIT_KW,
    CONST_KW,
    ASYNC_KW,
    UNSAFE_KW,
    EXTERN_KW,
    STATIC_KW,
    LET_KW,
    MOD_KW,
    PUB_KW,
    CRATE_KW,
    USE_KW,
    MACRO_KW,
    SEMICOLON,
]);

pub(super) fn item_or_macro<S: Sink>(
    p: &mut Parser<'_, S>,
    stop_on_r_curly: bool,
    is_in_extern: bool,
    is_in_trait: bool,
) {
    if p.with_depth(|p| item_or_macro_here(p, stop_on_r_curly, is_in_extern, is_in_trait, true))
        .is_none()
    {
        depth_limit_error(p);
    }
}

/// One item and no more, as a macro's `$i:item` takes it: a `;` after the item is the
/// macro's next token (`($i:item ; $l:lifetime)`), not a stray one of a list of items.
pub(super) fn item_fragment<S: Sink>(p: &mut Parser<'_, S>) {
    if p.with_depth(|p| item_or_macro_here(p, true, true, false, false)).is_none() {
        depth_limit_error(p);
    }
}

fn item_or_macro_here<S: Sink>(
    p: &mut Parser<'_, S>,
    stop_on_r_curly: bool,
    is_in_extern: bool,
    is_in_trait: bool,
    stray_semicolon: bool,
) {
    let m = p.start();
    attributes::outer_attrs(p);

    if !is_in_trait
        && is_in_extern
        && p.blaze_comptime_enabled()
        && p.at_contextual_kw(COMPTIME_KW)
        && p.nth_at(1, FOR_KW)
    {
        comptime_for_item(p, m);
        if stray_semicolon && p.at(SEMICOLON) {
            p.err_and_bump(
                "expected item, found `;`\n\
                 consider removing this semicolon",
            );
        }
        return;
    }

    let m = match opt_item(p, m, is_in_extern, is_in_trait) {
        Ok(()) => {
            if stray_semicolon && p.at(SEMICOLON) {
                p.err_and_bump(
                    "expected item, found `;`\n\
                     consider removing this semicolon",
                );
            }
            return;
        }
        Err(m) => m,
    };

    // test macro_rules_as_macro_name
    // macro_rules! {}
    // macro_rules! ();
    // macro_rules! [];
    // fn main() {
    //     let foo = macro_rules!();
    // }

    // test_err macro_rules_as_macro_name
    // macro_rules! {};
    // macro_rules! ()
    // macro_rules! []
    if paths::is_use_path_start(p) {
        paths::use_path(p);
        // Do not create a MACRO_CALL node here if this isn't a macro call, this causes problems with completion.

        // test_err path_item_without_excl
        // foo
        if p.at(BANG) {
            macro_call(p, m);
            return;
        } else {
            m.complete(p, ERROR);
            p.error("expected an item");
            return;
        }
    }

    m.abandon(p);
    let kind = p.current();
    if kind == L_CURLY {
        error_block(p, "expected an item");
    } else if kind == R_CURLY && !stop_on_r_curly {
        let e = p.start();
        p.error("unmatched `}`");
        p.bump(R_CURLY);
        e.complete(p, ERROR);
    } else if matches!(kind, EOF | R_CURLY) {
        p.error("expected an item");
    } else if kind == LET_KW {
        error_let_stmt(p, "expected an item");
    } else {
        p.err_and_bump("expected an item");
    }
}

/// Distinguish a restriction from an impl whose type starts with parentheses.
pub(super) fn opt_impl_restriction<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    // test impl_restrictions
    // pub impl(crate) unsafe trait Foo {}
    // impl(in super::bar) trait Bar {}
    // impl () {}
    // impl (i32) {}
    if !p.at(IMPL_KW) || p.nth(1) != L_PAREN {
        return false;
    }
    if p.nth(2) != IN_KW
        && !(matches!(p.nth(2), CRATE_KW | SUPER_KW | SELF_KW) && p.nth(3) == R_PAREN)
    {
        return false;
    }
    let m = p.start();
    p.bump(IMPL_KW);
    if !opt_visibility_inner(p, false) {
        p.error("expected an impl restriction");
    }
    m.complete(p, IMPL_RESTRICTION);
    true
}

/// Try to parse an item, completing `m` in case of success.
pub(super) fn opt_item<S: Sink>(
    p: &mut Parser<'_, S>,
    m: Marker,
    is_in_extern: bool,
    is_in_trait: bool,
) -> Result<(), Marker> {
    // test_err pub_expr
    // fn foo() { pub 92; }
    let has_visibility = opt_visibility(p, false);

    let m = match opt_item_without_modifiers(p, m) {
        Ok(()) => return Ok(()),
        Err(m) => m,
    };

    let mut has_mods = opt_impl_restriction(p);
    let mut has_extern = false;

    // A const closure (`const move |x| ..`, `const || ..`) is an expression, not an item.
    if at_const_closure(p) {
        return Err(m);
    }

    // Both sides of the Rust modifiers share one verification qualifier.
    let mut has_qualifier = false;
    eat_fn_contextual_mods(p, &mut has_mods, &mut has_qualifier);

    // Consume a function's `default` before parsing the remaining modifiers in order.
    if p.at_contextual_kw(DEFAULT_KW) && p.is_fn_after_modifiers(1) {
        // test default_async_fn
        // impl T for Foo {
        //     default async fn foo() {}
        // }

        // test default_async_unsafe_fn
        // impl T for Foo {
        //     default async unsafe fn foo() {}
        // }
        p.bump_remap(DEFAULT_KW);
        has_mods = true;
    }

    // `final fn` in a trait: a method no impl overrides (`#![feature(final_associated_functions)]`).
    if p.at(FINAL_KW)
        && (matches!(p.nth(1), CONST_KW | UNSAFE_KW | ASYNC_KW | EXTERN_KW)
            || p.is_fn_after_modifiers(1))
    {
        p.bump(FINAL_KW);
        has_mods = true;
    }

    eat_fn_contextual_mods(p, &mut has_mods, &mut has_qualifier);

    // modifiers
    if p.at(CONST_KW) && p.nth(1) != L_CURLY && !at_comptime_block(p) {
        p.eat(CONST_KW);
        has_mods = true;
    }

    // test_err async_without_semicolon
    // fn foo() { let _ = async {} }
    if p.at(ASYNC_KW)
        && (!matches!(p.nth(1), L_CURLY | GEN_KW | MOVE_KW | PIPE)
            || (p.nth(1) == GEN_KW && p.is_fn_after_modifiers(2)))
    {
        p.eat(ASYNC_KW);
        has_mods = true;
    }

    // test_err gen_fn 2021
    // gen fn gen_fn() {}
    // async gen fn async_gen_fn() {}
    if p.at(GEN_KW) && p.is_fn_after_modifiers(1) {
        p.eat(GEN_KW);
        has_mods = true;
    }

    // rustc's `parse_item_kind` reads `unsafe mod` as a module, which AST validation refuses.
    let is_unsafe_mod = !has_mods && p.at(UNSAFE_KW) && p.nth(1) == MOD_KW;

    // test_err unsafe_block_in_mod
    // fn foo(){} unsafe { } fn bar(){}
    if p.at(UNSAFE_KW) && p.nth(1) != L_CURLY
        && (p.nth(1) != L_PAREN || (p.blaze_enabled_at(0) && p.after_paren(1) != L_CURLY))
    {
        p.eat(UNSAFE_KW);
        if p.at(L_PAREN) {
            hazard_list(p);
            if !p.is_fn_after_modifiers(0) {
                p.error("expected a function after scoped unsafe");
            }
        }
        has_mods = true;
    }

    // test safe_outside_of_extern
    // fn foo() { safe = true; }
    if is_in_extern && p.at_contextual_kw(SAFE_KW) && !p.nth_at(1, BANG) && !p.nth_at(1, COLON2) {
        // test safe_macro_call
        // safe!(A);
        // safe::b!();
        p.eat_contextual_kw(SAFE_KW);
        has_mods = true;
    }

    if p.at(EXTERN_KW) {
        has_extern = true;
        has_mods = true;
        abi(p);
    }
    if p.at_contextual_kw(AUTO_KW) && p.nth(1) == TRAIT_KW {
        p.bump_remap(AUTO_KW);
        has_mods = true;
    }

    // test default_item
    // default impl T for Foo {}
    if !has_mods && p.at_contextual_kw(DEFAULT_KW) {
        let next = p.nth(1);
        if matches!(next, TYPE_KW | CONST_KW | IMPL_KW) {
            p.bump_remap(DEFAULT_KW);
            has_mods = true;
        } else if next == UNSAFE_KW && p.nth(2) == IMPL_KW {
            // test default_unsafe_item
            // default unsafe impl T for Foo {
            //     default unsafe fn foo() {}
            // }
            p.bump_remap(DEFAULT_KW);
            p.bump(UNSAFE_KW);
            has_mods = true;
        }
    }

    // Allow `const pure fn`, `unsafe pure fn`, `default pure fn`, `default comptime fn`, etc.
    eat_fn_contextual_mods(p, &mut has_mods, &mut has_qualifier);

    // items
    let kind = p.current();
    if kind == FN_KW {
        fn_(p, m, is_in_trait);
    } else if kind == MOD_KW && is_unsafe_mod {
        // test unsafe_mod
        // unsafe mod m {}
        // pub unsafe mod n;
        mod_item(p, m);
    } else if kind == CONST_KW && p.nth(1) != L_CURLY && !at_comptime_block(p) {
        consts::konst(p, m);
    } else if kind == STATIC_KW && matches!(p.nth(1), IDENT | UNDERSCORE | MUT_KW) {
        consts::static_(p, m);
    } else if kind == TRAIT_KW {
        traits::trait_(p, m);
    } else if kind == IMPL_KW {
        traits::impl_(p, m);
    } else if kind == TYPE_KW && p.nth(1) == CONST_KW {
        consts::konst(p, m);
    } else if kind == TYPE_KW {
        type_alias(p, m);
    } else if kind == L_CURLY && has_extern {
        // test extern_block
        // unsafe extern "C" {}
        // extern {}
        extern_item_list(p);
        m.complete(p, EXTERN_BLOCK);
    } else if has_visibility || has_mods {
        if has_mods {
            p.error("expected fn, trait or impl");
        } else {
            p.error("expected an item");
        }
        m.complete(p, ERROR);
    } else {
        return Err(m);
    }
    Ok(())
}

/// Direct tokens of an unsafe function or block. The token-only parser cannot
/// validate names, so lowering checks their spelling against UnsafeHazard.
pub(super) fn hazard_list<S: Sink>(p: &mut Parser<'_, S>) {
    p.bump(L_PAREN);
    loop {
        if !p.eat(IDENT) {
            p.error("expected an unsafe hazard name");
        }
        if !p.eat(PIPE) && !p.eat(COMMA) {
            break;
        }
    }
    p.expect_token(R_PAREN);
}

/// Whether `p` is at `const static {`, blaze's `const static { .. }` block
/// (`#![feature(blaze_comptime)]`): an expression, never an item's `const`.
fn at_comptime_block<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(CONST_KW) && p.nth(1) == STATIC_KW && p.nth(2) == L_CURLY
}

/// At `const` starting a closure, `const |x| ..`, `const || ..` or `const move ..`.
fn at_const_closure<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(CONST_KW) && matches!(p.nth(1), MOVE_KW | PIPE | PIPE2)
}

fn opt_item_without_modifiers<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> Result<(), Marker> {
    let la = p.nth(1);
    let kind = p.current();
    if kind == EXTERN_KW && la == CRATE_KW {
        extern_crate(p, m);
    } else if kind == USE_KW {
        use_item::use_(p, m);
    } else if kind == MOD_KW {
        mod_item(p, m);
    } else if kind == TYPE_KW && la == CONST_KW {
        // test type_const
        // type const FOO: i32 = 2;
        consts::konst(p, m);
    } else if kind == TYPE_KW {
        type_alias(p, m);
    } else if kind == STRUCT_KW {
        adt::strukt(p, m);
    } else if kind == ENUM_KW {
        adt::enum_(p, m);
    } else if kind == IDENT && p.at_contextual_kw(UNION_KW) && la == IDENT {
        adt::union(p, m);
    } else if kind == IDENT
        && p.at_contextual_kw(MACHINE_KW)
        && la == IDENT
        && matches!(p.nth(2), L_CURLY | L_ANGLE)
    {
        machine_def(p, m);
    } else if kind == MACRO_KW {
        macro_def(p, m);
    } else if kind == IDENT && p.at_contextual_kw(MACRO_RULES_KW) && la == BANG && p.nth_at(2, IDENT) {
        macro_rules(p, m);
    } else if kind == CONST_KW
        && matches!(la, IDENT | UNDERSCORE | MUT_KW)
        && !p.is_fn_after_modifiers(1)
    {
        consts::konst(p, m);
    } else if kind == STATIC_KW && matches!(la, IDENT | UNDERSCORE | MUT_KW) {
        consts::static_(p, m);
    } else if kind == IDENT
        && p.at_contextual_kw(BUILTIN_KW)
        && la == POUND
        && p.nth_at_contextual_kw(2, GLOBAL_ASM_KW)
    {
        p.bump_remap(BUILTIN_KW);
        p.bump(POUND);
        p.bump_remap(GLOBAL_ASM_KW);
        // test global_asm
        // builtin#global_asm("")
        expressions::parse_asm_expr(p, m);
    } else {
        return Err(m);
    }
    Ok(())
}

// test extern_crate
// extern crate foo;
// extern crate self;
fn extern_crate<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(EXTERN_KW);
    p.bump(CRATE_KW);

    name_ref_or_self(p);

    // test extern_crate_rename
    // extern crate foo as bar;
    // extern crate self as bar;
    opt_rename(p);
    p.expect_token(SEMICOLON);
    m.complete(p, EXTERN_CRATE);
}

// test mod_item
// mod a;
pub(crate) fn mod_item<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(MOD_KW);
    name(p);
    if p.at(L_CURLY) {
        // test mod_item_curly
        // mod b { }
        item_list(p);
    } else if !p.eat(SEMICOLON) {
        p.error("expected `;` or `{`");
    }
    m.complete(p, MODULE);
}

// test type_alias
// type Foo = Bar;
fn type_alias<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(TYPE_KW);

    assoc_name(p);

    // test type_item_type_params
    // type Result<T> = ();
    generic_params::opt_generic_param_list(p);

    if p.at(COLON) {
        generic_params::bounds(p);
    }

    // test type_item_where_clause_deprecated
    // type Foo where Foo: Copy = ();
    generic_params::opt_where_clause(p);
    if p.eat(EQ) {
        let rhs = p.start();
        types::type_(p);
        if p.at_alias_refinement() {
            p.bump(WHERE_KW);
            p.in_full(expressions::refinement_expr);
            rhs.complete(p, SyntaxKind::REFINED_TYPE);
        } else {
            rhs.abandon(p);
        }
    }

    // test type_item_where_clause
    // type Foo = () where Foo: Copy;
    generic_params::opt_where_clause(p);

    p.expect_token(SEMICOLON);
    m.complete(p, TYPE_ALIAS);
}

pub(crate) fn item_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_CURLY));
    let m = p.start_list(ITEM_LIST);
    p.bump(L_CURLY);
    mod_contents(p, true);
    p.expect_token(R_CURLY);
    m.complete(p, ITEM_LIST);
}

/// Parses an item/module-level `comptime for <binding> in <type_list_or_const> { <item>* }`
/// block (Blaze edition / `blaze_comptime` extension gated; reuses `FOR_EXPR` + `ITEM_LIST`).
fn comptime_for_item<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at_contextual_kw(COMPTIME_KW) && p.nth_at(1, FOR_KW));
    p.bump_remap(COMPTIME_KW);
    p.bump(FOR_KW);
    if p.at(IDENT) {
        name(p);
    } else if p.at(UNDERSCORE) {
        p.bump(UNDERSCORE);
    } else if p.at(L_PAREN) {
        comptime_for_tuple_binding(p);
    } else {
        p.error("expected loop binding identifier after `comptime for`");
    }
    p.expect_token(IN_KW);
    if p.at(L_BRACK) {
        comptime_for_type_list(p);
    } else {
        p.in_full(expressions::expr_no_struct);
    }
    if p.at(L_CURLY) {
        item_list(p);
    } else {
        p.error("expected `{`");
    }
    m.complete(p, FOR_EXPR);
}

/// Parses a tuple binding `(A, B, ...)` in `comptime for (A, B) in [(u8, i8), ...] { ... }`.
fn comptime_for_tuple_binding<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_PAREN));
    let m = p.start();
    p.bump(L_PAREN);
    while !p.at(EOF) && !p.at(R_PAREN) && !p.at(IN_KW) && !p.at(L_CURLY) {
        if p.at(IDENT) {
            name(p);
        } else if p.at(UNDERSCORE) {
            p.bump(UNDERSCORE);
        } else {
            p.err_and_bump("expected type binding identifier in `comptime for` tuple pattern");
            continue;
        }
        if !p.at(R_PAREN) && !p.expect_token(COMMA) {
            break;
        }
    }
    p.expect_token(R_PAREN);
    m.complete(p, TUPLE_PAT);
}

/// Parses an inline compile-time type list `[Ty1, Ty2, ...]` in item-level `comptime for`.
fn comptime_for_type_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_BRACK));
    let m = p.start();
    p.bump(L_BRACK);
    p.in_full(|p| {
        while !p.at(EOF) && !p.at(R_BRACK) {
            if p.at(L_CURLY)
                && !(p.records_gate()
                    && (matches!(p.nth(1), R_CURLY | DOT2 | MINUS)
                        || (p.nth_at(1, IDENT) && p.nth_at(2, COLON))))
            {
                break;
            }
            types::type_(p);
            if !p.at(R_BRACK) && !p.expect_token(COMMA) {
                break;
            }
        }
    });
    p.expect_token(R_BRACK);
    m.complete(p, ARRAY_EXPR);
}

pub(crate) fn extern_item_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_CURLY));
    let m = p.start_list(EXTERN_ITEM_LIST);
    p.bump(L_CURLY);
    mod_contents(p, true);
    p.expect_token(R_CURLY);
    m.complete(p, EXTERN_ITEM_LIST);
}

// test try_macro_rules 2015
// macro_rules! try { () => {} }
fn macro_rules<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at_contextual_kw(MACRO_RULES_KW));
    p.bump_remap(MACRO_RULES_KW);
    p.expect_token(BANG);

    name(p);

    if matches!(p.current(), L_BRACK | L_PAREN) {
        // test macro_rules_non_brace
        // macro_rules! m ( ($i:ident) => {} );
        // macro_rules! m [ ($i:ident) => {} ];
        token_tree(p);
        p.expect_token(SEMICOLON);
    } else if p.at(L_CURLY) {
        token_tree(p);
    } else {
        p.error("expected `{`, `[`, `(`");
    }
    m.complete(p, MACRO_RULES);
}

// test macro_def
// macro m($i:ident) {}
fn macro_def<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.expect_token(MACRO_KW);
    name_r(p, ITEM_RECOVERY_SET);
    if p.at(L_CURLY) {
        // test macro_def_curly
        // macro m { ($i:ident) => {} }
        token_tree(p);
    } else if p.at(L_PAREN) {
        token_tree(p);
        if p.current().is_l_delimiter() {
            token_tree(p);
        } else {
            p.error("expected `{`, `[`, `(`");
        }
    } else {
        p.error("unmatched `(`");
    }

    m.complete(p, MACRO_DEF);
}

// test fn_
// fn foo() {}
fn fn_<S: Sink>(p: &mut Parser<'_, S>, m: Marker, is_in_trait: bool) {
    p.bump(FN_KW);

    assoc_name_r(p, ITEM_RECOVERY_SET);
    // test function_type_params
    // fn foo<T: Clone + Copy>(){}
    generic_params::opt_generic_param_list(p);

    if p.at(L_PAREN) {
        params::param_list_fn_def(p, is_in_trait);
    } else {
        p.error("expected function arguments");
    }
    // test function_ret_type
    // fn foo() {}
    // fn bar() -> () {}
    let prefix_using = opt_using_clause(p);
    // With no return type, a clause's keyword (`fn f(x: u32) requires x < 10 {}`,
    // `fn f(x: u32) using alloc: Alloc {}`) is the clause, not a return type missing its `->`.
    if !verify::fn_ret_type(p) && !prefix_using && !verify::at_clause_kw(p, 0) {
        // test_err function_ret_type_missing_arrow
        // fn foo() usize {}
        // fn bar() super::Foo {}
        opt_no_arrow_ret_type(p);
    }

    // test_err fn_ret_recovery
    // fn foo() -> A>]) { let x = 1; }
    // fn foo() -> A>]) where T: Copy { let x = 1; }
    while p.at(R_PAREN) | p.at(R_BRACK) | p.at(R_ANGLE) {
        // recover from unbalanced return type brackets
        p.err_and_bump("expected a curly brace");
    }

    // Each clause can occur once. Keep `using (...) / {panic}` together on either
    // side of `where`, including when the function has an explicit return type.
    // test function_where_clause
    // fn foo<T>() where T: Copy {}
    let mut had_using = prefix_using;
    let mut had_effects = false;
    let mut had_where = false;
    loop {
        if !had_using && opt_using_clause(p) {
            had_using = true;
        } else if !had_effects && types::opt_effect_row(p) {
            had_effects = true;
        } else if !had_where && p.at(WHERE_KW) {
            generic_params::opt_where_clause(p);
            had_where = true;
        } else {
            break;
        }
    }
    // blaze_verify: `requires`, `recommends`, `ensures`, `decreases` (grammar/verify.rs).
    verify::fn_clauses(p);

    // test fn_decl
    // trait T { fn foo(); }
    if !p.eat(SEMICOLON) {
        // An outline skips the body, or parses it, and all in it, in full: the same tree
        // either way (`crate::outline`).
        match p.lazy_body() {
            Some(n_tokens) => p.bump_lazy(BLOCK_EXPR, n_tokens),
            None => p.without_comptime_for(|p| p.in_full(expressions::block_expr)),
        }
    }
    m.complete(p, FN);
}

fn eat_fn_contextual_mods<S: Sink>(
    p: &mut Parser<'_, S>,
    has_mods: &mut bool,
    has_qualifier: &mut bool,
) {
    if p.contextual_fn_modifier(0).is_none() || !p.is_fn_after_modifiers(1) {
        return;
    }
    *has_mods = true;
    while let Some((kind, modifier)) = p.contextual_fn_modifier(0) {
        let qualifier = modifier.is_verification();
        if qualifier && *has_qualifier {
            p.err_and_bump("expected at most one verification qualifier (`ghost`, `spec` or `proof`)");
        } else {
            *has_qualifier |= qualifier;
            p.bump_remap(kind);
        }
    }
}

/// Verified state-machine item (`machine Name { state Idle { on Ev => Next, } state Done; }`).
fn machine_def<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at_contextual_kw(MACHINE_KW));
    p.bump_remap(MACHINE_KW);
    name_r(p, ITEM_RECOVERY_SET);
    generic_params::opt_generic_param_list(p);
    generic_params::opt_where_clause(p);
    if p.at(L_CURLY) {
        if p.with_depth(machine_body).is_none() {
            depth_limit_error(p);
        }
    } else {
        p.error("expected `{`");
    }
    m.complete(p, MACHINE_DEF);
}

fn machine_body<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_CURLY));
    p.bump(L_CURLY);
    attributes::inner_attrs(p);
    while !p.at(EOF) && !p.at(R_CURLY) {
        let im = p.start();
        attributes::outer_attrs(p);
        if p.at_contextual_kw(STATE_KW) {
            machine_state(p, im);
            continue;
        }
        match opt_item(p, im, false, false) {
            Ok(()) => {}
            Err(im) => {
                im.abandon(p);
                p.err_and_bump("expected `state` or item inside `machine`");
            }
        }
    }
    p.expect_token(R_CURLY);
}

fn machine_state<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at_contextual_kw(STATE_KW));
    p.bump_remap(STATE_KW);
    name(p);
    if p.at(L_PAREN) {
        token_tree(p);
    }
    if p.eat(SEMICOLON) {
        // Terminal / unit state declaration (`state Closed;`).
    } else if p.at(L_CURLY) {
        p.bump(L_CURLY);
        while !p.at(EOF) && !p.at(R_CURLY) {
            machine_transition(p);
        }
        p.expect_token(R_CURLY);
    } else {
        p.error("expected `;` or `{`");
    }
    m.complete(p, MACHINE_STATE);
}

fn machine_transition<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    attributes::outer_attrs(p);
    let ate_on = p.eat_contextual_kw(ON_KW);
    if !p.at(IDENT) {
        if ate_on {
            p.error("expected transition event name");
            m.complete(p, MACHINE_TRANSITION);
        } else {
            m.abandon(p);
            p.err_and_bump("expected state transition");
        }
        return;
    }
    name(p);
    if p.at(L_PAREN) {
        token_tree(p);
    }
    if p.eat(IF_KW) {
        p.in_full(expressions::expr_no_struct);
    }
    if !p.eat(FAT_ARROW) && !p.eat(THIN_ARROW) {
        p.error("expected `=>` or `->` in state transition");
    }
    if p.at(IDENT) {
        name_ref(p);
    } else {
        p.error("expected target state name");
    }
    if p.at(L_CURLY) {
        p.in_full(expressions::block_expr);
    }
    let _ = p.eat(COMMA) || p.eat(SEMICOLON);
    m.complete(p, MACHINE_TRANSITION);
}

pub(super) fn at_using_clause<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(USING_KW) && matches!(p.nth(1), IDENT | MUT_KW | L_PAREN | L_CURLY)
}

/// A `using` clause with bare, parenthesized, or braced capability parameters.
fn opt_using_clause<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if !at_using_clause(p) {
        return false;
    }
    let m = p.start();
    p.bump_remap(USING_KW);
    p.in_full(|p| {
        let close = if p.eat(L_PAREN) {
            Some(R_PAREN)
        } else if using_brace(p) {
            p.bump(L_CURLY);
            Some(R_CURLY)
        } else {
            None
        };
        while !matches!(p.current(), EOF | L_CURLY | SEMICOLON | WHERE_KW)
            && close != Some(p.current())
            && !p.at(THIN_ARROW)
            && !verify::at_clause_kw(p, 0)
        {
            let pm = p.start();
            p.eat(MUT_KW);
            name(p);
            if close.is_some() {
                if !p.eat(COLON) {
                    p.error("expected `:`");
                }
            } else {
                p.expect_token(COLON);
            }
            types::type_no_bounds(p);
            pm.complete(p, USING_PARAM);
            if !p.eat(COMMA) {
                break;
            }
        }
        if let Some(close) = close {
            if !p.eat(close) {
                p.error(if close == R_PAREN { "expected `)`" } else { "expected `}`" });
            }
        }
    });
    m.complete(p, USING_CLAUSE);
    true
}

/// A nonempty capability list starts with a parameter, distinct from a function body.
fn using_brace<S: Sink>(p: &Parser<'_, S>) -> bool {
    if !p.at(L_CURLY) {
        return false;
    }
    let name = 1 + usize::from(p.nth_at(1, MUT_KW));
    p.nth_at(1, R_CURLY)
        || (p.nth_at(name, IDENT) && p.nth_at(name + 1, COLON) && !p.nth_at(name + 1, COLON2))
}

fn macro_call<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at(BANG));
    match macro_call_after_excl(p) {
        BlockLike::Block => (),
        BlockLike::NotBlock => {
            p.expect_token(SEMICOLON);
        }
    }
    m.complete(p, MACRO_CALL);
}

pub(super) fn macro_call_after_excl<S: Sink>(p: &mut Parser<'_, S>) -> BlockLike {
    p.expect_token(BANG);

    if p.at(L_CURLY) {
        token_tree(p);
        BlockLike::Block
    } else {
        if matches!(p.current(), L_PAREN | L_BRACK) {
            token_tree(p);
        } else {
            p.error("expected `{`, `[`, `(`");
        }
        BlockLike::NotBlock
    }
}

pub(crate) fn token_tree<S: Sink>(p: &mut Parser<'_, S>) {
    let closing = |kind: SyntaxKind| {
        if kind == L_CURLY {
            Some(R_CURLY)
        } else if kind == L_PAREN {
            Some(R_PAREN)
        } else if kind == L_BRACK {
            Some(R_BRACK)
        } else {
            None
        }
    };
    let Some(mut closing_paren_kind) = closing(p.current()) else {
        p.error("expected `{`, `[`, `(`");
        return;
    };
    let m = p.start();
    // Depth recovery can enter a token tree at an outline body. Its closing
    // brace is already inside this token, so never wait for another one.
    if p.at(L_CURLY) && p.at_contextual_kw(LAZY_BODY) {
        p.bump_lazy(BLOCK_EXPR, 1);
        m.complete(p, TOKEN_TREE);
        return;
    }
    p.bump_any();

    // Fast path: flat token tree (no nested delimiters) avoids touching the scratch shelf.
    while !p.at(EOF) && !p.at(closing_paren_kind) {
        let kind = p.current();
        if kind.is_l_delimiter() {
            break;
        } else if kind == R_CURLY {
            p.error("unmatched `}`");
            m.complete(p, TOKEN_TREE);
            return;
        } else if matches!(kind, R_PAREN | R_BRACK) {
            p.err_and_bump("unmatched brace");
        } else {
            p.bump_any();
        }
    }
    if !matches!(p.current(), L_CURLY | L_PAREN | L_BRACK) {
        p.close_token_tree_root(closing_paren_kind);
        m.complete(p, TOKEN_TREE);
        return;
    }

    let mut current_marker = m.into_raw();
    crate::scratch::with_u32s(|stack| {
        loop {
            while !p.at(EOF) && !p.at(closing_paren_kind) {
                if let Some(close) = closing(p.current()) {
                    if p.at(L_CURLY) && p.at_contextual_kw(LAZY_BODY) {
                        let body = p.start();
                        p.bump_lazy(BLOCK_EXPR, 1);
                        body.complete(p, TOKEN_TREE);
                        continue;
                    }
                    stack.push(current_marker);
                    stack.push(u32::from(u16::from(closing_paren_kind)));
                    closing_paren_kind = close;
                    current_marker = p.start().into_raw();
                    p.bump_any();
                    continue;
                }
                // Leave the brace for the nearest enclosing braced group.
                if p.at(R_CURLY) {
                    break;
                } else if matches!(p.current(), R_PAREN | R_BRACK) {
                    p.err_and_bump("unmatched brace");
                } else {
                    p.bump_any();
                }
            }
            if stack.is_empty() {
                p.close_token_tree_root(closing_paren_kind);
            } else {
                p.unwind_closer(closing_paren_kind);
            }
            Marker::from_raw(current_marker).complete(p, TOKEN_TREE);
            // Frames are always pushed in pairs, with the closer widened from u16.
            let Some(close_raw) = stack.pop() else { return };
            let (Ok(close), Some(marker)) = (u16::try_from(close_raw), stack.pop()) else {
                p.error("invalid token tree frame");
                return;
            };
            closing_paren_kind = SyntaxKind::from(close);
            current_marker = marker;
        }
    });
}
