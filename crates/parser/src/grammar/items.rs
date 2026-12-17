mod adt;
mod consts;
mod traits;
mod use_item;

pub(crate) use self::{
    adt::{record_field_list, variant_list},
    expressions::{match_arm_list, record_expr_field_list},
    traits::{trait_item, trait_item_list},
    use_item::use_tree_list,
};
use super::*;

// test mod_contents
// fn foo() {}
// macro_rules! foo {}
// foo::bar!();
// super::baz! {}
// struct S;
pub(super) fn mod_contents<S: Sink>(p: &mut Parser<'_, S>, stop_on_r_curly: bool) {
    attributes::inner_attrs(p);
    while !(p.at(EOF) || (p.at(T!['}']) && stop_on_r_curly)) {
        // We can set `is_in_extern=true`, because it only allows `safe fn`, and there is no ambiguity here.
        item_or_macro(p, stop_on_r_curly, true, false);
    }
}

pub(super) const ITEM_RECOVERY_SET: TokenSet = TokenSet::new(&[
    T![fn],
    T![struct],
    T![enum],
    T![impl],
    T![trait],
    T![const],
    T![async],
    T![unsafe],
    T![extern],
    T![static],
    T![let],
    T![mod],
    T![pub],
    T![crate],
    T![use],
    T![macro],
    T![;],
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
        && p.at_contextual_kw(T![comptime])
        && p.nth_at(1, T![for])
    {
        comptime_for_item(p, m);
        if stray_semicolon && p.at(T![;]) {
            p.err_and_bump(
                "expected item, found `;`\n\
                 consider removing this semicolon",
            );
        }
        return;
    }

    let m = match opt_item(p, m, is_in_extern, is_in_trait) {
        Ok(()) => {
            if stray_semicolon && p.at(T![;]) {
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
        if p.at(T![!]) {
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
    if kind == T!['{'] {
        error_block(p, "expected an item");
    } else if kind == T!['}'] && !stop_on_r_curly {
        let e = p.start();
        p.error("unmatched `}`");
        p.bump(T!['}']);
        e.complete(p, ERROR);
    } else if matches!(kind, EOF | T!['}']) {
        p.error("expected an item");
    } else if kind == T![let] {
        error_let_stmt(p, "expected an item");
    } else {
        p.err_and_bump("expected an item");
    }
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

    let mut has_mods = false;
    let mut has_extern = false;

    if p.at(T![impl])
        && p.nth(1) == T!['(']
        && ((matches!(p.nth(2), T![crate] | T![super] | T![self]) && p.nth(3) == T![')'])
            || p.nth(2) == T![in])
    {
        // test impl_restrictions
        // pub impl(crate) unsafe trait Foo {}
        // impl(in super::bar) trait Bar {}
        // impl () {}
        // impl (i32) {}
        let m = p.start();
        p.bump(T![impl]);
        if !opt_visibility_inner(p, false) {
            p.error("expected an impl restriction");
        }
        m.complete(p, IMPL_RESTRICTION);
        has_mods = true;
    }

    // A const closure (`const move |x| ..`, `const || ..`) is an expression, not an item.
    if at_const_closure(p) {
        return Err(m);
    }

    // `final fn` in a trait: a method no impl overrides (`#![feature(final_associated_functions)]`).
    if p.at(T![final]) && matches!(p.nth(1), T![fn] | T![const] | T![unsafe] | T![async] | T![extern])
    {
        p.bump(T![final]);
        has_mods = true;
    }

    // Both sides of the Rust modifiers share one verification qualifier.
    let mut has_qualifier = false;
    eat_fn_contextual_mods(p, &mut has_mods, &mut has_qualifier);

    // modifiers
    if p.at(T![const]) && p.nth(1) != T!['{'] && !at_comptime_block(p) {
        p.eat(T![const]);
        has_mods = true;
    }

    // test_err async_without_semicolon
    // fn foo() { let _ = async {} }
    if p.at(T![async])
        && (!matches!(p.nth(1), T!['{'] | T![gen] | T![move] | T![|])
            || matches!((p.nth(1), p.nth(2)), (T![gen], T![fn])))
    {
        p.eat(T![async]);
        has_mods = true;
    }

    // test_err gen_fn 2021
    // gen fn gen_fn() {}
    // async gen fn async_gen_fn() {}
    if p.at(T![gen]) && p.nth(1) == T![fn] {
        p.eat(T![gen]);
        has_mods = true;
    }

    // rustc's `parse_item_kind` reads `unsafe mod` as a module, which AST validation refuses.
    let is_unsafe_mod = !has_mods && p.at(T![unsafe]) && p.nth(1) == T![mod];

    // test_err unsafe_block_in_mod
    // fn foo(){} unsafe { } fn bar(){}
    if p.at(T![unsafe]) && p.nth(1) != T!['{'] {
        p.eat(T![unsafe]);
        has_mods = true;
    }

    // test safe_outside_of_extern
    // fn foo() { safe = true; }
    if is_in_extern && p.at_contextual_kw(T![safe]) && !p.nth_at(1, T![!]) && !p.nth_at(1, T![::]) {
        // test safe_macro_call
        // safe!(A);
        // safe::b!();
        p.eat_contextual_kw(T![safe]);
        has_mods = true;
    }

    if p.at(T![extern]) {
        has_extern = true;
        has_mods = true;
        abi(p);
    }
    if p.at_contextual_kw(T![auto]) && p.nth(1) == T![trait] {
        p.bump_remap(T![auto]);
        has_mods = true;
    }

    // test default_item
    // default impl T for Foo {}
    if p.at_contextual_kw(T![default]) {
        let next = p.nth(1);
        if matches!(next, T![fn] | T![type] | T![const] | T![impl])
            || (next == IDENT && p.contextual_fn_modifier(1).is_some() && p.is_fn_after_modifiers(2))
        {
            p.bump_remap(T![default]);
            has_mods = true;
        } else if next == T![unsafe] && matches!(p.nth(2), T![impl] | T![fn]) {
            // test default_unsafe_item
            // default unsafe impl T for Foo {
            //     default unsafe fn foo() {}
            // }
            p.bump_remap(T![default]);
            p.bump(T![unsafe]);
            has_mods = true;
        } else if next == T![async]
            && (p.nth_at(2, T![fn]) || (p.nth_at(2, T![unsafe]) && p.nth_at(3, T![fn])))
        {
            // test default_async_fn
            // impl T for Foo {
            //     default async fn foo() {}
            // }
            p.bump_remap(T![default]);
            p.bump(T![async]);

            // test default_async_unsafe_fn
            // impl T for Foo {
            //     default async unsafe fn foo() {}
            // }
            p.eat(T![unsafe]);
            has_mods = true;
        }
    }

    // Allow `const pure fn`, `unsafe pure fn`, `default pure fn`, `default comptime fn`, etc.
    eat_fn_contextual_mods(p, &mut has_mods, &mut has_qualifier);

    // items
    let kind = p.current();
    if kind == T![fn] {
        fn_(p, m, is_in_trait);
    } else if kind == T![mod] && is_unsafe_mod {
        // test unsafe_mod
        // unsafe mod m {}
        // pub unsafe mod n;
        mod_item(p, m);
    } else if kind == T![const] && p.nth(1) != T!['{'] && !at_comptime_block(p) {
        consts::konst(p, m);
    } else if kind == T![static] && matches!(p.nth(1), IDENT | T![_] | T![mut]) {
        consts::static_(p, m);
    } else if kind == T![trait] {
        traits::trait_(p, m);
    } else if kind == T![impl] {
        traits::impl_(p, m);
    } else if kind == T![type] && p.nth(1) == T![const] {
        consts::konst(p, m);
    } else if kind == T![type] {
        type_alias(p, m);
    } else if kind == T!['{'] && has_extern {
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

/// Whether `p` is at `const static {`, blaze's `const static { .. }` block
/// (`#![feature(blaze_comptime)]`): an expression, never an item's `const`.
fn at_comptime_block<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(T![const]) && p.nth(1) == T![static] && p.nth(2) == T!['{']
}

/// At `const` starting a closure, `const |x| ..`, `const || ..` or `const move ..`.
fn at_const_closure<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(T![const]) && matches!(p.nth(1), T![move] | T![|] | T![||])
}

fn opt_item_without_modifiers<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> Result<(), Marker> {
    let la = p.nth(1);
    let kind = p.current();
    if kind == T![extern] && la == T![crate] {
        extern_crate(p, m);
    } else if kind == T![use] {
        use_item::use_(p, m);
    } else if kind == T![mod] {
        mod_item(p, m);
    } else if kind == T![type] && la == T![const] {
        // test type_const
        // type const FOO: i32 = 2;
        consts::konst(p, m);
    } else if kind == T![type] {
        type_alias(p, m);
    } else if kind == T![struct] {
        adt::strukt(p, m);
    } else if kind == T![enum] {
        adt::enum_(p, m);
    } else if kind == IDENT && p.at_contextual_kw(T![union]) && la == IDENT {
        adt::union(p, m);
    } else if kind == IDENT
        && p.at_contextual_kw(T![machine])
        && la == IDENT
        && matches!(p.nth(2), T!['{'] | T![<])
    {
        machine_def(p, m);
    } else if kind == T![macro] {
        macro_def(p, m);
    } else if kind == IDENT && p.at_contextual_kw(T![macro_rules]) && la == BANG && p.nth_at(2, IDENT) {
        macro_rules(p, m);
    } else if kind == T![const]
        && matches!(la, IDENT | T![_] | T![mut])
        && !(p.contextual_fn_modifier(1).is_some() && p.is_fn_after_modifiers(2))
    {
        consts::konst(p, m);
    } else if kind == T![static] && matches!(la, IDENT | T![_] | T![mut]) {
        consts::static_(p, m);
    } else if kind == IDENT
        && p.at_contextual_kw(T![builtin])
        && la == T![#]
        && p.nth_at_contextual_kw(2, T![global_asm])
    {
        p.bump_remap(T![builtin]);
        p.bump(T![#]);
        p.bump_remap(T![global_asm]);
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
    p.bump(T![extern]);
    p.bump(T![crate]);

    name_ref_or_self(p);

    // test extern_crate_rename
    // extern crate foo as bar;
    // extern crate self as bar;
    opt_rename(p);
    p.expect_token(T![;]);
    m.complete(p, EXTERN_CRATE);
}

// test mod_item
// mod a;
pub(crate) fn mod_item<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(T![mod]);
    name(p);
    if p.at(T!['{']) {
        // test mod_item_curly
        // mod b { }
        item_list(p);
    } else if !p.eat(T![;]) {
        p.error("expected `;` or `{`");
    }
    m.complete(p, MODULE);
}

// test type_alias
// type Foo = Bar;
fn type_alias<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.bump(T![type]);

    assoc_name(p);

    // test type_item_type_params
    // type Result<T> = ();
    generic_params::opt_generic_param_list(p);

    if p.at(T![:]) {
        generic_params::bounds(p);
    }

    // test type_item_where_clause_deprecated
    // type Foo where Foo: Copy = ();
    generic_params::opt_where_clause(p);
    if p.eat(T![=]) {
        types::type_(p);
    }

    // test type_item_where_clause
    // type Foo = () where Foo: Copy;
    generic_params::opt_where_clause(p);

    p.expect_token(T![;]);
    m.complete(p, TYPE_ALIAS);
}

pub(crate) fn item_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['{']));
    let m = p.start_list(ITEM_LIST);
    p.bump(T!['{']);
    mod_contents(p, true);
    p.expect_token(T!['}']);
    m.complete(p, ITEM_LIST);
}

/// Parses an item/module-level `comptime for <binding> in <type_list_or_const> { <item>* }`
/// block (Blaze edition / `blaze_comptime` extension gated; reuses `FOR_EXPR` + `ITEM_LIST`).
fn comptime_for_item<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at_contextual_kw(T![comptime]) && p.nth_at(1, T![for]));
    p.bump_remap(T![comptime]);
    p.bump(T![for]);
    if p.at(IDENT) {
        name(p);
    } else if p.at(T![_]) {
        p.bump(T![_]);
    } else if p.at(T!['(']) {
        comptime_for_tuple_binding(p);
    } else {
        p.error("expected loop binding identifier after `comptime for`");
    }
    p.expect_token(T![in]);
    if p.at(T!['[']) {
        comptime_for_type_list(p);
    } else {
        p.in_full(expressions::expr_no_struct);
    }
    if p.at(T!['{']) {
        item_list(p);
    } else {
        p.error("expected `{`");
    }
    m.complete(p, FOR_EXPR);
}

/// Parses a tuple binding `(A, B, ...)` in `comptime for (A, B) in [(u8, i8), ...] { ... }`.
fn comptime_for_tuple_binding<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['(']));
    let m = p.start();
    p.bump(T!['(']);
    while !p.at(EOF) && !p.at(T![')']) && !p.at(T![in]) && !p.at(T!['{']) {
        if p.at(IDENT) {
            name(p);
        } else if p.at(T![_]) {
            p.bump(T![_]);
        } else {
            p.err_and_bump("expected type binding identifier in `comptime for` tuple pattern");
            continue;
        }
        if !p.at(T![')']) && !p.expect_token(T![,]) {
            break;
        }
    }
    p.expect_token(T![')']);
    m.complete(p, TUPLE_PAT);
}

/// Parses an inline compile-time type list `[Ty1, Ty2, ...]` in item-level `comptime for`.
fn comptime_for_type_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['[']));
    let m = p.start();
    p.bump(T!['[']);
    p.in_full(|p| {
        while !p.at(EOF) && !p.at(T![']']) {
            if p.at(T!['{'])
                && !(p.records_gate()
                    && (matches!(p.nth(1), T!['}'] | T![..] | T![-])
                        || (p.nth_at(1, IDENT) && p.nth_at(2, T![:]))))
            {
                break;
            }
            types::type_(p);
            if !p.at(T![']']) && !p.expect_token(T![,]) {
                break;
            }
        }
    });
    p.expect_token(T![']']);
    m.complete(p, ARRAY_EXPR);
}

pub(crate) fn extern_item_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['{']));
    let m = p.start_list(EXTERN_ITEM_LIST);
    p.bump(T!['{']);
    mod_contents(p, true);
    p.expect_token(T!['}']);
    m.complete(p, EXTERN_ITEM_LIST);
}

// test try_macro_rules 2015
// macro_rules! try { () => {} }
fn macro_rules<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at_contextual_kw(T![macro_rules]));
    p.bump_remap(T![macro_rules]);
    p.expect_token(T![!]);

    name(p);

    if matches!(p.current(), T!['['] | T!['(']) {
        // test macro_rules_non_brace
        // macro_rules! m ( ($i:ident) => {} );
        // macro_rules! m [ ($i:ident) => {} ];
        token_tree(p);
        p.expect_token(T![;]);
    } else if p.at(T!['{']) {
        token_tree(p);
    } else {
        p.error("expected `{`, `[`, `(`");
    }
    m.complete(p, MACRO_RULES);
}

// test macro_def
// macro m($i:ident) {}
fn macro_def<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    p.expect_token(T![macro]);
    name_r(p, ITEM_RECOVERY_SET);
    if p.at(T!['{']) {
        // test macro_def_curly
        // macro m { ($i:ident) => {} }
        token_tree(p);
    } else if p.at(T!['(']) {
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
    p.bump(T![fn]);

    assoc_name_r(p, ITEM_RECOVERY_SET);
    // test function_type_params
    // fn foo<T: Clone + Copy>(){}
    generic_params::opt_generic_param_list(p);

    if p.at(T!['(']) {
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
    while p.at(T![')']) | p.at(T![']']) | p.at(T![>]) {
        // recover from unbalanced return type brackets
        p.err_and_bump("expected a curly brace");
    }

    // Optional Blaze 2040 effect row: `! {Alloc, Fs, Net, Panic}` or `! E`.
    let had_effects = types::opt_effect_row(p);

    // `using alloc: Alloc, ...` or `using {}` capability clause (before or after `where`).
    let had_using = prefix_using || opt_using_clause(p);

    // test function_where_clause
    // fn foo<T>() where T: Copy {}
    generic_params::opt_where_clause(p);
    if !had_effects {
        types::opt_effect_row(p);
    }
    if !had_using {
        opt_using_clause(p);
    }
    // blaze_verify: `requires`, `recommends`, `ensures`, `decreases` (grammar/verify.rs).
    verify::fn_clauses(p);

    // test fn_decl
    // trait T { fn foo(); }
    if !p.eat(T![;]) {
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
    while let Some(kind) = p.contextual_fn_modifier(0) {
        let qualifier = matches!(kind, T![spec] | T![proof]);
        if qualifier && *has_qualifier {
            p.err_and_bump("expected at most one verification qualifier (`spec` or `proof`)");
        } else {
            *has_qualifier |= qualifier;
            p.bump_remap(kind);
        }
    }
}

/// Verified state-machine item (`machine Name { state Idle { on Ev => Next, } state Done; }`).
fn machine_def<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at_contextual_kw(T![machine]));
    p.bump_remap(T![machine]);
    name_r(p, ITEM_RECOVERY_SET);
    generic_params::opt_generic_param_list(p);
    generic_params::opt_where_clause(p);
    if p.at(T!['{']) {
        if p.with_depth(machine_body).is_none() {
            depth_limit_error(p);
        }
    } else {
        p.error("expected `{`");
    }
    m.complete(p, MACHINE_DEF);
}

fn machine_body<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['{']));
    p.bump(T!['{']);
    attributes::inner_attrs(p);
    while !p.at(EOF) && !p.at(T!['}']) {
        let im = p.start();
        attributes::outer_attrs(p);
        if p.at_contextual_kw(T![state]) {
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
    p.expect_token(T!['}']);
}

fn machine_state<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at_contextual_kw(T![state]));
    p.bump_remap(T![state]);
    name(p);
    if p.at(T!['(']) {
        token_tree(p);
    }
    if p.eat(T![;]) {
        // Terminal / unit state declaration (`state Closed;`).
    } else if p.at(T!['{']) {
        p.bump(T!['{']);
        while !p.at(EOF) && !p.at(T!['}']) {
            machine_transition(p);
        }
        p.expect_token(T!['}']);
    } else {
        p.error("expected `;` or `{`");
    }
    m.complete(p, MACHINE_STATE);
}

fn machine_transition<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    attributes::outer_attrs(p);
    let ate_on = p.eat_contextual_kw(T![on]);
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
    if p.at(T!['(']) {
        token_tree(p);
    }
    if p.eat(T![if]) {
        p.in_full(expressions::expr_no_struct);
    }
    if !p.eat(T![=>]) && !p.eat(T![->]) {
        p.error("expected `=>` or `->` in state transition");
    }
    if p.at(IDENT) {
        name_ref(p);
    } else {
        p.error("expected target state name");
    }
    if p.at(T!['{']) {
        p.in_full(expressions::block_expr);
    }
    let _ = p.eat(T![,]) || p.eat(T![;]);
    m.complete(p, MACHINE_TRANSITION);
}

pub(super) fn at_using_clause<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(T![using]) && matches!(p.nth(1), IDENT | T![mut] | T!['('] | T!['{'])
}

/// A `using` clause with bare, parenthesized, or braced capability parameters.
fn opt_using_clause<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if !at_using_clause(p) {
        return false;
    }
    let m = p.start();
    p.bump_remap(T![using]);
    p.in_full(|p| {
        let close = if p.eat(T!['(']) {
            Some(T![')'])
        } else if using_brace(p) {
            p.bump(T!['{']);
            Some(T!['}'])
        } else {
            None
        };
        while !matches!(p.current(), EOF | T!['{'] | T![;] | T![where])
            && close != Some(p.current())
            && !p.at(T![->])
            && !verify::at_clause_kw(p, 0)
        {
            let pm = p.start();
            p.eat(T![mut]);
            name(p);
            if close.is_some() {
                if !p.eat(T![:]) {
                    p.error("expected `:`");
                }
            } else {
                p.expect_token(T![:]);
            }
            types::type_no_bounds(p);
            pm.complete(p, USING_PARAM);
            if !p.eat(T![,]) {
                break;
            }
        }
        if let Some(close) = close {
            if !p.eat(close) {
                p.error(if close == T![')'] { "expected `)`" } else { "expected `}`" });
            }
        }
    });
    m.complete(p, USING_CLAUSE);
    true
}

/// A nonempty capability list starts with a parameter, distinct from a function body.
fn using_brace<S: Sink>(p: &Parser<'_, S>) -> bool {
    if !p.at(T!['{']) {
        return false;
    }
    let name = 1 + usize::from(p.nth_at(1, T![mut]));
    p.nth_at(1, T!['}'])
        || (p.nth_at(name, IDENT) && p.nth_at(name + 1, T![:]) && !p.nth_at(name + 1, T![::]))
}

fn macro_call<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    assert!(p.at(T![!]));
    match macro_call_after_excl(p) {
        BlockLike::Block => (),
        BlockLike::NotBlock => {
            p.expect_token(T![;]);
        }
    }
    m.complete(p, MACRO_CALL);
}

pub(super) fn macro_call_after_excl<S: Sink>(p: &mut Parser<'_, S>) -> BlockLike {
    p.expect_token(T![!]);

    if p.at(T!['{']) {
        token_tree(p);
        BlockLike::Block
    } else {
        if matches!(p.current(), T!['('] | T!['[']) {
            token_tree(p);
        } else {
            p.error("expected `{`, `[`, `(`");
        }
        BlockLike::NotBlock
    }
}

pub(crate) fn token_tree<S: Sink>(p: &mut Parser<'_, S>) {
    let closing = |kind: SyntaxKind| {
        if kind == T!['{'] {
            Some(T!['}'])
        } else if kind == T!['('] {
            Some(T![')'])
        } else if kind == T!['['] {
            Some(T![']'])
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
    if p.at(T!['{']) && p.at_contextual_kw(LAZY_BODY) {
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
        } else if kind == T!['}'] {
            p.error("unmatched `}`");
            m.complete(p, TOKEN_TREE);
            return;
        } else if matches!(kind, T![')'] | T![']']) {
            p.err_and_bump("unmatched brace");
        } else {
            p.bump_any();
        }
    }
    if !matches!(p.current(), T!['{'] | T!['('] | T!['[']) {
        p.close_token_tree_root(closing_paren_kind);
        m.complete(p, TOKEN_TREE);
        return;
    }

    let mut current_marker = m.into_raw();
    crate::scratch::with_u32s(|stack| {
        loop {
            while !p.at(EOF) && !p.at(closing_paren_kind) {
                if let Some(close) = closing(p.current()) {
                    if p.at(T!['{']) && p.at_contextual_kw(LAZY_BODY) {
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
                if p.at(T!['}']) {
                    break;
                } else if matches!(p.current(), T![')'] | T![']']) {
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
