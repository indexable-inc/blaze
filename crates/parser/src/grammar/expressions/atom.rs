use crate::grammar::types::type_;

use super::*;

// test expr_literals
// fn foo() {
//     let _ = true;
//     let _ = false;
//     let _ = 1;
//     let _ = 2.0;
//     let _ = b'a';
//     let _ = 'b';
//     let _ = "c";
//     let _ = r"d";
//     let _ = b"e";
//     let _ = br"f";
//     let _ = c"g";
//     let _ = cr"h";
// }
pub(crate) const LITERAL_FIRST: TokenSet = TokenSet::new(&[
    T![true],
    T![false],
    INT_NUMBER,
    FLOAT_NUMBER,
    BYTE,
    CHAR,
    STRING,
    BYTE_STRING,
    C_STRING,
]);

pub(crate) fn literal<S: Sink>(p: &mut Parser<'_, S>) -> Option<CompletedMarker> {
    if !p.at_ts(LITERAL_FIRST) {
        return None;
    }
    let m = p.start();
    if p.at_regex_string() {
        p.error("regex pattern literals (`re\"...\"`) are only valid in pattern position under a Blaze edition");
        p.bump_remap(REGEX_STRING);
    } else if p.at_f_string() {
        p.bump_remap(F_STRING);
    } else {
        p.bump_any();
    }
    Some(m.complete(p, LITERAL))
}

// E.g. for after the break in `if break {}`, this should not match
pub(super) const ATOM_EXPR_FIRST: TokenSet =
    LITERAL_FIRST.union(paths::PATH_FIRST).union(TokenSet::new(&[
        T!['('],
        T!['{'],
        T!['['],
        T![|],
        T![async],
        T![break],
        T![const],
        T![continue],
        T![do],
        T![gen],
        T![for],
        T![if],
        T![let],
        T![loop],
        T![match],
        T![move],
        T![return],
        T![become],
        T![static],
        T![try],
        T![unsafe],
        T![while],
        T![yield],
        LIFETIME_IDENT,
    ]));

pub(in crate::grammar) const EXPR_RECOVERY_SET: TokenSet =
    TokenSet::new(&[T!['}'], T![')'], T![']'], T![,]]);

pub(super) fn atom_expr<S: Sink>(
    p: &mut Parser<'_, S>,
    r: Restrictions,
) -> Option<(CompletedMarker, BlockLike)> {
    if let Some(m) = literal(p) {
        return Some((m, BlockLike::NotBlock));
    }
    if p.at_contextual_kw(T![builtin]) && p.nth_at(1, T![#]) {
        return Some((builtin_expr(p)?, BlockLike::NotBlock));
    }
    if p.at_contextual_kw(T![inline]) && p.nth_at(1, T![for]) {
        return Some((inline_for_expr(p, None), BlockLike::Block));
    }
    if !r.forbid_structs
        && p.at_contextual_kw(T![defer])
        && p.current_edition().at_least_2024()
        && p.nth(1) == T!['{']
        && !starts_record_literal(p)
    {
        return Some((defer_expr(p), BlockLike::Block));
    }
    if at_errdefer_expr(p, r) {
        return Some(errdefer_expr(p));
    }
    if at_with_numeric_expr(p) {
        return Some((with_numeric_expr(p), BlockLike::Block));
    }
    if !r.forbid_structs && at_with_expr(p) {
        return Some((with_expr(p), BlockLike::Block));
    }
    if at_compute_binder_expr(p) {
        return Some(compute_binder_expr(p));
    }
    if !r.forbid_structs
        && p.verification_enabled()
        && (p.at_contextual_kw(T![ghost]) || p.at_contextual_kw(T![proof]))
        && p.nth(1) == T!['{']
    {
        let m = p.start();
        if !p.eat_contextual_kw(T![ghost]) {
            p.bump_remap(T![proof]);
        }
        stmt_list(p);
        return Some((m.complete(p, BLOCK_EXPR), BlockLike::Block));
    }
    if paths::is_path_start(p) {
        let (mut cm, blocklike) = path_expr(p, r);
        if p.compute_enabled() && cm.kind() == PATH_EXPR {
            while p.at(T!['[']) && !p.at_fragment_start() {
                cm = compute_index_expr(p, cm);
            }
        }
        return Some((cm, blocklike));
    }
    let la = p.nth(1);
    let kind = p.current();
    let done = if kind == T!['('] {
        tuple_expr(p)
    } else if kind == T!['['] {
        array_expr(p)
    } else if kind == T![if] {
        if_expr(p)
    } else if kind == T![let] {
        let_expr(p, r)
    } else if kind == T![_] {
        // test destructuring_assignment_wildcard_pat
        // fn foo() {
        //     _ = 1;
        //     Some(_) = None;
        // }
        let m = p.start();
        p.bump(T![_]);
        m.complete(p, UNDERSCORE_EXPR)
    } else if kind == T![loop] {
        loop_expr(p, None)
    } else if kind == T![while] {
        while_expr(p, None)
    } else if kind == T![try] {
        // test try_macro_fallback 2015
        // fn foo() { try!(Ok(())); }
        try_block_expr(p, None)
    } else if kind == T![match] {
        match_expr(p)
    } else if kind == T![return] {
        return_expr(p)
    } else if kind == T![become] {
        become_expr(p)
    } else if kind == T![yield] {
        yield_expr(p)
    } else if kind == T![do] && p.nth_at_contextual_kw(1, T![yeet]) {
        yeet_expr(p)
    } else if kind == T![continue] {
        continue_expr(p)
    } else if kind == T![break] {
        break_expr(p, r)
    } else if kind == LIFETIME_IDENT && la == T![:] {
        labeled_expr(p)?
    } else if kind == T![const] && la == T![static] && p.nth(2) == T!['{'] {
        // `const static { .. }` (blaze's `#![feature(blaze_comptime)]`): a `const` block whose
        // body is evaluated with no const checking. No Rust program has it: rustc takes
        // `const static` only before a closure's `|`.
        let m = p.start();
        p.bump(T![const]);
        p.bump(T![static]);
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if matches!(kind, T![const] | T![unsafe] | T![async] | T![gen]) && la == T!['{'] {
        // test effect_blocks
        // fn f() { unsafe { } }
        // fn f() { const { } }
        // fn f() { async { } }
        // fn f() { async move { } }
        let m = p.start();
        p.bump_any();
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if kind == T![async] && la == T![gen] && p.nth(2) == T!['{'] {
        // test gen_blocks 2024
        // pub fn main() {
        //     gen { yield ""; };
        //     async gen { yield ""; };
        //     gen move { yield ""; };
        //     async gen move { yield ""; };
        // }
        let m = p.start();
        p.bump(T![async]);
        p.eat(T![gen]);
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if matches!(kind, T![async] | T![gen]) && la == T![move] && p.nth(2) == T!['{'] {
        let m = p.start();
        p.bump_any();
        p.bump(T![move]);
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if kind == T![async] && la == T![gen] && p.nth(2) == T![move] && p.nth(3) == T!['{'] {
        let m = p.start();
        p.bump(T![async]);
        p.bump(T![gen]);
        p.bump(T![move]);
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if kind == T![.] && la == T!['{'] && p.records_gate() {
        // An explicit record value, including forms that also have a block spelling.
        let m = p.start();
        p.bump(T![.]);
        record_expr_field_list(p);
        m.complete(p, RECORD_EXPR)
    } else if kind == T![.] && la == IDENT && p.enum_literals_gate() {
        // An inferred enum variant literal (`edition = "blaze-2026.11"` / `#![blaze::enum_literals]`):
        // `.Variant`, `.Variant(args...)`, `.Variant { fields... }`.
        // Leading `.` followed by an identifier only occurs at the start of an atom; postfix
        // field access (`expr.foo`), tuple indexing (`expr.0`), range operators (`..`, `..=`), and
        // dot-brace records (`.{ .. }`) never reach this arm.
        inferred_variant_expr(p, r)
    } else if kind == T!['{'] && at_record_value(p) {
        // blaze, under `#![blaze::records]`: `fn f() { open(p, { create: true, .. }); }`
        //
        // A record value: a struct literal's field list with no path before it.
        let m = p.start();
        record_expr_field_list(p);
        m.complete(p, RECORD_EXPR)
    } else if kind == T!['{'] {
        // test for_range_from
        // fn foo() {
        //    for x in 0 .. {
        //        break;
        //    }
        // }
        let m = p.start();
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if matches!(kind, T![const] | T![static] | T![async] | T![move] | T![|])
        || (kind == T![for] && la == T![<])
    {
        closure_expr(p)
    } else if kind == T![for] {
        for_expr(p, None)
    } else {
        p.err_and_bump("expected expression");
        return None;
    };
    let blocklike =
        if BlockLike::is_blocklike(done.kind()) { BlockLike::Block } else { BlockLike::NotBlock };
    Some((done, blocklike))
}

/// Parses `.Variant` (unit variant or tuple-variant callee for postfix `(...)`) or
/// `.Variant { fields... }` (struct variant when structs are permitted).
fn inferred_variant_expr<S: Sink>(p: &mut Parser<'_, S>, r: Restrictions) -> CompletedMarker {
    assert!(p.at(T![.]) && p.nth(1) == IDENT);
    let m = p.start();
    p.bump(T![.]);
    name_ref(p);
    if !r.forbid_structs && p.at(T!['{']) {
        record_expr_field_list(p);
        m.complete(p, RECORD_EXPR)
    } else {
        m.complete(p, PATH_EXPR)
    }
}

// test tuple_expr
// fn foo() {
//     ();
//     (1);
//     (1,);
// }
fn tuple_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T!['(']));
    let m = p.start();
    p.expect_token(T!['(']);

    let mut saw_comma = false;
    let mut saw_expr = false;

    while !p.at(EOF) && !p.at(T![')']) {
        // test_err tuple_expr_empty_expr
        // fn foo() {
        //     (,);
        //     (a, , b);
        // }
        if p.current() == T![,] {
            p.error("expected expression");
            p.bump(T![,]);
            saw_comma = true;
            continue;
        }

        saw_expr = true;

        // test tuple_attrs
        // const A: (i64, i64) = (1, #[cfg(test)] 2);
        if expr(p).is_none() {
            break;
        }

        if !p.at(T![')']) {
            saw_comma = true;
            p.expect_token(T![,]);
        }
    }
    p.expect_token(T![')']);
    m.complete(p, if saw_expr && !saw_comma { PAREN_EXPR } else { TUPLE_EXPR })
}

// test builtin_expr
// fn foo() {
//     builtin#asm("");
//     builtin#format_args("", 0, 1, a = 2 + 3, a + b);
//     builtin#offset_of(Foo, bar.baz.0);
//     builtin#cfg(any(true, x = "y"));
// }
fn builtin_expr<S: Sink>(p: &mut Parser<'_, S>) -> Option<CompletedMarker> {
    let m = p.start();
    p.bump_remap(T![builtin]);
    p.bump(T![#]);
    if p.eat_contextual_kw(T![offset_of]) {
        p.expect_token(T!['(']);
        type_(p);
        p.expect_token(T![,]);
        // Due to our incomplete handling of macro groups, especially
        // those with empty delimiters, we wrap `expr` fragments in
        // parentheses sometimes. Since `offset_of` is a macro, and takes
        // `expr`, the field names could be wrapped in parentheses.
        let wrapped_in_parens = p.eat(T!['(']);
        // test offset_of_parens
        // fn foo() {
        //     builtin#offset_of(Foo, (bar.baz.0));
        // }
        // A name refuses a `}` without bumping it: the `}` closes a block around the macro.
        while !p.at(EOF) && !p.at(T![')']) && !p.at(T!['}']) {
            // `0.1` is lexed as a float; whoever reads the name splits it.
            if p.at(FLOAT_NUMBER) {
                let m = p.start();
                p.bump_any();
                m.complete(p, NAME_REF);
                p.eat(T![.]);
                continue;
            }
            name_ref_mod_path_or_index(p);
            if !p.at(T![')']) {
                p.expect_token(T![.]);
            }
        }
        p.expect_token(T![')']);
        if wrapped_in_parens {
            p.expect_token(T![')']);
        }
        Some(m.complete(p, OFFSET_OF_EXPR))
    } else if p.eat_contextual_kw(T![format_args]) {
        // test format_args_named_arg_keyword
        // fn main() {
        //     builtin#format_args("{type}", type=1);
        // }
        p.expect_token(T!['(']);
        expr(p);
        if p.eat(T![,]) {
            while !p.at(EOF) && !p.at(T![')']) {
                let m = p.start();
                if p.current().is_any_identifier() && p.nth_at(1, T![=]) && !p.nth_at(2, T![=]) {
                    name_any_identifier(p);
                    p.bump(T![=]);
                }
                if expr(p).is_none() {
                    m.abandon(p);
                    break;
                }
                m.complete(p, FORMAT_ARGS_ARG);

                if !p.at(T![')']) {
                    p.expect_token(T![,]);
                }
            }
        }
        p.expect_token(T![')']);
        Some(m.complete(p, FORMAT_ARGS_EXPR))
    } else if p.eat_contextual_kw(T![asm])
        || p.eat_contextual_kw(T![global_asm])
        || p.eat_contextual_kw(T![naked_asm])
    {
        // test asm_kinds
        // fn foo() {
        //     builtin#asm("");
        //     builtin#global_asm("");
        //     builtin#naked_asm("");
        // }
        parse_asm_expr(p, m)
    } else if p.eat_contextual_kw(INCLUDE_BYTES_KW) {
        // Name the keyword directly. Passing `include_bytes` to a macro
        // would make code identity track a possible deferred host read.
        // test include_bytes
        // fn foo() { builtin # include_bytes }
        Some(m.complete(p, INCLUDE_BYTES_EXPR))
    } else if p.eat_contextual_kw(T![wrap_binder]) || p.eat_contextual_kw(T![unwrap_binder]) {
        // As rustc's `parse_expr_unsafe_binder_cast`: an expression, then a type after a comma
        // or nothing; no trailing comma.
        // test unsafe_binder_cast
        // fn foo() {
        //     builtin # wrap_binder(x);
        //     builtin # unwrap_binder(x, &u32);
        // }
        p.expect_token(T!['(']);
        expr(p);
        if p.eat(T![,]) {
            type_(p);
        }
        p.expect_token(T![')']);
        Some(m.complete(p, UNSAFE_BINDER_CAST_EXPR))
    } else if p.eat_contextual_kw(T![cfg]) {
        p.expect_token(T!['(']);
        attributes::cfg_predicate(p);
        p.eat(T![,]);
        p.expect_token(T![')']);
        Some(m.complete(p, CFG_PRED_EXPR))
    } else {
        p.error("expected a builtin expression after `builtin #`");
        m.complete(p, ERROR);
        None
    }
}

// test asm_expr
// fn foo() {
//     builtin#asm(
//         "mov {tmp}, {x}",
//         "shl {tmp}, 1",
//         "shl {x}, 2",
//         "add {x}, {tmp}",
//         x = inout(reg) x,
//         tmp = out(reg) _,
//     );
// }
pub(crate) fn parse_asm_expr<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> Option<CompletedMarker> {
    p.expect_token(T!['(']);
    if expr(p).is_none() && !p.at(T!['}']) {
        p.err_and_bump("expected asm template");
    }
    let mut allow_templates = true;
    // A `}` here closes a block around the `asm!`: every `{` inside it is an operand's.
    while !p.at(EOF) && !p.at(T![')']) && !p.at(T!['}']) {
        p.expect_token(T![,]);
        // accept trailing commas
        if p.at(T![')']) || p.at(T!['}']) {
            break;
        }

        let op_n = p.start();
        // test asm_piece_attr
        // builtin # global_asm("", #[cfg(false)] options())
        attributes::outer_attrs(p);

        // Parse clobber_abi
        if p.eat_contextual_kw(T![clobber_abi]) {
            parse_clobber_abi(p);
            op_n.complete(p, ASM_CLOBBER_ABI);
            allow_templates = false;
            continue;
        }

        // Parse options
        if p.eat_contextual_kw(T![options]) {
            parse_options(p);
            op_n.complete(p, ASM_OPTIONS);
            allow_templates = false;
            continue;
        }

        // Parse operand names
        if p.current().is_any_identifier() && p.nth_at(1, T![=]) {
            // test asm_keyword_name
            // fn foo() {
            //     builtin # asm("", fn = const 0);
            // }
            name_any_identifier(p);
            p.bump(T![=]);
            allow_templates = false;
        }

        let op = p.start();
        let dir_spec = p.start();
        if p.eat(T![in]) || p.eat_contextual_kw(T![out]) || p.eat_contextual_kw(T![lateout]) {
            dir_spec.complete(p, ASM_DIR_SPEC);
            parse_reg(p);
            let op_expr = p.start();
            expr(p);
            op_expr.complete(p, ASM_OPERAND_EXPR);
            op.complete(p, ASM_REG_OPERAND);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if p.eat_contextual_kw(T![inout]) || p.eat_contextual_kw(T![inlateout]) {
            dir_spec.complete(p, ASM_DIR_SPEC);
            parse_reg(p);
            let op_expr = p.start();
            expr(p);
            if p.eat(T![=>]) {
                expr(p);
            }
            op_expr.complete(p, ASM_OPERAND_EXPR);
            op.complete(p, ASM_REG_OPERAND);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if p.eat_contextual_kw(T![label]) {
            // test asm_label
            // fn foo() {
            //     builtin#asm("", label {});
            // }
            dir_spec.abandon(p);
            block_expr(p);
            op.complete(p, ASM_LABEL);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if p.eat(T![const]) {
            dir_spec.abandon(p);
            expr(p);
            op.complete(p, ASM_CONST);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if p.eat_contextual_kw(T![sym]) {
            // test asm_sym_paren
            // fn foo() {
            //     builtin#asm("", f = sym (foo::bar));
            // }
            dir_spec.abandon(p);
            if p.at(T!['(']) {
                p.bump(T!['(']);
                paths::type_path(p);
                p.expect_token(T![')']);
            } else {
                paths::type_path(p);
            }
            op.complete(p, ASM_SYM);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if allow_templates {
            dir_spec.abandon(p);
            op.abandon(p);
            // The attributes of a template are the template expression's.
            if expr_bp(p, Some(op_n), Restrictions::EXPR, 1).is_none() && !p.at(T!['}']) {
                p.err_and_bump("expected asm template");
            }
            continue;
        } else {
            dir_spec.abandon(p);
            op.abandon(p);
            op_n.abandon(p);

            // improves error recovery
            if p.at(T!['{']) {
                p.error("expected asm operand");
                // test_err bad_asm_expr
                // fn foo() {
                //     builtin#asm(
                //         label crashy = { return; }
                //     );
                // }
                expr(p);
            } else if p.at(T!['}']) {
                p.error("expected asm operand");
            } else {
                p.err_and_bump("expected asm operand");
            }

            if p.at(T!['}']) {
                break;
            }
            continue;
        };
        allow_templates = false;
    }
    p.expect_token(T![')']);
    Some(m.complete(p, ASM_EXPR))
}

fn parse_options<S: Sink>(p: &mut Parser<'_, S>) {
    p.expect_token(T!['(']);

    while !p.eat(T![')']) && !p.at(EOF) && !p.at(T!['}']) {
        const OPTIONS: &[SyntaxKind] = &[
            T![pure],
            T![nomem],
            T![readonly],
            T![preserves_flags],
            T![noreturn],
            T![nostack],
            T![may_unwind],
            T![att_syntax],
            T![raw],
        ];
        let m = p.start();
        if !OPTIONS.iter().any(|&syntax| p.eat_contextual_kw(syntax)) {
            p.err_and_bump("expected asm option");
            m.abandon(p);
            continue;
        }
        m.complete(p, ASM_OPTION);

        // Allow trailing commas
        if p.eat(T![')']) {
            break;
        }
        p.expect_token(T![,]);
    }
}

fn parse_clobber_abi<S: Sink>(p: &mut Parser<'_, S>) {
    p.expect_token(T!['(']);

    while !p.eat(T![')']) && !p.at(EOF) && !p.at(T!['}']) {
        if !p.expect_token(T![string]) {
            break;
        }

        // Allow trailing commas
        if p.eat(T![')']) {
            break;
        }
        p.expect_token(T![,]);
    }
}

fn parse_reg<S: Sink>(p: &mut Parser<'_, S>) {
    p.expect_token(T!['(']);
    if p.at_ts(PATH_NAME_REF_KINDS) {
        let m = p.start();
        name_ref_mod_path(p);
        m.complete(p, ASM_REG_SPEC);
    } else if p.at(T![string]) {
        let m = p.start();
        p.bump_any();
        m.complete(p, ASM_REG_SPEC);
    } else if p.at(T!['}']) {
        p.error("expected register name");
    } else {
        p.err_and_bump("expected register name");
    }
    p.expect_token(T![')']);
}

// test array_expr
// fn foo() {
//     [];
//     [1];
//     [1, 2,];
//     [1; 2];
// }
pub(in crate::grammar) fn array_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T!['[']));
    let m = p.start();

    let mut first = true;

    p.bump(T!['[']);
    while !p.at(EOF) && !p.at(T![']']) {
        // test array_attrs
        // const A: &[i64] = &[1, #[cfg(test)] 2];
        if expr(p).is_none() {
            break;
        }

        if first && p.eat(T![;]) {
            // A repeat count is required even when the next token is the closer.
            expr(p);
            break;
        }
        if !p.at(T![']']) && !p.expect_token(T![,]) {
            break;
        }
        first = false;
    }
    p.expect_token(T![']']);

    m.complete(p, ARRAY_EXPR)
}

// test lambda_expr
// fn foo() {
//     || ();
//     || -> i32 { 92 };
//     |x| x;
//     move |x: i32,| x;
//     async || {};
//     move || {};
//     async move || {};
//     static || {};
//     static move || {};
//     static async || {};
//     static async move || {};
//     for<'a> || {};
//     for<'a> move || {};
// }
fn closure_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(
        matches!(p.current(), T![const] | T![static] | T![async] | T![move] | T![|])
            || (p.at(T![for]) && p.nth(1) == T![<])
    );

    let m = p.start();

    // test closure_binder
    // fn main() { for<'a> || (); }
    if p.at(T![for]) {
        types::for_binder(p);
    }
    // test const_closure
    // fn main() { let cl = const || _ = 0; }
    p.eat(T![const]);
    p.eat(T![static]);
    p.eat(T![async]);
    p.eat(T![gen]);
    p.eat(T![move]);

    if !p.at(T![|]) {
        p.error("expected `|`");
        return m.complete(p, CLOSURE_EXPR);
    }
    params::param_list_closure(p);
    if opt_ret_type(p) {
        // test_err closure_ret_recovery
        // fn foo() { || -> A> { let x = 1; } }
        while p.at(T![>]) {
            // recover from unbalanced return type brackets
            p.err_and_bump("expected a curly brace");
        }
        // test lambda_ret_block
        // fn main() { || -> i32 { 92 }(); }
        block_expr(p);
    } else if p.at_ts(EXPR_FIRST) {
        // test closure_body_underscore_assignment
        // fn main() { || _ = 0; }
        expr(p);
    } else {
        p.error("expected expression");
    }
    m.complete(p, CLOSURE_EXPR)
}

// test if_expr
// fn foo() {
//     if true {};
//     if true {} else {};
//     if true {} else if false {} else {};
//     if S {};
//     if { true } { } else { };
// }
fn if_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![if]));
    let outer = p.start();
    p.bump(T![if]);
    expr_no_struct(p);
    block_expr(p);
    if !p.eat(T![else]) {
        return outer.complete(p, IF_EXPR);
    }
    if !p.at(T![if]) {
        block_expr(p);
        return outer.complete(p, IF_EXPR);
    }
    crate::scratch::with_u32s(|markers| {
        loop {
            let m = p.start();
            p.bump(T![if]);
            expr_no_struct(p);
            block_expr(p);
            markers.push(m.into_raw());
            if !p.eat(T![else]) {
                break;
            }
            if !p.at(T![if]) {
                block_expr(p);
                break;
            }
        }
        while let Some(raw) = markers.pop() {
            Marker::from_raw(raw).complete(p, IF_EXPR);
        }
    });
    outer.complete(p, IF_EXPR)
}

// test label
// fn foo() {
//     'a: loop {}
//     'b: while true {}
//     'c: for x in () {}
// }
fn label<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(LIFETIME_IDENT) && p.nth(1) == T![:]);
    let m = p.start();
    lifetime(p);
    p.bump_any();
    m.complete(p, LABEL);
}

/// A loop or block after a label (rustc's `parse_expr_labeled`); `None` after the error when
/// neither follows.
fn labeled_expr<S: Sink>(p: &mut Parser<'_, S>) -> Option<CompletedMarker> {
    let m = p.start();
    label(p);
    Some(if p.at(T![loop]) {
        loop_expr(p, Some(m))
    } else if p.at(T![for]) {
        for_expr(p, Some(m))
    } else if p.at(IDENT) && p.at_contextual_kw(T![inline]) && p.nth_at(1, T![for]) {
        inline_for_expr(p, Some(m))
    } else if p.at(T![while]) {
        while_expr(p, Some(m))
    } else if p.at(T!['{']) {
        // test labeled_block
        // fn f() { 'label: {}; }
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else {
        // test_err misplaced_label_err
        // fn main() {
        //     'loop: impl
        // }
        p.error("expected a loop or block");
        m.complete(p, ERROR);
        return None;
    })
}

// test loop_expr
// fn foo() {
//     loop {};
// }
fn loop_expr<S: Sink>(p: &mut Parser<'_, S>, m: Option<Marker>) -> CompletedMarker {
    assert!(p.at(T![loop]));
    let m = m.unwrap_or_else(|| p.start());
    p.bump(T![loop]);
    verify::loop_clauses(p);
    block_expr(p);
    m.complete(p, LOOP_EXPR)
}

// test while_expr
// fn foo() {
//     while true {};
//     while let Some(x) = it.next() {};
//     while { true } {};
// }
fn while_expr<S: Sink>(p: &mut Parser<'_, S>, m: Option<Marker>) -> CompletedMarker {
    assert!(p.at(T![while]));
    let m = m.unwrap_or_else(|| p.start());
    p.bump(T![while]);
    expr_no_struct(p);
    verify::loop_clauses(p);
    block_expr(p);
    m.complete(p, WHILE_EXPR)
}

fn inline_for_expr<S: Sink>(p: &mut Parser<'_, S>, m: Option<Marker>) -> CompletedMarker {
    let m = m.unwrap_or_else(|| p.start());
    p.bump_remap(T![inline]);
    for_expr(p, Some(m))
}

/// Use only the four raw tokens starting at the brace that incremental reparsing
/// compares. Prefer a field list for an outer attribute regardless of what follows it.
fn starts_record_literal<S: Sink>(p: &Parser<'_, S>) -> bool {
    if p.nth_at(2, T![..]) {
        // The two dots occupy offsets 2 and 3. Neither `..=` nor `..;` is an update.
        return !p.nth_at(2, T![..=]) && !p.nth_at(4, T![;]);
    }
    p.nth(2) == T!['}']
        || (p.nth(2) == T![#] && p.nth(3) == T!['['])
        || (matches!(p.nth(2), IDENT | INT_NUMBER)
            && (p.nth(3) == T![,] || (p.nth(3) == T![:] && !p.nth_at(3, T![::]))))
}

fn defer_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at_contextual_kw(T![defer]) && p.nth(1) == T!['{']);
    let m = p.start();
    p.bump_remap(T![defer]);
    block_expr(p);
    m.complete(p, DEFER_EXPR)
}

/// Whether `p` is positioned at a contextual Zig-style error-only cleanup expression:
/// `errdefer { ... }` or `errdefer <expr>`.
///
/// Leaves ordinary identifiers (`let errdefer = 1;`, `errdefer(x)`, `errdefer.foo`, `errdefer + 1`)
/// 100% untouched.
fn at_errdefer_expr<S: Sink>(p: &Parser<'_, S>, r: Restrictions) -> bool {
    if !p.at_contextual_kw(T![errdefer]) || !p.current_edition().at_least_2024() {
        return false;
    }
    let next = p.nth(1);
    if next == T!['{'] {
        return !r.forbid_structs && !starts_record_literal(p);
    }
    EXPR_FIRST.contains(next)
        && !matches!(
            next,
            T!['('] | T!['['] | T![.] | T![&] | T![*] | T![-] | T![:] | T![<] | T![|] | T![!]
        )
}

fn errdefer_expr<S: Sink>(p: &mut Parser<'_, S>) -> (CompletedMarker, BlockLike) {
    assert!(p.at_contextual_kw(T![errdefer]));
    let m = p.start();
    p.bump_remap(T![errdefer]);
    let blocklike = if p.at(T!['{']) {
        block_expr(p);
        BlockLike::Block
    } else {
        expr(p);
        BlockLike::NotBlock
    };
    (m.complete(p, ERRDEFER_EXPR), blocklike)
}

fn at_with_numeric_expr<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.numeric_enabled()
        && p.at_contextual_kw(T![with])
        && p.nth_at(1, IDENT)
        && p.nth_at(2, T!['('])
}

/// Lexical numeric contract block under `#![blaze::numeric]`:
/// - `with numeric(acc = f32, reassociate, fast_exp = ulp(2)) { ... }`
fn with_numeric_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(at_with_numeric_expr(p));
    let m = p.start();
    p.bump_remap(T![with]);
    name(p);
    p.bump(T!['(']);
    while !p.at(EOF) && !p.at(T![')']) && !p.at(T!['{']) {
        let bm = p.start();
        if !p.at(IDENT) {
            p.err_and_bump("expected numeric contract clause");
            bm.abandon(p);
            continue;
        }
        name(p);
        if p.eat(T![=]) {
            expr(p);
        }
        bm.complete(p, WITH_BINDING);
        if !p.eat(T![,]) {
            break;
        }
    }
    p.expect_token(T![')']);
    block_expr(p);
    m.complete(p, WITH_EXPR)
}

fn at_with_expr<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if !p.at_contextual_kw(T![with]) {
        return false;
    }
    let bare_plain = p.nth_at(1, IDENT) && p.nth_at(2, T![=]) && !p.nth_at(2, T![==]);
    let bare_mut = p.nth_at(1, T![mut])
        && p.nth_at(2, IDENT)
        && p.nth_at(3, T![=])
        && !p.nth_at(3, T![==]);
    let paren_plain = p.nth_at(1, T!['('])
        && p.nth_at(2, IDENT)
        && p.nth_at(3, T![=])
        && !p.nth_at(3, T![==]);
    let paren_mut = p.nth_at(1, T!['('])
        && p.nth_at(2, T![mut])
        && p.nth_at(3, IDENT)
        && p.nth_at(4, T![=])
        && !p.nth_at(4, T![==]);
    bare_plain || bare_mut || ((paren_plain || paren_mut) && p.after_paren(1) == T!['{'])
}

/// Scoped capability binding block:
/// - `with alloc = &my_arena, fs = &my_fs { ... }`
/// - `with(alloc = &my_arena, mut clock = &mut clk) { ... }`
fn with_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(at_with_expr(p));
    let m = p.start();
    p.bump_remap(T![with]);
    let paren = p.eat(T!['(']);
    while !p.at(EOF) && !(paren && p.at(T![')'])) && !(!paren && p.at(T!['{'])) {
        let bm = p.start();
        p.eat(T![mut]);
        name(p);
        if p.numeric_enabled()
            && !p.at(T![=])
            && (p.at(T![,]) || (paren && p.at(T![')'])) || (!paren && p.at(T!['{'])))
        {
            // Bare numeric contract flag (e.g. `with(acc = f32, reassociate) { ... }`).
        } else {
            p.expect_token(T![=]);
            if paren {
                expr(p);
            } else {
                expr_no_struct(p);
            }
        }
        bm.complete(p, WITH_BINDING);
        if !p.eat(T![,]) {
            break;
        }
    }
    if paren {
        p.expect_token(T![')']);
    }
    block_expr(p);
    m.complete(p, WITH_EXPR)
}

/// Comma-separated `[i: M, j: N]` index-binder list for pure parallel comprehensions
/// (`for [i: M, j: N] { ... }`) and algebraic reductions (`sum[k: K](...)`).
fn compute_index_binders<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['[']));
    p.bump(T!['[']);
    while !p.at(EOF) && !p.at(T![']']) && !p.at(T!['{']) {
        if !p.at(IDENT) {
            p.err_and_bump("expected index variable name");
            continue;
        }
        name(p);
        p.expect_token(T![:]);
        expr_no_struct(p);
        if !p.eat(T![,]) {
            break;
        }
    }
    p.expect_token(T![']']);
}

fn at_compute_binder_expr<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.compute_enabled()
        && p.at(IDENT)
        && p.nth_at(1, T!['['])
        && p.nth_at(2, IDENT)
        && p.nth_at(3, T![:])
        && !p.nth_at(3, T![::])
}

/// Structured compute binder expression under `#![blaze::compute]`:
/// - Algebraic reductions: `sum[k: K](a[i, k] * b[k, j])`, `max[j: N](scores[j])`,
///   `min[i: M, j: N](x[i, j])`, `prod[k: K](v[k])`
/// - Typed autodiff forms: `grad[p: Params](storm_ocean(p, t))`, `vjp[x: T](loss)`,
///   `jvp[x: T](f(x))`
/// - Structured stencil / spectral field comprehensions:
///   `stencil [x: W, z: H] { ... }`
fn compute_binder_expr<S: Sink>(p: &mut Parser<'_, S>) -> (CompletedMarker, BlockLike) {
    assert!(at_compute_binder_expr(p));
    let outer_m = p.start();
    let idx_m = p.start();
    let path_m = p.start();
    paths::expr_path(p);
    path_m.complete(p, PATH_EXPR);
    compute_index_binders(p);
    idx_m.complete(p, INDEX_EXPR);
    if p.at(T!['{']) {
        block_expr(p);
        (outer_m.complete(p, FOR_EXPR), BlockLike::Block)
    } else if p.at(T!['(']) {
        arg_list(p);
        (outer_m.complete(p, CALL_EXPR), BlockLike::NotBlock)
    } else {
        p.error("expected `(` or `{`");
        (outer_m.complete(p, CALL_EXPR), BlockLike::NotBlock)
    }
}

/// Multi-index tensor access under `#![blaze::compute]` (`a[i, k]`, `q[h, i, d]`); single-index
/// accesses (`a[i]`) produce the exact same `INDEX_EXPR` tree as plain Rust.
fn compute_index_expr<S: Sink>(p: &mut Parser<'_, S>, lhs: CompletedMarker) -> CompletedMarker {
    assert!(p.at(T!['[']));
    let m = lhs.precede(p);
    p.bump(T!['[']);
    expr(p);
    while p.eat(T![,]) {
        if p.at(T![']']) {
            break;
        }
        if expr(p).is_none() {
            break;
        }
    }
    p.expect_token(T![']']);
    m.complete(p, INDEX_EXPR)
}

// test for_expr
// fn foo() {
//     for x in [] {};
// }
fn for_expr<S: Sink>(p: &mut Parser<'_, S>, m: Option<Marker>) -> CompletedMarker {
    assert!(p.at(T![for]));
    let m = m.unwrap_or_else(|| p.start());
    p.bump(T![for]);
    if p.compute_enabled()
        && p.at(T!['['])
        && p.nth_at(1, IDENT)
        && p.nth_at(2, T![:])
        && !p.nth_at(2, T![::])
    {
        compute_index_binders(p);
        block_expr(p);
        return m.complete(p, FOR_EXPR);
    }
    // `for const f in fields_of::<T>() { .. }` (blaze's `#![feature(blaze_comptime)]`): no Rust
    // program has `const` here, so taking it changes none; lowering refuses it without the
    // feature.
    p.eat(T![const]);
    patterns::pattern(p);
    p.expect_token(T![in]);
    expr_no_struct(p);
    block_expr(p);
    m.complete(p, FOR_EXPR)
}

// test let_expr
// fn foo() {
//     if let Some(_) = None && true {}
//     while 1 == 5 && (let None = None) {}
// }
fn let_expr<S: Sink>(p: &mut Parser<'_, S>, r: Restrictions) -> CompletedMarker {
    let m = p.start();
    p.bump(T![let]);
    patterns::pattern(p);
    p.expect_token(T![=]);
    expr_let(p, r);
    m.complete(p, LET_EXPR)
}

// test match_expr
// fn foo() {
//     match () { };
//     match S {};
//     match { } { _ => () };
//     match { S {} } {};
// }
fn match_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![match]));
    let m = p.start();
    p.bump(T![match]);
    let r = Restrictions { forbid_structs: true, match_scrutinee: true, ..Restrictions::EXPR };
    expr_bp(p, None, r, 1);
    finish_match(p, m)
}

/// Prefix, dot and pipe matches all have one direct scrutinee and arm list.
pub(super) fn finish_match<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> CompletedMarker {
    if p.at(T!['{']) {
        match_arm_list(p);
    } else {
        p.error("expected `{`");
    }
    m.complete(p, MATCH_EXPR)
}

// test_err match_arms_recovery
// fn foo() {
//     match () {
//         _ => (),,
//         _ => ,
//         _ => (),
//          => (),
//         if true => (),
//         _ => (),
//         () if => (),
//     }
// }
pub(crate) fn match_arm_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['{']));
    let m = p.start();
    p.eat(T!['{']);

    // test match_arms_inner_attribute
    // fn foo() {
    //     match () {
    //         #![doc("Inner attribute")]
    //         #![doc("Can be")]
    //         #![doc("Stacked")]
    //         _ => (),
    //     }
    // }
    attributes::inner_attrs(p);

    while !p.at(EOF) && !p.at(T!['}']) {
        // Under `#![blaze::records]` a `{` here opens an arm's record pattern.
        if p.at(T!['{']) && !p.records_gate() {
            error_block(p, "expected match arm");
            continue;
        }
        if p.at(T![,]) {
            p.err_and_bump("expected pattern");
            continue;
        }
        match_arm(p);
    }
    p.expect_token(T!['}']);
    m.complete(p, MATCH_ARM_LIST);
}

// test match_arm
// fn foo() {
//     match () {
//         _ => (),
//         _ if Test > Test{field: 0} => (),
//         X | Y if Z => (),
//         | X | Y if Z => (),
//         | X => (),
//     };
// }
fn match_arm<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    // test match_arms_outer_attributes
    // fn foo() {
    //     match () {
    //         #[cfg(feature = "some")]
    //         _ => (),
    //         #[cfg(feature = "other")]
    //         _ => (),
    //         #[cfg(feature = "many")]
    //         #[cfg(feature = "attributes")]
    //         #[cfg(feature = "before")]
    //         _ => (),
    //     }
    // }
    attributes::outer_attrs(p);

    p.with_typed_pats(true, |p| patterns::pattern_top_r(p, TokenSet::new(&[T![=], T![if]])));
    if p.at(T![if]) {
        match_guard(p);
    }
    p.expect_token(T![=>]);
    if p.eat(T![,]) {
        p.error("expected expression");
    } else {
        let blocklike = match match_arm_expr(p) {
            Some((_, blocklike)) => blocklike,
            None => BlockLike::NotBlock,
        };

        // test match_arms_commas
        // fn foo() {
        //     match () {
        //         _ => (),
        //         _ => {}
        //         _ => ()
        //     }
        // }
        if !p.eat(T![,]) && !blocklike.is_block() && !p.at(T!['}']) {
            p.error("expected `,`");
        }
    }
    m.complete(p, MATCH_ARM);
}

// test match_guard
// fn foo() {
//     match () {
//         _ if foo => (),
//         _ if let foo = bar => (),
//     }
// }
fn match_guard<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![if]));
    let m = p.start();
    p.bump(T![if]);
    if p.at(T![=]) {
        p.error("expected expression");
    } else {
        // test guard_let_struct
        // fn foo() {
        //     match () {
        //         () if let Foo {} = Foo {} => {}
        //     }
        // }
        expr(p);
    }
    m.complete(p, MATCH_GUARD)
}

// test block
// fn a() {}
// fn b() { let _ = 1; }
// fn c() { 1; 2; }
// fn d() { 1; 2 }
pub(crate) fn block_expr<S: Sink>(p: &mut Parser<'_, S>) {
    if !p.at(T!['{']) {
        p.error("expected a block");
        return;
    }
    let m = p.start();
    stmt_list(p);
    m.complete(p, BLOCK_EXPR);
}

/// `const { .. }` where the grammar asks for one outside an expression: a where clause's
/// const condition. The same `BLOCK_EXPR` an expression's `const { .. }` is.
pub(crate) fn const_block<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T![const]) && p.nth_at(1, T!['{']));
    let m = p.start();
    p.bump(T![const]);
    stmt_list(p);
    m.complete(p, BLOCK_EXPR);
}

fn stmt_list<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T!['{']));
    let m = p.start();
    p.bump(T!['{']);
    expr_block_contents(p);
    p.expect_token(T!['}']);
    m.complete(p, STMT_LIST)
}

// test return_expr
// fn foo() {
//     return;
//     return 92;
// }
fn return_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![return]));
    let m = p.start();
    p.bump(T![return]);
    if p.at_ts(EXPR_FIRST) {
        // test return_attr
        // fn foo() {
        //     return #[attr] 1;
        // }
        expr(p);
    }
    m.complete(p, RETURN_EXPR)
}

// test become_expr
// fn foo() {
//     become foo();
// }
fn become_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![become]));
    let m = p.start();
    p.bump(T![become]);
    expr(p);
    m.complete(p, BECOME_EXPR)
}

// test yield_expr
// fn foo() {
//     yield;
//     yield 1;
// }
fn yield_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![yield]));
    let m = p.start();
    p.bump(T![yield]);
    if p.at_ts(EXPR_FIRST) {
        expr(p);
    }
    m.complete(p, YIELD_EXPR)
}

// test yeet_expr
// fn foo() {
//     do yeet;
//     do yeet 1
// }
fn yeet_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![do]));
    assert!(p.nth_at_contextual_kw(1, T![yeet]));
    let m = p.start();
    p.bump(T![do]);
    p.bump_remap(T![yeet]);
    if p.at_ts(EXPR_FIRST) {
        expr(p);
    }
    m.complete(p, YEET_EXPR)
}

// test continue_expr
// fn foo() {
//     loop {
//         continue;
//         continue 'l;
//     }
// }
fn continue_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![continue]));
    let m = p.start();
    p.bump(T![continue]);
    if p.at(LIFETIME_IDENT) {
        lifetime(p);
    }
    m.complete(p, CONTINUE_EXPR)
}

// test break_expr
// fn foo() {
//     loop {
//         break;
//         break 'l;
//         break 92;
//         break 'l 92;
//     }
// }
fn break_expr<S: Sink>(p: &mut Parser<'_, S>, r: Restrictions) -> CompletedMarker {
    assert!(p.at(T![break]));
    let m = p.start();
    p.bump(T![break]);
    // rustc's `parse_expr_break`: `break 'a: loop {}` breaks with the labeled loop as its value,
    // and the error ends where the value does.
    if p.at(LIFETIME_IDENT) && p.nth(1) == T![:] && !p.nth_at(1, T![::]) {
        if labeled_expr(p).is_some() {
            p.error(
                "parentheses are required around this expression to avoid confusion with a labeled break expression",
            );
        }
        return m.complete(p, BREAK_EXPR);
    }
    if p.at(LIFETIME_IDENT) {
        lifetime(p);
    }
    // test break_ambiguity
    // fn foo(){
    //     if break {}
    //     while break {}
    //     for i in break {}
    //     match break {}
    // }
    if p.at_ts(EXPR_FIRST) && !(r.forbid_structs && p.at(T!['{'])) {
        expr(p);
    }
    m.complete(p, BREAK_EXPR)
}

// test try_block_expr
// fn foo() {
//     let _ = try {};
//     let _ = try bikeshed T<U> {};
// }
fn try_block_expr<S: Sink>(p: &mut Parser<'_, S>, m: Option<Marker>) -> CompletedMarker {
    assert!(p.at(T![try]));
    let m = m.unwrap_or_else(|| p.start());
    let try_modifier = p.start();
    p.bump(T![try]);
    if p.eat_contextual_kw(T![bikeshed]) {
        type_(p);
    }
    try_modifier.complete(p, TRY_BLOCK_MODIFIER);
    if p.at(T!['{']) {
        stmt_list(p);
    } else {
        p.error("expected a block");
    }
    m.complete(p, BLOCK_EXPR)
}
