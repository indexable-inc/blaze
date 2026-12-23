use crate::grammar::types::type_;

use super::{
    EXPR_FIRST, Restrictions, arg_list, at_record_value, expr, expr_block_contents, expr_bp,
    expr_let, expr_no_struct, match_arm_expr, path_expr, record_expr_field_list,
};
use crate::grammar::{
    BlockLike, CompletedMarker, Marker, PATH_NAME_REF_KINDS, Parser, Sink, SyntaxKind, TokenSet,
    attributes, error_block, lifetime, name, name_any_identifier, name_ref_mod_path,
    name_ref_mod_path_or_index, opt_ret_type, params, paths, patterns, types, verify,
};
use crate::SyntaxKind::{
    AMP, ARRAY_EXPR, ASM_CLOBBER_ABI, ASM_CONST, ASM_DIR_SPEC, ASM_EXPR, ASM_KW, ASM_LABEL,
    ASM_OPERAND_EXPR, ASM_OPERAND_NAMED, ASM_OPTION, ASM_OPTIONS, ASM_REG_OPERAND, ASM_REG_SPEC,
    ASM_SYM, ASYNC_KW, ATT_SYNTAX_KW, BANG, BECOME_EXPR, BECOME_KW, BIKESHED_KW, BLOCK_EXPR,
    BREAK_EXPR, BREAK_KW, BUILTIN_KW, BYTE, BYTE_STRING, CALL_EXPR, CFG_KW, CFG_PRED_EXPR, CHAR,
    CLOBBER_ABI_KW, CLOSURE_EXPR, COLON, COLON2, COMMA, CONST_KW, CONTINUE_EXPR, CONTINUE_KW,
    C_STRING, DEFER_EXPR, DEFER_KW, DOT, DOT2, DOT2EQ, DO_KW, ELSE_KW, EOF, EQ, EQ2, ERRDEFER_EXPR,
    ERRDEFER_KW, ERROR, FALSE_KW, FAT_ARROW, FLOAT_NUMBER, FORMAT_ARGS_ARG, FORMAT_ARGS_EXPR,
    FORMAT_ARGS_KW, FOR_EXPR, FOR_KW, GEN_KW, GHOST_KW, GLOBAL_ASM_KW, IDENT, IF_EXPR, IF_KW,
    INCLUDE_BYTES_EXPR, INCLUDE_BYTES_KW, INDEX_EXPR, INLATEOUT_KW, INLINE_KW, INOUT_KW, INT_NUMBER,
    IN_KW, LABEL, LABEL_KW, LATEOUT_KW, LET_EXPR, LET_KW, LIFETIME_IDENT, LITERAL, LOOP_EXPR,
    LOOP_KW, L_ANGLE, L_BRACK, L_CURLY, L_PAREN, MATCH_ARM, MATCH_ARM_LIST, MATCH_EXPR, MATCH_GUARD,
    MATCH_KW, MAY_UNWIND_KW, MINUS, MOVE_KW, MUT_KW, NAKED_ASM_KW, NAME_REF, NOMEM_KW, NORETURN_KW,
    NOSTACK_KW, OFFSET_OF_EXPR, OFFSET_OF_KW, OPTIONS_KW, OUT_KW, PAREN_EXPR, PATH_EXPR, PIPE,
    POUND, PRESERVES_FLAGS_KW, PROOF_KW, PURE_KW, RAW_KW, READONLY_KW, RECORD_EXPR, REGEX_STRING,
    RETURN_EXPR, RETURN_KW, R_ANGLE, R_BRACK, R_CURLY, R_PAREN, SEMICOLON, STAR, STATIC_KW,
    STMT_LIST, STRING, SYM_KW, TRUE_KW, TRY_BLOCK_MODIFIER, TRY_KW, TUPLE_EXPR, UNDERSCORE,
    UNDERSCORE_EXPR, UNSAFE_BINDER_CAST_EXPR, UNSAFE_KW, UNWRAP_BINDER_KW, WHILE_EXPR, WHILE_KW,
    WITH_BINDING, WITH_EXPR, WITH_KW, WRAP_BINDER_KW, YEET_EXPR, YEET_KW, YIELD_EXPR, YIELD_KW,
};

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
    TRUE_KW,
    FALSE_KW,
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
    } else {
        p.bump_any();
    }
    Some(m.complete(p, LITERAL))
}

// E.g. for after the break in `if break {}`, this should not match
pub(super) const ATOM_EXPR_FIRST: TokenSet =
    LITERAL_FIRST.union(paths::PATH_FIRST).union(TokenSet::new(&[
        L_PAREN,
        L_CURLY,
        L_BRACK,
        PIPE,
        ASYNC_KW,
        BREAK_KW,
        CONST_KW,
        CONTINUE_KW,
        DO_KW,
        GEN_KW,
        FOR_KW,
        IF_KW,
        LET_KW,
        LOOP_KW,
        MATCH_KW,
        MOVE_KW,
        RETURN_KW,
        BECOME_KW,
        STATIC_KW,
        TRY_KW,
        UNSAFE_KW,
        WHILE_KW,
        YIELD_KW,
        LIFETIME_IDENT,
    ]));

pub(in crate::grammar) const EXPR_RECOVERY_SET: TokenSet =
    TokenSet::new(&[R_CURLY, R_PAREN, R_BRACK, COMMA]);

pub(super) fn atom_expr<S: Sink>(
    p: &mut Parser<'_, S>,
    r: Restrictions,
) -> Option<(CompletedMarker, BlockLike)> {
    if let Some(m) = literal(p) {
        return Some((m, BlockLike::NotBlock));
    }
    if p.at_contextual_kw(BUILTIN_KW) && p.nth_at(1, POUND) {
        return Some((builtin_expr(p)?, BlockLike::NotBlock));
    }
    if p.at_contextual_kw(INLINE_KW) && p.nth_at(1, FOR_KW) {
        return Some((inline_for_expr(p, None), BlockLike::Block));
    }
    if !r.forbid_structs
        && p.at_contextual_kw(DEFER_KW)
        && p.current_edition().at_least_2024()
        && p.nth(1) == L_CURLY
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
        && (p.at_contextual_kw(GHOST_KW) || p.at_contextual_kw(PROOF_KW))
        && p.nth(1) == L_CURLY
    {
        let m = p.start();
        if !p.eat_contextual_kw(GHOST_KW) {
            p.bump_remap(PROOF_KW);
        }
        stmt_list(p);
        return Some((m.complete(p, BLOCK_EXPR), BlockLike::Block));
    }
    if paths::is_path_start(p) {
        let (mut cm, blocklike) = path_expr(p, r);
        if p.compute_enabled() && cm.kind() == PATH_EXPR {
            while p.at(L_BRACK) && !p.at_fragment_start() {
                cm = compute_index_expr(p, cm);
            }
        }
        return Some((cm, blocklike));
    }
    let la = p.nth(1);
    let kind = p.current();
    let done = if kind == L_PAREN {
        tuple_expr(p)
    } else if kind == L_BRACK {
        array_expr(p)
    } else if kind == IF_KW {
        if_expr(p)
    } else if kind == LET_KW {
        let_expr(p, r)
    } else if kind == UNDERSCORE {
        // test destructuring_assignment_wildcard_pat
        // fn foo() {
        //     _ = 1;
        //     Some(_) = None;
        // }
        let m = p.start();
        p.bump(UNDERSCORE);
        m.complete(p, UNDERSCORE_EXPR)
    } else if kind == LOOP_KW {
        loop_expr(p, None)
    } else if kind == WHILE_KW {
        while_expr(p, None)
    } else if kind == TRY_KW {
        // test try_macro_fallback 2015
        // fn foo() { try!(Ok(())); }
        try_block_expr(p, None)
    } else if kind == MATCH_KW {
        match_expr(p)
    } else if kind == RETURN_KW {
        return_expr(p)
    } else if kind == BECOME_KW {
        become_expr(p)
    } else if kind == YIELD_KW {
        yield_expr(p)
    } else if kind == DO_KW && p.nth_at_contextual_kw(1, YEET_KW) {
        yeet_expr(p)
    } else if kind == CONTINUE_KW {
        continue_expr(p)
    } else if kind == BREAK_KW {
        break_expr(p, r)
    } else if kind == LIFETIME_IDENT && la == COLON {
        labeled_expr(p)?
    } else if kind == CONST_KW && la == STATIC_KW && p.nth(2) == L_CURLY {
        // `const static { .. }` (blaze's `#![feature(blaze_comptime)]`): a `const` block whose
        // body is evaluated with no const checking. No Rust program has it: rustc takes
        // `const static` only before a closure's `|`.
        let m = p.start();
        p.bump(CONST_KW);
        p.bump(STATIC_KW);
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if kind == UNSAFE_KW && la == L_PAREN && p.blaze_enabled_at(0) {
        let m = p.start();
        p.bump(UNSAFE_KW);
        crate::grammar::items::hazard_list(p);
        if p.at(L_CURLY) {
            stmt_list(p);
        } else {
            p.error("expected a block after scoped unsafe");
        }
        m.complete(p, BLOCK_EXPR)
    } else if matches!(kind, CONST_KW | UNSAFE_KW | ASYNC_KW | GEN_KW) && la == L_CURLY {
        // test effect_blocks
        // fn f() { unsafe { } }
        // fn f() { const { } }
        // fn f() { async { } }
        // fn f() { async move { } }
        let m = p.start();
        p.bump_any();
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if kind == ASYNC_KW && la == GEN_KW && p.nth(2) == L_CURLY {
        // test gen_blocks 2024
        // pub fn main() {
        //     gen { yield ""; };
        //     async gen { yield ""; };
        //     gen move { yield ""; };
        //     async gen move { yield ""; };
        // }
        let m = p.start();
        p.bump(ASYNC_KW);
        p.eat(GEN_KW);
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if matches!(kind, ASYNC_KW | GEN_KW) && la == MOVE_KW && p.nth(2) == L_CURLY {
        let m = p.start();
        p.bump_any();
        p.bump(MOVE_KW);
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if kind == ASYNC_KW && la == GEN_KW && p.nth(2) == MOVE_KW && p.nth(3) == L_CURLY {
        let m = p.start();
        p.bump(ASYNC_KW);
        p.bump(GEN_KW);
        p.bump(MOVE_KW);
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if kind == DOT && la == L_CURLY && p.records_gate() {
        // An explicit record value, including forms that also have a block spelling.
        let m = p.start();
        p.bump(DOT);
        record_expr_field_list(p);
        m.complete(p, RECORD_EXPR)
    } else if kind == L_CURLY && at_record_value(p) {
        // blaze, under `#![blaze::records]`: `fn f() { open(p, { create: true, .. }); }`
        //
        // A record value: a struct literal's field list with no path before it.
        let m = p.start();
        record_expr_field_list(p);
        m.complete(p, RECORD_EXPR)
    } else if kind == L_CURLY {
        // test for_range_from
        // fn foo() {
        //    for x in 0 .. {
        //        break;
        //    }
        // }
        let m = p.start();
        stmt_list(p);
        m.complete(p, BLOCK_EXPR)
    } else if matches!(kind, CONST_KW | STATIC_KW | ASYNC_KW | MOVE_KW | PIPE)
        || (kind == FOR_KW && la == L_ANGLE)
    {
        closure_expr(p)
    } else if kind == FOR_KW {
        for_expr(p, None)
    } else {
        p.err_and_bump("expected expression");
        return None;
    };
    let blocklike =
        if BlockLike::is_blocklike(done.kind()) { BlockLike::Block } else { BlockLike::NotBlock };
    Some((done, blocklike))
}

// test tuple_expr
// fn foo() {
//     ();
//     (1);
//     (1,);
// }
fn tuple_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(L_PAREN));
    let m = p.start();
    p.expect_token(L_PAREN);

    let mut saw_comma = false;
    let mut saw_expr = false;

    while !p.at(EOF) && !p.at(R_PAREN) {
        // test_err tuple_expr_empty_expr
        // fn foo() {
        //     (,);
        //     (a, , b);
        // }
        if p.current() == COMMA {
            p.error("expected expression");
            p.bump(COMMA);
            saw_comma = true;
            continue;
        }

        saw_expr = true;

        // test tuple_attrs
        // const A: (i64, i64) = (1, #[cfg(test)] 2);
        if expr(p).is_none() {
            break;
        }

        if !p.at(R_PAREN) {
            saw_comma = true;
            p.expect_token(COMMA);
        }
    }
    p.expect_token(R_PAREN);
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
    p.bump_remap(BUILTIN_KW);
    p.bump(POUND);
    if p.eat_contextual_kw(OFFSET_OF_KW) {
        p.expect_token(L_PAREN);
        type_(p);
        p.expect_token(COMMA);
        // Due to our incomplete handling of macro groups, especially
        // those with empty delimiters, we wrap `expr` fragments in
        // parentheses sometimes. Since `offset_of` is a macro, and takes
        // `expr`, the field names could be wrapped in parentheses.
        let wrapped_in_parens = p.eat(L_PAREN);
        // test offset_of_parens
        // fn foo() {
        //     builtin#offset_of(Foo, (bar.baz.0));
        // }
        // A name refuses a `}` without bumping it: the `}` closes a block around the macro.
        while !p.at(EOF) && !p.at(R_PAREN) && !p.at(R_CURLY) {
            // `0.1` is lexed as a float; whoever reads the name splits it.
            if p.at(FLOAT_NUMBER) {
                let m = p.start();
                p.bump_any();
                m.complete(p, NAME_REF);
                p.eat(DOT);
                continue;
            }
            name_ref_mod_path_or_index(p);
            if !p.at(R_PAREN) {
                p.expect_token(DOT);
            }
        }
        p.expect_token(R_PAREN);
        if wrapped_in_parens {
            p.expect_token(R_PAREN);
        }
        Some(m.complete(p, OFFSET_OF_EXPR))
    } else if p.eat_contextual_kw(FORMAT_ARGS_KW) {
        // test format_args_named_arg_keyword
        // fn main() {
        //     builtin#format_args("{type}", type=1);
        // }
        p.expect_token(L_PAREN);
        expr(p);
        if p.eat(COMMA) {
            while !p.at(EOF) && !p.at(R_PAREN) {
                let m = p.start();
                if p.current().is_any_identifier() && p.nth_at(1, EQ) && !p.nth_at(2, EQ) {
                    name_any_identifier(p);
                    p.bump(EQ);
                }
                if expr(p).is_none() {
                    m.abandon(p);
                    break;
                }
                m.complete(p, FORMAT_ARGS_ARG);

                if !p.at(R_PAREN) {
                    p.expect_token(COMMA);
                }
            }
        }
        p.expect_token(R_PAREN);
        Some(m.complete(p, FORMAT_ARGS_EXPR))
    } else if p.eat_contextual_kw(ASM_KW)
        || p.eat_contextual_kw(GLOBAL_ASM_KW)
        || p.eat_contextual_kw(NAKED_ASM_KW)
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
    } else if p.eat_contextual_kw(WRAP_BINDER_KW) || p.eat_contextual_kw(UNWRAP_BINDER_KW) {
        // As rustc's `parse_expr_unsafe_binder_cast`: an expression, then a type after a comma
        // or nothing; no trailing comma.
        // test unsafe_binder_cast
        // fn foo() {
        //     builtin # wrap_binder(x);
        //     builtin # unwrap_binder(x, &u32);
        // }
        p.expect_token(L_PAREN);
        expr(p);
        if p.eat(COMMA) {
            type_(p);
        }
        p.expect_token(R_PAREN);
        Some(m.complete(p, UNSAFE_BINDER_CAST_EXPR))
    } else if p.eat_contextual_kw(CFG_KW) {
        p.expect_token(L_PAREN);
        attributes::cfg_predicate(p);
        p.eat(COMMA);
        p.expect_token(R_PAREN);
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
    p.expect_token(L_PAREN);
    if expr(p).is_none() && !p.at(R_CURLY) {
        p.err_and_bump("expected asm template");
    }
    let mut allow_templates = true;
    // A `}` here closes a block around the `asm!`: every `{` inside it is an operand's.
    while !p.at(EOF) && !p.at(R_PAREN) && !p.at(R_CURLY) {
        p.expect_token(COMMA);
        // accept trailing commas
        if p.at(R_PAREN) || p.at(R_CURLY) {
            break;
        }

        let op_n = p.start();
        // test asm_piece_attr
        // builtin # global_asm("", #[cfg(false)] options())
        attributes::outer_attrs(p);

        // Parse clobber_abi
        if p.eat_contextual_kw(CLOBBER_ABI_KW) {
            parse_clobber_abi(p);
            op_n.complete(p, ASM_CLOBBER_ABI);
            allow_templates = false;
            continue;
        }

        // Parse options
        if p.eat_contextual_kw(OPTIONS_KW) {
            parse_options(p);
            op_n.complete(p, ASM_OPTIONS);
            allow_templates = false;
            continue;
        }

        // Parse operand names
        if p.current().is_any_identifier() && p.nth_at(1, EQ) {
            // test asm_keyword_name
            // fn foo() {
            //     builtin # asm("", fn = const 0);
            // }
            name_any_identifier(p);
            p.bump(EQ);
            allow_templates = false;
        }

        let op = p.start();
        let dir_spec = p.start();
        if p.eat(IN_KW) || p.eat_contextual_kw(OUT_KW) || p.eat_contextual_kw(LATEOUT_KW) {
            dir_spec.complete(p, ASM_DIR_SPEC);
            parse_reg(p);
            let op_expr = p.start();
            expr(p);
            op_expr.complete(p, ASM_OPERAND_EXPR);
            op.complete(p, ASM_REG_OPERAND);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if p.eat_contextual_kw(INOUT_KW) || p.eat_contextual_kw(INLATEOUT_KW) {
            dir_spec.complete(p, ASM_DIR_SPEC);
            parse_reg(p);
            let op_expr = p.start();
            expr(p);
            if p.eat(FAT_ARROW) {
                expr(p);
            }
            op_expr.complete(p, ASM_OPERAND_EXPR);
            op.complete(p, ASM_REG_OPERAND);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if p.eat_contextual_kw(LABEL_KW) {
            // test asm_label
            // fn foo() {
            //     builtin#asm("", label {});
            // }
            dir_spec.abandon(p);
            block_expr(p);
            op.complete(p, ASM_LABEL);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if p.eat(CONST_KW) {
            dir_spec.abandon(p);
            expr(p);
            op.complete(p, ASM_CONST);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if p.eat_contextual_kw(SYM_KW) {
            // test asm_sym_paren
            // fn foo() {
            //     builtin#asm("", f = sym (foo::bar));
            // }
            dir_spec.abandon(p);
            if p.at(L_PAREN) {
                p.bump(L_PAREN);
                paths::type_path(p);
                p.expect_token(R_PAREN);
            } else {
                paths::type_path(p);
            }
            op.complete(p, ASM_SYM);
            op_n.complete(p, ASM_OPERAND_NAMED);
        } else if allow_templates {
            dir_spec.abandon(p);
            op.abandon(p);
            // The attributes of a template are the template expression's.
            if expr_bp(p, Some(op_n), Restrictions::EXPR, 1).is_none() && !p.at(R_CURLY) {
                p.err_and_bump("expected asm template");
            }
            continue;
        } else {
            dir_spec.abandon(p);
            op.abandon(p);
            op_n.abandon(p);

            // improves error recovery
            if p.at(L_CURLY) {
                p.error("expected asm operand");
                // test_err bad_asm_expr
                // fn foo() {
                //     builtin#asm(
                //         label crashy = { return; }
                //     );
                // }
                expr(p);
            } else if p.at(R_CURLY) {
                p.error("expected asm operand");
            } else {
                p.err_and_bump("expected asm operand");
            }

            if p.at(R_CURLY) {
                break;
            }
            continue;
        };
        allow_templates = false;
    }
    p.expect_token(R_PAREN);
    Some(m.complete(p, ASM_EXPR))
}

fn parse_options<S: Sink>(p: &mut Parser<'_, S>) {
    p.expect_token(L_PAREN);

    while !p.eat(R_PAREN) && !p.at(EOF) && !p.at(R_CURLY) {
        const OPTIONS: &[SyntaxKind] = &[
            PURE_KW,
            NOMEM_KW,
            READONLY_KW,
            PRESERVES_FLAGS_KW,
            NORETURN_KW,
            NOSTACK_KW,
            MAY_UNWIND_KW,
            ATT_SYNTAX_KW,
            RAW_KW,
        ];
        let m = p.start();
        if !OPTIONS.iter().any(|&syntax| p.eat_contextual_kw(syntax)) {
            p.err_and_bump("expected asm option");
            m.abandon(p);
            continue;
        }
        m.complete(p, ASM_OPTION);

        // Allow trailing commas
        if p.eat(R_PAREN) {
            break;
        }
        p.expect_token(COMMA);
    }
}

fn parse_clobber_abi<S: Sink>(p: &mut Parser<'_, S>) {
    p.expect_token(L_PAREN);

    while !p.eat(R_PAREN) && !p.at(EOF) && !p.at(R_CURLY) {
        if !p.expect_token(STRING) {
            break;
        }

        // Allow trailing commas
        if p.eat(R_PAREN) {
            break;
        }
        p.expect_token(COMMA);
    }
}

fn parse_reg<S: Sink>(p: &mut Parser<'_, S>) {
    p.expect_token(L_PAREN);
    if p.at_ts(PATH_NAME_REF_KINDS) {
        let m = p.start();
        name_ref_mod_path(p);
        m.complete(p, ASM_REG_SPEC);
    } else if p.at(STRING) {
        let m = p.start();
        p.bump_any();
        m.complete(p, ASM_REG_SPEC);
    } else if p.at(R_CURLY) {
        p.error("expected register name");
    } else {
        p.err_and_bump("expected register name");
    }
    p.expect_token(R_PAREN);
}

// test array_expr
// fn foo() {
//     [];
//     [1];
//     [1, 2,];
//     [1; 2];
// }
pub(in crate::grammar) fn array_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(L_BRACK));
    let m = p.start();

    let mut first = true;

    p.bump(L_BRACK);
    while !p.at(EOF) && !p.at(R_BRACK) {
        // test array_attrs
        // const A: &[i64] = &[1, #[cfg(test)] 2];
        if expr(p).is_none() {
            break;
        }

        if first && p.eat(SEMICOLON) {
            // A repeat count is required even when the next token is the closer.
            expr(p);
            break;
        }
        if !p.at(R_BRACK) && !p.expect_token(COMMA) {
            break;
        }
        first = false;
    }
    p.expect_token(R_BRACK);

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
        matches!(p.current(), CONST_KW | STATIC_KW | ASYNC_KW | MOVE_KW | PIPE)
            || (p.at(FOR_KW) && p.nth(1) == L_ANGLE)
    );

    let m = p.start();

    // test closure_binder
    // fn main() { for<'a> || (); }
    if p.at(FOR_KW) {
        types::for_binder(p);
    }
    // test const_closure
    // fn main() { let cl = const || _ = 0; }
    p.eat(CONST_KW);
    p.eat(STATIC_KW);
    p.eat(ASYNC_KW);
    p.eat(GEN_KW);
    p.eat(MOVE_KW);

    if !p.at(PIPE) {
        p.error("expected `|`");
        return m.complete(p, CLOSURE_EXPR);
    }
    params::param_list_closure(p);
    if opt_ret_type(p) {
        types::opt_effect_row(p);
        // test_err closure_ret_recovery
        // fn foo() { || -> A> { let x = 1; } }
        while p.at(R_ANGLE) {
            // recover from unbalanced return type brackets
            p.err_and_bump("expected a curly brace");
        }
        // test lambda_ret_block
        // fn main() { || -> i32 { 92 }(); }
        block_expr(p);
    } else if types::opt_slash_effect_row(p) {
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
    assert!(p.at(IF_KW));
    let outer = p.start();
    p.bump(IF_KW);
    expr_no_struct(p);
    block_expr(p);
    if !p.eat(ELSE_KW) {
        return outer.complete(p, IF_EXPR);
    }
    if !p.at(IF_KW) {
        block_expr(p);
        return outer.complete(p, IF_EXPR);
    }
    crate::scratch::with_u32s(|markers| {
        loop {
            let m = p.start();
            p.bump(IF_KW);
            expr_no_struct(p);
            block_expr(p);
            markers.push(m.into_raw());
            if !p.eat(ELSE_KW) {
                break;
            }
            if !p.at(IF_KW) {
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
    assert!(p.at(LIFETIME_IDENT) && p.nth(1) == COLON);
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
    Some(if p.at(LOOP_KW) {
        loop_expr(p, Some(m))
    } else if p.at(FOR_KW) {
        for_expr(p, Some(m))
    } else if p.at(IDENT) && p.at_contextual_kw(INLINE_KW) && p.nth_at(1, FOR_KW) {
        inline_for_expr(p, Some(m))
    } else if p.at(WHILE_KW) {
        while_expr(p, Some(m))
    } else if p.at(L_CURLY) {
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
    assert!(p.at(LOOP_KW));
    let m = m.unwrap_or_else(|| p.start());
    p.bump(LOOP_KW);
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
    assert!(p.at(WHILE_KW));
    let m = m.unwrap_or_else(|| p.start());
    p.bump(WHILE_KW);
    expr_no_struct(p);
    verify::loop_clauses(p);
    block_expr(p);
    m.complete(p, WHILE_EXPR)
}

fn inline_for_expr<S: Sink>(p: &mut Parser<'_, S>, m: Option<Marker>) -> CompletedMarker {
    let m = m.unwrap_or_else(|| p.start());
    p.bump_remap(INLINE_KW);
    for_expr(p, Some(m))
}

/// Use only the four raw tokens starting at the brace that incremental reparsing
/// compares. Prefer a field list for an outer attribute regardless of what follows it.
fn starts_record_literal<S: Sink>(p: &Parser<'_, S>) -> bool {
    if p.nth_at(2, DOT2) {
        // The two dots occupy offsets 2 and 3. Neither `..=` nor `..;` is an update.
        return !p.nth_at(2, DOT2EQ) && !p.nth_at(4, SEMICOLON);
    }
    p.nth(2) == R_CURLY
        || (p.nth(2) == IDENT && p.nth(3) == R_CURLY && !p.blaze_enabled_at(0))
        || (p.nth(2) == POUND && p.nth(3) == L_BRACK)
        || (matches!(p.nth(2), IDENT | INT_NUMBER)
            && (p.nth(3) == COMMA || (p.nth(3) == COLON && !p.nth_at(3, COLON2))))
}

fn defer_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at_contextual_kw(DEFER_KW) && p.nth(1) == L_CURLY);
    let m = p.start();
    p.bump_remap(DEFER_KW);
    block_expr(p);
    m.complete(p, DEFER_EXPR)
}

/// Whether `p` is positioned at a contextual Zig-style error-only cleanup expression:
/// `errdefer { ... }` or `errdefer <expr>`.
///
/// Leaves ordinary identifiers (`let errdefer = 1;`, `errdefer(x)`, `errdefer.foo`, `errdefer + 1`)
/// 100% untouched.
fn at_errdefer_expr<S: Sink>(p: &Parser<'_, S>, r: Restrictions) -> bool {
    if !p.at_contextual_kw(ERRDEFER_KW) || !p.current_edition().at_least_2024() {
        return false;
    }
    let next = p.nth(1);
    if next == L_CURLY {
        return !r.forbid_structs && !starts_record_literal(p);
    }
    EXPR_FIRST.contains(next)
        && !matches!(
            next,
            L_PAREN | L_BRACK | DOT | AMP | STAR | MINUS | COLON | L_ANGLE | PIPE | BANG
        )
}

fn errdefer_expr<S: Sink>(p: &mut Parser<'_, S>) -> (CompletedMarker, BlockLike) {
    assert!(p.at_contextual_kw(ERRDEFER_KW));
    let m = p.start();
    p.bump_remap(ERRDEFER_KW);
    let blocklike = if p.at(L_CURLY) {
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
        && p.at_contextual_kw(WITH_KW)
        && p.nth_at(1, IDENT)
        && p.nth_at(2, L_PAREN)
}

/// Lexical numeric contract block under `#![blaze::numeric]`:
/// - `with numeric(acc = f32, reassociate, fast_exp = ulp(2)) { ... }`
fn with_numeric_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(at_with_numeric_expr(p));
    let m = p.start();
    p.bump_remap(WITH_KW);
    name(p);
    p.bump(L_PAREN);
    while !p.at(EOF) && !p.at(R_PAREN) && !p.at(L_CURLY) {
        let bm = p.start();
        if !p.at(IDENT) {
            p.err_and_bump("expected numeric contract clause");
            bm.abandon(p);
            continue;
        }
        name(p);
        if p.eat(EQ) {
            expr(p);
        }
        bm.complete(p, WITH_BINDING);
        if !p.eat(COMMA) {
            break;
        }
    }
    p.expect_token(R_PAREN);
    block_expr(p);
    m.complete(p, WITH_EXPR)
}

fn at_with_expr<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if !p.at_contextual_kw(WITH_KW) {
        return false;
    }
    let bare_plain = p.nth_at(1, IDENT) && p.nth_at(2, EQ) && !p.nth_at(2, EQ2);
    let bare_mut = p.nth_at(1, MUT_KW)
        && p.nth_at(2, IDENT)
        && p.nth_at(3, EQ)
        && !p.nth_at(3, EQ2);
    let paren_plain = p.nth_at(1, L_PAREN)
        && p.nth_at(2, IDENT)
        && p.nth_at(3, EQ)
        && !p.nth_at(3, EQ2);
    let paren_mut = p.nth_at(1, L_PAREN)
        && p.nth_at(2, MUT_KW)
        && p.nth_at(3, IDENT)
        && p.nth_at(4, EQ)
        && !p.nth_at(4, EQ2);
    bare_plain || bare_mut || ((paren_plain || paren_mut) && p.after_paren(1) == L_CURLY)
}

/// Scoped capability binding block:
/// - `with alloc = &my_arena, fs = &my_fs { ... }`
/// - `with(alloc = &my_arena, mut clock = &mut clk) { ... }`
fn with_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(at_with_expr(p));
    let m = p.start();
    p.bump_remap(WITH_KW);
    let paren = p.eat(L_PAREN);
    while !p.at(EOF) && !(paren && p.at(R_PAREN)) && !(!paren && p.at(L_CURLY)) {
        let bm = p.start();
        p.eat(MUT_KW);
        name(p);
        if p.numeric_enabled()
            && !p.at(EQ)
            && (p.at(COMMA) || (paren && p.at(R_PAREN)) || (!paren && p.at(L_CURLY)))
        {
            // Bare numeric contract flag (e.g. `with(acc = f32, reassociate) { ... }`).
        } else {
            p.expect_token(EQ);
            if paren {
                expr(p);
            } else {
                expr_no_struct(p);
            }
        }
        bm.complete(p, WITH_BINDING);
        if !p.eat(COMMA) {
            break;
        }
    }
    if paren {
        p.expect_token(R_PAREN);
    }
    block_expr(p);
    m.complete(p, WITH_EXPR)
}

/// Comma-separated `[i: M, j: N]` index-binder list for pure parallel comprehensions
/// (`for [i: M, j: N] { ... }`) and algebraic reductions (`sum[k: K](...)`).
fn compute_index_binders<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_BRACK));
    p.bump(L_BRACK);
    while !p.at(EOF) && !p.at(R_BRACK) && !p.at(L_CURLY) {
        if !p.at(IDENT) {
            p.err_and_bump("expected index variable name");
            continue;
        }
        name(p);
        p.expect_token(COLON);
        expr_no_struct(p);
        if !p.eat(COMMA) {
            break;
        }
    }
    p.expect_token(R_BRACK);
}

fn at_compute_binder_expr<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.compute_enabled()
        && p.at(IDENT)
        && p.nth_at(1, L_BRACK)
        && p.nth_at(2, IDENT)
        && p.nth_at(3, COLON)
        && !p.nth_at(3, COLON2)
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
    if p.at(L_CURLY) {
        block_expr(p);
        (outer_m.complete(p, FOR_EXPR), BlockLike::Block)
    } else if p.at(L_PAREN) {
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
    assert!(p.at(L_BRACK));
    let m = lhs.precede(p);
    p.bump(L_BRACK);
    expr(p);
    while p.eat(COMMA) {
        if p.at(R_BRACK) {
            break;
        }
        if expr(p).is_none() {
            break;
        }
    }
    p.expect_token(R_BRACK);
    m.complete(p, INDEX_EXPR)
}

// test for_expr
// fn foo() {
//     for x in [] {};
// }
fn for_expr<S: Sink>(p: &mut Parser<'_, S>, m: Option<Marker>) -> CompletedMarker {
    assert!(p.at(FOR_KW));
    let m = m.unwrap_or_else(|| p.start());
    p.bump(FOR_KW);
    if p.compute_enabled()
        && p.at(L_BRACK)
        && p.nth_at(1, IDENT)
        && p.nth_at(2, COLON)
        && !p.nth_at(2, COLON2)
    {
        compute_index_binders(p);
        block_expr(p);
        return m.complete(p, FOR_EXPR);
    }
    // `for const f in fields_of::<T>() { .. }` (blaze's `#![feature(blaze_comptime)]`): no Rust
    // program has `const` here, so taking it changes none; lowering refuses it without the
    // feature.
    p.eat(CONST_KW);
    patterns::pattern(p);
    p.expect_token(IN_KW);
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
    p.bump(LET_KW);
    patterns::pattern(p);
    p.expect_token(EQ);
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
    assert!(p.at(MATCH_KW));
    let m = p.start();
    p.bump(MATCH_KW);
    let r = Restrictions { forbid_structs: true, match_scrutinee: true, ..Restrictions::EXPR };
    expr_bp(p, None, r, 1);
    finish_match(p, m)
}

/// Prefix, dot and pipe matches all have one direct scrutinee and arm list.
pub(super) fn finish_match<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> CompletedMarker {
    if p.at(L_CURLY) {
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
    assert!(p.at(L_CURLY));
    let m = p.start();
    p.eat(L_CURLY);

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

    while !p.at(EOF) && !p.at(R_CURLY) {
        // Under `#![blaze::records]` a `{` here opens an arm's record pattern.
        if p.at(L_CURLY) && !p.records_gate() {
            error_block(p, "expected match arm");
            continue;
        }
        if p.at(COMMA) {
            p.err_and_bump("expected pattern");
            continue;
        }
        match_arm(p);
    }
    p.expect_token(R_CURLY);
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

    p.with_typed_pats(true, |p| patterns::pattern_top_r(p, TokenSet::new(&[EQ, IF_KW])));
    if p.at(IF_KW) {
        match_guard(p);
    }
    p.expect_token(FAT_ARROW);
    if p.eat(COMMA) {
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
        if !p.eat(COMMA) && !blocklike.is_block() && !p.at(R_CURLY) {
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
    assert!(p.at(IF_KW));
    let m = p.start();
    p.bump(IF_KW);
    if p.at(EQ) {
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
    if !p.at(L_CURLY) {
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
    assert!(p.at(CONST_KW) && p.nth_at(1, L_CURLY));
    let m = p.start();
    p.bump(CONST_KW);
    stmt_list(p);
    m.complete(p, BLOCK_EXPR);
}

fn stmt_list<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(L_CURLY));
    let m = p.start();
    p.bump(L_CURLY);
    expr_block_contents(p);
    p.expect_token(R_CURLY);
    m.complete(p, STMT_LIST)
}

// test return_expr
// fn foo() {
//     return;
//     return 92;
// }
fn return_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(RETURN_KW));
    let m = p.start();
    p.bump(RETURN_KW);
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
    assert!(p.at(BECOME_KW));
    let m = p.start();
    p.bump(BECOME_KW);
    expr(p);
    m.complete(p, BECOME_EXPR)
}

// test yield_expr
// fn foo() {
//     yield;
//     yield 1;
// }
fn yield_expr<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(YIELD_KW));
    let m = p.start();
    p.bump(YIELD_KW);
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
    assert!(p.at(DO_KW));
    assert!(p.nth_at_contextual_kw(1, YEET_KW));
    let m = p.start();
    p.bump(DO_KW);
    p.bump_remap(YEET_KW);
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
    assert!(p.at(CONTINUE_KW));
    let m = p.start();
    p.bump(CONTINUE_KW);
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
    assert!(p.at(BREAK_KW));
    let m = p.start();
    p.bump(BREAK_KW);
    // rustc's `parse_expr_break`: `break 'a: loop {}` breaks with the labeled loop as its value,
    // and the error ends where the value does.
    if p.at(LIFETIME_IDENT) && p.nth(1) == COLON && !p.nth_at(1, COLON2) {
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
    if p.at_ts(EXPR_FIRST) && !(r.forbid_structs && p.at(L_CURLY)) {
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
    assert!(p.at(TRY_KW));
    let m = m.unwrap_or_else(|| p.start());
    let try_modifier = p.start();
    p.bump(TRY_KW);
    if p.eat_contextual_kw(BIKESHED_KW) {
        type_(p);
    }
    try_modifier.complete(p, TRY_BLOCK_MODIFIER);
    if p.at(L_CURLY) {
        stmt_list(p);
    } else {
        p.error("expected a block");
    }
    m.complete(p, BLOCK_EXPR)
}
