mod atom;

use super::{
    BlockLike, CompletedMarker, Marker, PATH_NAME_REF_KINDS, PATH_NAME_REF_OR_INDEX_KINDS, Parser,
    Sink, SyntaxKind, TokenSet, attributes, delimited, depth_limit_error, error_block, generic_args,
    items, name_ref, name_ref_mod_path, name_ref_mod_path_or_index, name_ref_or_index, paths,
    patterns, types, uniq,
};
use crate::SyntaxKind::{
    AMP, AMP2, AMPEQ, ARG_LIST, AS_KW, AT, AWAIT_EXPR, AWAIT_KW, BANG, BIN_EXPR, CALL_EXPR, CARET,
    CARETEQ, CAST_EXPR, COLON, COLON2, COMMA, CONST_KW, CRATE_KW, DOT, DOT2, DOT2EQ, DO_EXPR, DO_KW,
    ELSE_KW, EOF, EQ, EQ2, EXPR_STMT, FAT_ARROW, FIELD_EXPR, FLOAT_NUMBER, GHOST_KW, GTEQ, IDENT,
    INDEX_EXPR, INNER_DOC_COMMENT, INT_NUMBER, IS_KW, LET_ELSE, LET_EXPR, LET_KW, LET_STMT, LTEQ, L_ANGLE, L_BRACK,
    L_CURLY, L_PAREN, MACRO_CALL, MACRO_EXPR, MATCH_KW, METHOD_CALL_EXPR, MINUS, MINUSEQ, MUT_KW,
    NEQ, OUT_KW, PATH_EXPR, PERCENT, PERCENTEQ, PIPE, PIPE2, PIPEEQ, PIPE_GT, PLUS, PLUSEQ, POUND,
    PREFIX_EXPR, QUESTION, RANGE_EXPR, RAW_KW, RECORD_EXPR, RECORD_EXPR_FIELD,
    RECORD_EXPR_FIELD_LIST, REF_EXPR, REGION_KW, REGION_STMT, R_ANGLE, R_BRACK, R_CURLY, R_PAREN,
    SELF_KW, SELF_TYPE_KW, SEMICOLON, SHL, SHLEQ, SHR, SHREQ, SLASH, SLASHEQ, STAR, STAREQ,
    SUPER_KW, TRY_EXPR, UNDERSCORE,
};

pub(super) use atom::{EXPR_RECOVERY_SET, LITERAL_FIRST, array_expr, literal, parse_asm_expr};
pub(crate) use atom::{block_expr, const_block, match_arm_list};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Semicolon {
    Required,
    Optional,
    Forbidden,
}

pub(super) const EXPR_FIRST: TokenSet = LHS_FIRST;

pub(super) fn expr<S: Sink>(p: &mut Parser<'_, S>) -> Option<CompletedMarker> {
    expr_bp(p, None, Restrictions::EXPR, 1).map(|(m, _)| m)
}

pub(super) fn expr_stmt<S: Sink>(
    p: &mut Parser<'_, S>,
    m: Option<Marker>,
) -> Option<(CompletedMarker, BlockLike)> {
    let r = Restrictions { prefer_stmt: true, ..Restrictions::EXPR };
    expr_bp(p, m, r, 1)
}

/// What a match arm gives. A block ends it as it ends a statement; a macro called with braces
/// does not, as it is not a statement here.
pub(super) fn match_arm_expr<S: Sink>(p: &mut Parser<'_, S>) -> Option<(CompletedMarker, BlockLike)> {
    // test match_arm_braced_macro_operand
    // fn f() {
    //     match () {
    //         () => m! {} | 1,
    //         () => {}
    //     }
    // }
    let r = Restrictions { prefer_stmt: true, macro_ends_stmt: false, ..Restrictions::EXPR };
    expr_bp(p, None, r, 1)
}

pub(super) fn expr_no_struct<S: Sink>(p: &mut Parser<'_, S>) {
    let r = Restrictions { forbid_structs: true, ..Restrictions::EXPR };
    expr_bp(p, None, r, 1);
}

/// In a generic argument, group comparisons and shifts starting with `>` in parentheses.
/// A top-level assignment power `=` starts a parameter default after the predicate.
pub(super) fn refinement_expr<S: Sink>(p: &mut Parser<'_, S>) {
    let r =
        Restrictions { forbid_structs: true, forbid_gt: p.generic_closer(), ..Restrictions::EXPR };
    let min_bp = if p.blaze_enabled_at(0) { 2 } else { 1 };
    expr_bp(p, None, r, min_bp);
}

/// Parses the expression in `let pattern = expression`.
/// It needs to be parsed with lower precedence than `&&`, so that
/// `if let true = true && false` is parsed as `if (let true = true) && (true)`
/// and not `if let true = (true && true)`.
fn expr_let<S: Sink>(p: &mut Parser<'_, S>, r: Restrictions) {
    expr_bp(p, None, r, 6);
}

pub(super) fn stmt<S: Sink>(p: &mut Parser<'_, S>, semicolon: Semicolon) {
    if p.eat(SEMICOLON) {
        return;
    }

    let m = p.start();
    // test attr_on_expr_stmt
    // fn foo() {
    //     #[A] foo();
    //     #[B] bar!{}
    //     #[C] #[D] {}
    //     #[D] return ();
    // }
    attributes::outer_attrs(p);

    if p.at(LET_KW)
        || ((p.at(SUPER_KW) || p.at_contextual_kw(GHOST_KW)) && p.nth_at(1, LET_KW))
    {
        p.with_depth_or(
            m,
            |p, m| {
                let_stmt(p, semicolon);
                m.complete(p, LET_STMT);
            },
            |p, m| {
                m.abandon(p);
                depth_limit_error(p);
            },
        );
        return;
    }

    if at_region_stmt(p) {
        p.with_depth_or(
            m,
            |p, m| {
                region_stmt(p, semicolon);
                m.complete(p, REGION_STMT);
            },
            |p, m| {
                m.abandon(p);
                depth_limit_error(p);
            },
        );
        return;
    }

    // test block_items
    // fn a() { fn b() {} }
    let m = match p.with_depth_or(
        m,
        |p, m| Some(items::opt_item(p, m, false, false)),
        |p, m| {
            m.abandon(p);
            depth_limit_error(p);
            None
        },
    ) {
        Some(Ok(())) | None => return,
        Some(Err(m)) => m,
    };

    if !p.at_ts(EXPR_FIRST) {
        // FIXME: Trees are not ideal, but like #23477 will break things like MACRO_STMTS

        // test_err attr_end_of_stmt_list
        // fn f() {#[attr]}
        // fn f() {}
        if p.at(R_CURLY) {
            p.error("expected expression, item or let statement");
        } else {
            p.err_and_bump("expected expression, item or let statement");
        }
        m.abandon(p);
        return;
    }

    let Some((cm, blocklike)) = expr_stmt(p, Some(m)) else { return };
    if !(p.at(R_CURLY) || (semicolon != Semicolon::Required && p.at(EOF))) {
        // test no_semi_after_block
        // fn foo() {
        //     if true {}
        //     loop {}
        //     match () {}
        //     while true {}
        //     for _ in () {}
        //     {}
        //     {}
        //     macro_rules! test {
        //          () => {}
        //     }
        //     test!{}
        // }
        let m = cm.precede(p);
        match semicolon {
            Semicolon::Required => {
                if blocklike.is_block() {
                    p.eat(SEMICOLON);
                } else {
                    p.expect_token(SEMICOLON);
                }
            }
            Semicolon::Optional => {
                p.eat(SEMICOLON);
            }
            Semicolon::Forbidden => (),
        }
        m.complete(p, EXPR_STMT);
    }
}

// test let_stmt
// fn f() { let x: i32 = 92; super let y; super::foo; }
pub(super) fn let_stmt<S: Sink>(p: &mut Parser<'_, S>, with_semi: Semicolon) {
    let is_ghost = p.eat_contextual_kw(GHOST_KW);
    p.eat(SUPER_KW);
    p.bump(LET_KW);
    patterns::pattern(p);
    if p.at(COLON) {
        // test let_stmt_ascription
        // fn f() { let x: i32; }
        types::ascription(p);
    }

    let mut expr_after_eq: Option<CompletedMarker> = None;
    if p.eat(EQ) {
        // test let_stmt_init
        // fn f() { let x = 92; }
        expr_after_eq = expr(p);
    } else if is_ghost {
        p.error("`ghost let` statement requires an initializer (`= <expr>`)");
    }

    if p.at(ELSE_KW) {
        // test_err let_else_right_curly_brace
        // fn func() { let Some(_) = {Some(1)} else { panic!("h") };}
        if expr_after_eq.and_then(|expr: CompletedMarker| expr.last_token(p)) == Some(R_CURLY) {
            p.error("right curly brace `}` before `else` in a `let...else` statement not allowed")
        }

        // test let_else
        // fn f() { let Some(x) = opt else { return }; }
        let m = p.start();
        p.bump(ELSE_KW);
        block_expr(p);
        m.complete(p, LET_ELSE);
    }

    match with_semi {
        Semicolon::Forbidden => (),
        Semicolon::Optional => {
            p.eat(SEMICOLON);
        }
        Semicolon::Required => {
            p.expect_token(SEMICOLON);
        }
    }
}

fn at_region_stmt<S: Sink>(p: &Parser<'_, S>) -> bool {
    if !p.at_contextual_kw(REGION_KW) {
        return false;
    }
    let after_name = if p.nth_at(1, MUT_KW) {
        if !p.nth_at(2, IDENT) {
            return false;
        }
        3
    } else {
        if !p.nth_at(1, IDENT) {
            return false;
        }
        2
    };
    (p.nth_at(after_name, EQ) && !p.nth_at(after_name, EQ2))
        || (p.nth_at(after_name, COLON) && !p.nth_at(after_name, COLON2))
}

/// Lexical region statement: `region [mut] name [: Ty] = expr;`
fn region_stmt<S: Sink>(p: &mut Parser<'_, S>, with_semi: Semicolon) {
    assert!(at_region_stmt(p));
    p.bump_remap(REGION_KW);
    patterns::pattern(p);
    if p.at(COLON) {
        types::ascription(p);
    }
    if p.eat(EQ) {
        expr(p);
    }
    match with_semi {
        Semicolon::Forbidden => (),
        Semicolon::Optional => {
            p.eat(SEMICOLON);
        }
        Semicolon::Required => {
            p.expect_token(SEMICOLON);
        }
    }
}

pub(super) fn expr_block_contents<S: Sink>(p: &mut Parser<'_, S>) {
    attributes::inner_attrs(p);

    // A sink that has all it reads of the parse (`Sink::satisfied`) is asked here, where a
    // statement would start: the block's other statements are not read, and each block around
    // it stops the same way when its statement ends.
    while !p.at(EOF) && !p.at(R_CURLY) && !p.satisfied() {
        // test nocontentexpr
        // fn foo(){
        //     ;;;some_expr();;;;{;;;};;;;Ok(())
        // }

        // test nocontentexpr_after_item
        // fn simple_function() {
        //     enum LocalEnum {
        //         One,
        //         Two,
        //     };
        //     fn f() {};
        //     struct S {};
        // }
        stmt(p, Semicolon::Required);
    }
}

#[derive(Clone, Copy)]
struct Restrictions {
    forbid_structs: bool,
    match_scrutinee: bool,
    forbid_gt: bool,
    prefer_stmt: bool,
    /// Whether a macro called with braces ends an expression where a statement may end.
    macro_ends_stmt: bool,
}

impl Restrictions {
    const EXPR: Self = Self {
        forbid_structs: false,
        match_scrutinee: false,
        forbid_gt: false,
        prefer_stmt: false,
        macro_ends_stmt: true,
    };

    /// Whether `lhs` is all of a statement, with what follows it starting another.
    fn ends_stmt(self, lhs: SyntaxKind, blocklike: BlockLike) -> bool {
        self.prefer_stmt && blocklike.is_block() && (self.macro_ends_stmt || lhs != MACRO_EXPR)
    }
}

enum Associativity {
    Left,
    Right,
}

/// Binding powers of operators for a Pratt parser.
///
/// See <https://matklad.github.io/2020/04/13/simple-but-powerful-pratt-parsing.html>
///
/// Note that Rust doesn't define associativity for some infix operators (e.g. `==` and `..`) and
/// requires parentheses to disambiguate. We just treat them as left associative.
#[rustfmt::skip]
fn current_op<S: Sink>(p: &Parser<'_, S>) -> (u8, SyntaxKind, Associativity) {
    use Associativity::{Left, Right};
    const NOT_AN_OP: (u8, SyntaxKind, Associativity) = (0, AT, Left);
    let op = p.current();
    if op == PIPE {
        if p.at(PIPE2) { return (4, PIPE2, Left); }
        if p.at(PIPEEQ) { return (1, PIPEEQ, Right); }
        if p.at(PIPE_GT) { return (3, PIPE_GT, Left); }
        (8, op, Left)
    } else if op == R_ANGLE {
        if p.at(SHREQ) { return (1, SHREQ, Right); }
        if p.at(SHR)  { return (11, SHR, Left); }
        if p.at(GTEQ)  { return (6, GTEQ, Left); }
        (6, op, Left)
    } else if op == EQ {
        if p.at(EQ2) { return (6, EQ2, Left); }
        if p.at(FAT_ARROW) { return NOT_AN_OP; }
        (1, op, Right)
    } else if op == L_ANGLE {
        if p.at(LTEQ)  { return (6, LTEQ, Left); }
        if p.at(SHLEQ) { return (1, SHLEQ, Right); }
        if p.at(SHL)  { return (11, SHL, Left); }
        (6, op, Left)
    } else if op == PLUS {
        if p.at(PLUSEQ) { return (1, PLUSEQ, Right); }
        (12, op, Left)
    } else if op == CARET {
        if p.at(CARETEQ) { return (1, CARETEQ, Right); }
        (9, op, Left)
    } else if op == PERCENT {
        if p.at(PERCENTEQ) { return (1, PERCENTEQ, Right); }
        (13, op, Left)
    } else if op == AMP {
        if p.at(AMPEQ) { return (1, AMPEQ, Right); }
        // If you update this, remember to update `expr_let()` too.
        if p.at(AMP2) { return (5, AMP2, Left); }
        (10, op, Left)
    } else if op == SLASH {
        if p.at(SLASHEQ) { return (1, SLASHEQ, Right); }
        (13, op, Left)
    } else if op == STAR {
        if p.at(STAREQ) { return (1, STAREQ, Right); }
        (13, op, Left)
    } else if op == DOT {
        if p.at(DOT2EQ) { return (2, DOT2EQ, Left); }
        if p.at(DOT2)  { return (2, DOT2, Left); }
        NOT_AN_OP
    } else if op == BANG && p.at(NEQ) {
        (6, NEQ, Left)
    } else if op == MINUS {
        if p.at(MINUSEQ) { return (1, MINUSEQ, Right); }
        (12, op, Left)
    } else if op == AS_KW {
        (14, op, Left)
    } else {
        NOT_AN_OP
    }
}

// Parses expression with binding power of at least bp.
fn expr_bp<S: Sink>(
    p: &mut Parser<'_, S>,
    m: Option<Marker>,
    r: Restrictions,
    bp: u8,
) -> Option<(CompletedMarker, BlockLike)> {
    p.with_depth_or(
        m,
        |p, m| expr_bp_here(p, m, r, bp),
        |p, m| {
            if let Some(m) = m {
                m.abandon(p);
            }
            depth_limit_error(p);
            None
        },
    )
}

fn expr_bp_here<S: Sink>(
    p: &mut Parser<'_, S>,
    m: Option<Marker>,
    r: Restrictions,
    bp: u8,
) -> Option<(CompletedMarker, BlockLike)> {
    let m = m.unwrap_or_else(|| {
        let m = p.start();
        attributes::outer_attrs(p);
        m
    });

    if !p.at_ts(EXPR_FIRST) {
        p.err_recover("expected expression", atom::EXPR_RECOVERY_SET);
        m.abandon(p);
        return None;
    }
    let (mut lhs, mut blocklike) = match lhs(p, r) {
        Some((lhs, blocklike)) => {
            let lhs = lhs.extend_to(p, m);
            // A pipe can continue a block-like expression since it cannot start a statement.
            if r.ends_stmt(lhs.kind(), blocklike) && !p.at(PIPE_GT) {
                // test stmt_bin_expr_ambiguity
                // fn f() {
                //     let _ = {1} & 2;
                //     {1} &2;
                // }
                return Some((lhs, BlockLike::Block));
            }
            (lhs, blocklike)
        }
        None => {
            m.abandon(p);
            return None;
        }
    };

    loop {
        if p.at_fragment_start() || (r.forbid_gt && p.at(R_ANGLE)) {
            break;
        }
        // Like a comparison, but the right operand is a pattern. Its single
        // bars belong to the pattern, while a joint `||` continues this loop.
        if bp <= 6 && p.at_contextual_kw(IS_KW) && p.blaze_enabled_at(0) {
            let m = lhs.precede(p);
            p.bump_remap(IS_KW);
            patterns::is_pattern(p, r.forbid_structs);
            lhs = m.complete(p, LET_EXPR);
            blocklike = BlockLike::NotBlock;
            continue;
        }
        let is_range = p.at(DOT2) || p.at(DOT2EQ);
        let (op_bp, op, associativity) = current_op(p);
        if op_bp < bp {
            break;
        }
        // test as_precedence
        // fn f() { let _ = &1 as *const i32; }
        if p.at(AS_KW) {
            lhs = cast_expr(p, lhs);
            blocklike = BlockLike::NotBlock;
            continue;
        }
        let m = lhs.precede(p);
        p.bump(op);
        blocklike = BlockLike::NotBlock;

        if op == PIPE_GT && at_pipe_match(p, r) {
            p.bump(MATCH_KW);
            let matched = atom::finish_match(p, m);
            (lhs, blocklike) = postfix_expr(p, matched, blocklike, true);
            continue;
        }

        if is_range {
            // test postfix_range
            // fn foo() {
            //     let x = 1..;
            //     match 1.. { _ => () };
            //     match a.b()..S { _ => () };
            // }

            // test closure_postfix_range_method_call
            // fn foo() {
            //     || 1.. .method();
            //     || 1.. .field;
            // }
            let has_access_after = p.at(DOT) && p.nth_at(1, SyntaxKind::IDENT);
            let struct_forbidden = r.forbid_structs && p.at(L_CURLY);
            let has_trailing_expression =
                p.at_ts(EXPR_FIRST) && !has_access_after && !struct_forbidden;
            if !has_trailing_expression {
                // no RHS
                lhs = m.complete(p, RANGE_EXPR);
                break;
            }
        }

        let op_bp = match associativity {
            Associativity::Left => op_bp + 1,
            Associativity::Right => op_bp,
        };

        // test binop_resets_statementness
        // fn f() { v = {1}&2; }
        expr_bp(p, None, Restrictions { prefer_stmt: false, ..r }, op_bp);
        lhs = m.complete(p, if is_range { RANGE_EXPR } else { BIN_EXPR });
    }
    Some((lhs, blocklike))
}

/// In `x |> match { ... }` the pipe supplies the scrutinee. A block scrutinee
/// in `x |> match { value } { ... }` still starts an ordinary prefix match.
/// A top-level arm arrow in the first braces decides this immediately.
fn at_pipe_match<S: Sink>(p: &Parser<'_, S>, r: Restrictions) -> bool {
    if !p.at(MATCH_KW) || !p.nth_at(1, L_CURLY) {
        return false;
    }
    let mut depth = 0usize;
    let mut offset = 2;
    let mut empty = true;
    let mut checking_body = false;
    loop {
        let kind = p.peek_kind(offset);
        if kind == EOF {
            return true;
        }
        if depth == 0 && empty {
            if kind == INNER_DOC_COMMENT {
                offset += 1;
                continue;
            }
            if kind == POUND && p.nth_at(offset + 1, BANG) && p.nth_at(offset + 2, L_BRACK) {
                depth = 1;
                offset += 3;
                continue;
            }
            empty = kind == R_CURLY;
        }
        if kind.is_l_delimiter() {
            depth += 1;
        } else if kind.is_r_delimiter() {
            if depth == 0 {
                if kind != R_CURLY {
                    return true;
                }
                if checking_body {
                    // Reserve the second braces for the enclosing match or
                    // condition unless a third group can fill that role.
                    // Prefer the original prefix parse for `if x |> match {} {} {}`.
                    return !((empty || r.match_scrutinee) && p.nth_at(offset + 1, L_CURLY));
                }
                // An arrowless nonempty block starts a scrutinee, which may
                // continue through operators or suffixes before its arm list.
                if !empty || !p.nth_at(offset + 1, L_CURLY) {
                    return empty;
                }
                // In a condition the next braces may be the loop/if body.
                // In an outer match they may instead be its arm list.
                if !r.forbid_structs {
                    return false;
                }
                checking_body = true;
                offset += 2;
                continue;
            }
            depth -= 1;
        } else if depth == 0 && (!checking_body || !r.match_scrutinee) && p.nth_at(offset, FAT_ARROW) {
            return !checking_body;
        }
        offset += 1;
    }
}

const LHS_FIRST: TokenSet =
    atom::ATOM_EXPR_FIRST.union(TokenSet::new(&[AMP, STAR, BANG, DOT, MINUS, UNDERSCORE, POUND]));

fn lhs<S: Sink>(p: &mut Parser<'_, S>, r: Restrictions) -> Option<(CompletedMarker, BlockLike)> {
    let m;
    let kind = if p.at(AMP) {
        // test ref_expr
        // fn foo() {
        //     // reference operator
        //     let _ = &1;
        //     let _ = &mut &f();
        //     let _ = &raw;
        //     let _ = &raw.0;
        //     // raw reference operator
        //     let _ = &raw mut foo;
        //     let _ = &raw const foo;
        //     let _ = &raw foo;
        // }
        m = p.start();
        p.bump(AMP);
        if p.at_contextual_kw(RAW_KW) {
            if [MUT_KW, CONST_KW].contains(&p.nth(1)) {
                p.bump_remap(RAW_KW);
                p.bump_any();
            } else if p.nth_at(1, SyntaxKind::IDENT) {
                // we treat raw as keyword in this case
                // &raw foo;
                p.bump_remap(RAW_KW);
            }
        } else if !p.eat(MUT_KW) {
            if uniq::at_expr(p) {
                // `&uniq expr` (`#![blaze::uniq]`): the `mut` of `&mut expr`, spelled `uniq`.
                p.bump_remap(MUT_KW);
            } else if p.at_contextual_kw(OUT_KW)
                && matches!(p.nth(1), IDENT | SELF_KW | SUPER_KW | CRATE_KW | SELF_TYPE_KW)
            {
                // `&out place`: write-only definite-init output reference borrow.
                p.bump_remap(OUT_KW);
            }
        }
        REF_EXPR
    } else if matches!(p.current(), STAR | BANG | MINUS) {
        // test unary_expr
        // fn foo() {
        //     **&1;
        //     !!true;
        //     --1;
        // }
        m = p.start();
        p.bump_any();
        PREFIX_EXPR
    } else {
        // test full_range_expr
        // fn foo() { xs[..]; }
        // A single dot followed by a brace reaches atom_expr as a record opener.
        for op in [DOT2EQ, DOT2] {
            if p.at(op) {
                m = p.start();
                p.bump(op);

                // test closure_range_method_call
                // fn foo() {
                //     || .. .method();
                //     || .. .field;
                // }
                let has_access_after = p.at(DOT) && p.nth_at(1, SyntaxKind::IDENT);
                let struct_forbidden = r.forbid_structs && p.at(L_CURLY);
                // NOTE: Similar logic `is_range` flag in expr_bp()
                if p.at_ts(EXPR_FIRST) && !has_access_after && !struct_forbidden {
                    expr_bp(p, None, r, 2);
                }
                let cm = m.complete(p, RANGE_EXPR);
                return Some((cm, BlockLike::NotBlock));
            }
        }

        // test expression_after_block
        // fn foo() {
        //    let mut p = F{x: 5};
        //    {p}.x = 10;
        // }
        let (lhs, blocklike) = atom::atom_expr(p, r)?;
        let ends_stmt = r.ends_stmt(lhs.kind(), blocklike);
        let (cm, block_like) = postfix_expr(p, lhs, blocklike, !ends_stmt);
        return Some((cm, block_like));
    };
    // parse the interior of the unary expression
    expr_bp(p, None, r, 255);
    let cm = m.complete(p, kind);
    Some((cm, BlockLike::NotBlock))
}

fn postfix_expr<S: Sink>(
    p: &mut Parser<'_, S>,
    mut lhs: CompletedMarker,
    // Calls are disallowed if the type is a block and we prefer statements because the call cannot be disambiguated from a tuple
    // E.g. `while true {break}();` is parsed as
    // `while true {break}; ();`
    mut block_like: BlockLike,
    mut allow_calls: bool,
) -> (CompletedMarker, BlockLike) {
    // In `x.0. 0`, splitting `0.` consumes the next dot too. Finish its suffix
    // before looking for another postfix operator or a fragment boundary.
    let mut pending_dot = false;
    while pending_dot || !p.at_fragment_start() {
        if pending_dot || p.at(DOT) {
            // test_err postfix_dot_expr_ambiguity
            // fn foo() {
            //     x.
            //     ()
            // }
            if p.at(DOT2EQ) || p.at(DOT2) {
                break;
            }
            let m = lhs.precede(p);
            if !pending_dot {
                p.bump(DOT);
            }
            (lhs, pending_dot) = postfix_dot_expr(p, m);
        } else if allow_calls && p.at(L_PAREN) {
            // test stmt_postfix_expr_ambiguity
            // fn foo() {
            //     match () {
            //         _ => {}
            //         () => {}
            //         [] => {}
            //     }
            // }
            lhs = call_expr(p, lhs);
        } else if allow_calls && p.at(L_BRACK) {
            lhs = index_expr(p, lhs);
        } else if p.at(QUESTION) {
            lhs = try_expr(p, lhs);
        } else {
            break;
        }
        allow_calls = true;
        block_like = BlockLike::NotBlock;
    }
    (lhs, block_like)
}

/// The dot has already been consumed. Only a split float can supply another one.
fn postfix_dot_expr<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> (CompletedMarker, bool) {
    let expr = if p.at_ts(PATH_NAME_REF_KINDS) && (p.nth(1) == L_PAREN || p.nth_at(1, COLON2))
        || p.at(L_PAREN)
    {
        method_call_expr(p, m)
    } else if p.eat(L_BRACK) {
        // Reflected field `x.[f]` (blaze_comptime).
        expr(p);
        p.expect_token(R_BRACK);
        m.complete(p, INDEX_EXPR)
    } else if p.eat(AWAIT_KW) {
        // test await_expr
        // fn foo() {
        //     x.await;
        //     x.0.await;
        //     x.0().await?.hello();
        //     x.0.0.await;
        //     x.0. await;
        // }
        m.complete(p, AWAIT_EXPR)
    } else if p.eat(DO_KW) {
        m.complete(p, DO_EXPR)
    } else if p.eat(MATCH_KW) {
        atom::finish_match(p, m)
    } else if p.at(FLOAT_NUMBER) {
        let (ends_in_dot, field) = p.split_float(m);
        return (field.complete(p, FIELD_EXPR), ends_in_dot);
    } else {
        // test field_expr
        // fn foo() {
        //     x.self;
        //     x.Self;
        //     x.foo;
        //     x.0.bar;
        //     x.0.1;
        //     x.0. bar;
        //     x.0();
        // }
        if p.at_ts(PATH_NAME_REF_OR_INDEX_KINDS) {
            name_ref_mod_path_or_index(p);
        } else {
            p.error("expected field name or number");
        }
        m.complete(p, FIELD_EXPR)
    };
    (expr, false)
}

// test call_expr
// fn foo() {
//     let _ = f();
//     let _ = f()(1)(1, 2,);
//     let _ = f(<Foo>::func());
//     f(<Foo as Trait>::func());
// }
fn call_expr<S: Sink>(p: &mut Parser<'_, S>, lhs: CompletedMarker) -> CompletedMarker {
    assert!(p.at(L_PAREN));
    let m = lhs.precede(p);
    arg_list(p);
    m.complete(p, CALL_EXPR)
}

// test index_expr
// fn foo() {
//     x[1][2];
// }
fn index_expr<S: Sink>(p: &mut Parser<'_, S>, lhs: CompletedMarker) -> CompletedMarker {
    assert!(p.at(L_BRACK));
    let m = lhs.precede(p);
    p.bump(L_BRACK);
    expr(p);
    if p.compute_enabled() {
        while p.eat(COMMA) {
            if p.at(R_BRACK) {
                break;
            }
            if expr(p).is_none() {
                break;
            }
        }
    }
    p.expect_token(R_BRACK);
    m.complete(p, INDEX_EXPR)
}

// test method_call_expr
// fn foo() {
//     x.foo();
//     y.bar::<T>(1, 2,);
//     x.0.0.call();
//     x.0. call();
//     x.0()
// }
fn method_call_expr<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> CompletedMarker {
    if p.at_ts(PATH_NAME_REF_KINDS) {
        name_ref_mod_path(p);
    } else {
        p.error("expected method name, field name or number");
    }
    generic_args::opt_generic_arg_list_expr(p);
    if p.at(L_PAREN) {
        arg_list(p);
    } else {
        // test_err method_call_missing_argument_list
        // fn func() {
        //     foo.bar::<>
        //     foo.bar::<i32>;
        // }
        p.error("expected argument list");
    }
    m.complete(p, METHOD_CALL_EXPR)
}

// test try_expr
// fn foo() {
//     x?;
// }
fn try_expr<S: Sink>(p: &mut Parser<'_, S>, lhs: CompletedMarker) -> CompletedMarker {
    assert!(p.at(QUESTION));
    let m = lhs.precede(p);
    p.bump(QUESTION);
    m.complete(p, TRY_EXPR)
}

// test cast_expr
// fn foo() {
//     82 as i32;
//     81 as i8 + 1;
//     79 as i16 - 1;
//     0x36 as u8 <= 0x37;
// }
fn cast_expr<S: Sink>(p: &mut Parser<'_, S>, lhs: CompletedMarker) -> CompletedMarker {
    assert!(p.at(AS_KW));
    let m = lhs.precede(p);
    p.bump(AS_KW);
    // Use type_no_bounds(), because cast expressions are not
    // allowed to have bounds. blaze: nor an error union, as `x as u8 | y` is an or.
    p.with_unions(false, |p| p.with_cast_type(types::type_no_bounds));
    m.complete(p, CAST_EXPR)
}

/// Scan each leading attribute once, bounded by the end of the input.
fn at_named_arg<S: Sink>(p: &Parser<'_, S>) -> bool {
    let mut offset = 0;
    while p.nth_at(offset, POUND) && p.nth_at(offset + 1, L_BRACK) {
        offset += 2;
        let mut depth = 1usize;
        while depth != 0 {
            let kind = p.peek_kind(offset);
            if kind == EOF {
                return false;
            }
            if kind == L_BRACK {
                depth += 1;
            } else if kind == R_BRACK {
                depth -= 1;
            }
            offset += 1;
        }
    }
    p.nth_at(offset, IDENT) && p.nth_at(offset + 1, COLON) && !p.nth_at(offset + 1, COLON2)
}

// test_err arg_list_recovery
// fn main() {
//     foo(bar::);
//     foo(bar:);
//     foo(bar+);
//     foo(a, , b);
// }
fn arg_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_PAREN));
    let m = p.start();
    // test arg_with_attr
    // fn main() {
    //     foo(#[attr] 92)
    // }
    delimited(
        p,
        L_PAREN,
        R_PAREN,
        COMMA,
        || "expected expression".into(),
        EXPR_FIRST,
        |p| {
            if p.blaze_comptime_enabled() && at_named_arg(p) {
                let field = p.start();
                attributes::outer_attrs(p);
                name_ref(p);
                // Malformed attribute recovery can leave us short of the predicted colon.
                if p.at(COLON) {
                    p.bump(COLON);
                    expr(p);
                } else {
                    p.error("expected `:`");
                }
                field.complete(p, RECORD_EXPR_FIELD);
                true
            } else {
                expr(p).is_some()
            }
        },
    );
    m.complete(p, ARG_LIST);
}

// test path_expr
// fn foo() {
//     let _ = a;
//     let _ = a::b;
//     let _ = ::a::<b>;
//     let _ = format!();
// }
fn path_expr<S: Sink>(p: &mut Parser<'_, S>, r: Restrictions) -> (CompletedMarker, BlockLike) {
    assert!(paths::is_path_start(p));
    let m = p.start();
    paths::expr_path(p);
    if p.at(L_CURLY) && !r.forbid_structs {
        record_expr_field_list(p);
        (m.complete(p, RECORD_EXPR), BlockLike::NotBlock)
    } else if p.at(BANG) && !p.at(NEQ) {
        let block_like = items::macro_call_after_excl(p);
        (m.complete(p, MACRO_CALL).precede(p).complete(p, MACRO_EXPR), block_like)
    } else {
        (m.complete(p, PATH_EXPR), BlockLike::NotBlock)
    }
}

/// Whether the `{` the parser is at, where an expression starts, opens a record value
/// (`#![blaze::records]`, docs/plan/design/records.md) and not a block. It does exactly when
/// the tokens after it are
///
/// - an identifier, a `:` and a token that is not a second `:` (`{ a: 1 }`),
/// - an identifier and a `,` (`{ a, b }`, `{ a, }`, `{ a, ..base }`), or
/// - two dots and a closing brace (`{ .. }`, the all-defaults record literal).
///
/// No practical block of Rust's starts so: it has no type ascription, a label is a lifetime
/// (`'a: {`), a statement or tail is not followed by a comma, and `{ .. }` as an all-defaults
/// record literal replaces the unused `RangeFull`-in-a-block spelling under `#![blaze::records]`.
/// Every other `{` stays the block it is today: `{ a }` (a one-field shorthand record is `{ a, }`
/// or `{ a: a }`), `{}` (the unit block), `{ ..base }` (a `RangeTo` block), `{ a::b }` (a path).
/// The explicit opener `.{` needs no lookahead into the fields to distinguish it from a block.
/// A field whose value starts with `::` is written `{ a: (::b) }`, so that the rule reads kinds
/// alone, never whether two colons touch. The bound is four tokens, the `{` included: what an
/// incremental reparse checks is unchanged before it parses a block or a field list alone
/// (`syntax`'s `LOOKAHEAD`).
///
/// Where the grammar requires a block (a `fn`, `if`, `while`, `loop`, `unsafe` or `const`
/// body) it never asks, so those stay blocks under the extension too.
pub(super) fn at_record_value<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(L_CURLY)
        && p.records_gate()
        && ((p.nth(1) == IDENT
            && (p.nth(2) == COMMA || p.nth(2) == COLON && p.nth(3) != COLON))
            || (p.nth(1) == DOT && p.nth(2) == DOT && p.nth(3) == R_CURLY))
}

// test record_lit
// fn foo() {
//     S {};
//     S { x };
//     S { x, y: 32, };
//     S { x, y: 32, ..Default::default() };
//     S { x, y: 32, .. };
//     S { .. };
//     S { x: ::default() };
//     TupleStruct { 0: 1 };
// }
pub(crate) fn record_expr_field_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_CURLY));
    let m = p.start();
    p.bump(L_CURLY);
    while !p.at(EOF) && !p.at(R_CURLY) {
        let m = p.start();
        // test record_literal_field_with_attr
        // fn main() {
        //     S { #[cfg(test)] field: 1 }
        // }
        attributes::outer_attrs(p);

        let field = matches!(p.current(), IDENT | INT_NUMBER);
        if field && p.nth_at(1, COLON2) {
            // test_err record_literal_missing_ellipsis_recovery
            // fn main() {
            //     S { S::default() };
            //     S { 0::default() };
            // }
            m.abandon(p);
            p.expect_token(DOT2);
            expr(p);
        } else if field && p.nth_at(1, DOT2) {
            // test_err record_literal_before_ellipsis_recovery
            // fn main() {
            //     S { field ..S::default() }
            //     S { 0 ..S::default() }
            //     S { field .. }
            //     S { 0 .. }
            // }
            name_ref_or_index(p);
            p.error("expected `:`");
            m.complete(p, RECORD_EXPR_FIELD);
        } else if field {
            // test_err record_literal_field_eq_recovery
            // fn main() {
            //     S { field = foo }
            //     S { 0 = foo }
            // }
            if p.nth_at(1, COLON) {
                name_ref_or_index(p);
                p.bump(COLON);
            } else if p.nth_at(1, EQ) {
                name_ref_or_index(p);
                p.err_and_bump("expected `:`");
            }
            expr(p);
            m.complete(p, RECORD_EXPR_FIELD);
        } else if p.at(DOT2) {
            m.abandon(p);
            p.bump(DOT2);

            // test destructuring_assignment_struct_rest_pattern
            // fn foo() {
            //     S { .. } = S {};
            // }

            // test struct_initializer_with_defaults
            // fn foo() {
            //     let _s = S { .. };
            // }

            // We permit `.. }` on the left-hand side of a destructuring assignment
            // or defaults values.
            if !p.at(R_CURLY) {
                // Under `#![blaze::records]`, record literals permit multiple comma-separated
                // `..expr` spreads and explicit fields in any order (`.{ ..a, ..b, c: 3 }`),
                // while plain Rust FRU (`S { ..x, }`) and bare `..` followed by `,` keep
                // their exact existing diagnostic.
                let allow_comma = p.records_gate() && !p.at(COMMA);
                expr(p);

                if p.at(COMMA) && !allow_comma {
                    // test_err comma_after_functional_update_syntax
                    // fn foo() {
                    //     S { ..x, };
                    //     S { ..x, a: 0 }
                    // }

                    // test_err comma_after_default_values_syntax
                    // fn foo() {
                    //     S { .., };
                    //     S { .., a: 0 }
                    // }

                    // Do not bump, so we can support additional fields after this comma.
                    p.error("cannot use a comma after the base struct");
                }
            }
        } else if p.at(L_CURLY) {
            error_block(p, "expected a field");
            m.abandon(p);
        } else if p.at(R_CURLY) {
            p.error("expected identifier");
            m.abandon(p);
        } else {
            p.err_and_bump("expected identifier");
            m.abandon(p);
        }
        if !p.at(R_CURLY) {
            p.expect_token(COMMA);
        }
    }
    p.expect_token(R_CURLY);
    m.complete(p, RECORD_EXPR_FIELD_LIST);
}
