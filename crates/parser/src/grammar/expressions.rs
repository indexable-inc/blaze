mod atom;

use super::*;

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
pub(super) fn refinement_expr<S: Sink>(p: &mut Parser<'_, S>) {
    let r = Restrictions { forbid_structs: true, forbid_gt: p.generic_closer, ..Restrictions::EXPR };
    expr_bp(p, None, r, 1);
}

/// Parses the expression in `let pattern = expression`.
/// It needs to be parsed with lower precedence than `&&`, so that
/// `if let true = true && false` is parsed as `if (let true = true) && (true)`
/// and not `if let true = (true && true)`.
fn expr_let<S: Sink>(p: &mut Parser<'_, S>, r: Restrictions) {
    expr_bp(p, None, r, 6);
}

pub(super) fn stmt<S: Sink>(p: &mut Parser<'_, S>, semicolon: Semicolon) {
    if p.eat(T![;]) {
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

    if p.at(T![let])
        || ((p.at(T![super]) || p.at_contextual_kw(T![ghost])) && p.nth_at(1, T![let]))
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
        if p.at(T!['}']) {
            p.error("expected expression, item or let statement");
        } else {
            p.err_and_bump("expected expression, item or let statement");
        }
        m.abandon(p);
        return;
    }

    let Some((cm, blocklike)) = expr_stmt(p, Some(m)) else { return };
    if !(p.at(T!['}']) || (semicolon != Semicolon::Required && p.at(EOF))) {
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
                    p.eat(T![;]);
                } else {
                    p.expect_token(T![;]);
                }
            }
            Semicolon::Optional => {
                p.eat(T![;]);
            }
            Semicolon::Forbidden => (),
        }
        m.complete(p, EXPR_STMT);
    }
}

// test let_stmt
// fn f() { let x: i32 = 92; super let y; super::foo; }
pub(super) fn let_stmt<S: Sink>(p: &mut Parser<'_, S>, with_semi: Semicolon) {
    let is_ghost = p.eat_contextual_kw(T![ghost]);
    p.eat(T![super]);
    p.bump(T![let]);
    patterns::pattern(p);
    if p.at(T![:]) {
        // test let_stmt_ascription
        // fn f() { let x: i32; }
        types::ascription(p);
    }

    let mut expr_after_eq: Option<CompletedMarker> = None;
    if p.eat(T![=]) {
        // test let_stmt_init
        // fn f() { let x = 92; }
        expr_after_eq = expressions::expr(p);
    } else if is_ghost {
        p.error("`ghost let` statement requires an initializer (`= <expr>`)");
    }

    if p.at(T![else]) {
        // test_err let_else_right_curly_brace
        // fn func() { let Some(_) = {Some(1)} else { panic!("h") };}
        if expr_after_eq.and_then(|expr: CompletedMarker| expr.last_token(p)) == Some(T!['}']) {
            p.error("right curly brace `}` before `else` in a `let...else` statement not allowed")
        }

        // test let_else
        // fn f() { let Some(x) = opt else { return }; }
        let m = p.start();
        p.bump(T![else]);
        block_expr(p);
        m.complete(p, LET_ELSE);
    }

    match with_semi {
        Semicolon::Forbidden => (),
        Semicolon::Optional => {
            p.eat(T![;]);
        }
        Semicolon::Required => {
            p.expect_token(T![;]);
        }
    }
}

fn at_region_stmt<S: Sink>(p: &Parser<'_, S>) -> bool {
    if !p.at_contextual_kw(T![region]) {
        return false;
    }
    let after_name = if p.nth_at(1, T![mut]) {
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
    (p.nth_at(after_name, T![=]) && !p.nth_at(after_name, T![==]))
        || (p.nth_at(after_name, T![:]) && !p.nth_at(after_name, T![::]))
}

/// Lexical region statement: `region [mut] name [: Ty] = expr;`
fn region_stmt<S: Sink>(p: &mut Parser<'_, S>, with_semi: Semicolon) {
    assert!(at_region_stmt(p));
    p.bump_remap(T![region]);
    patterns::pattern(p);
    if p.at(T![:]) {
        types::ascription(p);
    }
    if p.eat(T![=]) {
        expressions::expr(p);
    }
    match with_semi {
        Semicolon::Forbidden => (),
        Semicolon::Optional => {
            p.eat(T![;]);
        }
        Semicolon::Required => {
            p.expect_token(T![;]);
        }
    }
}

pub(super) fn expr_block_contents<S: Sink>(p: &mut Parser<'_, S>) {
    attributes::inner_attrs(p);

    // A sink that has all it reads of the parse (`Sink::satisfied`) is asked here, where a
    // statement would start: the block's other statements are not read, and each block around
    // it stops the same way when its statement ends.
    while !p.at(EOF) && !p.at(T!['}']) && !p.satisfied() {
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
    use Associativity::*;
    const NOT_AN_OP: (u8, SyntaxKind, Associativity) = (0, T![@], Left);
    let op = p.current();
    if op == T![|] {
        if p.at(T![||]) { return (4, T![||], Left); }
        if p.at(T![|=]) { return (1, T![|=], Right); }
        if p.at(T![|>]) { return (3, T![|>], Left); }
        (8, op, Left)
    } else if op == T![?] && p.at(T![?:]) {
        (7, T![?:], Right)
    } else if op == T![>] {
        if p.at(T![>>=]) { return (1, T![>>=], Right); }
        if p.at(T![>>])  { return (11, T![>>], Left); }
        if p.at(T![>=])  { return (6, T![>=], Left); }
        (6, op, Left)
    } else if op == T![=] {
        if p.at(T![==]) { return (6, T![==], Left); }
        if p.at(T![=>]) { return NOT_AN_OP; }
        (1, op, Right)
    } else if op == T![<] {
        if p.at(T![<=])  { return (6, T![<=], Left); }
        if p.at(T![<<=]) { return (1, T![<<=], Right); }
        if p.at(T![<<])  { return (11, T![<<], Left); }
        (6, op, Left)
    } else if op == T![+] {
        if p.at(T![+=]) { return (1, T![+=], Right); }
        (12, op, Left)
    } else if op == T![^] {
        if p.at(T![^=]) { return (1, T![^=], Right); }
        (9, op, Left)
    } else if op == T![%] {
        if p.at(T![%=]) { return (1, T![%=], Right); }
        (13, op, Left)
    } else if op == T![&] {
        if p.at(T![&=]) { return (1, T![&=], Right); }
        // If you update this, remember to update `expr_let()` too.
        if p.at(T![&&]) { return (5, T![&&], Left); }
        (10, op, Left)
    } else if op == T![/] {
        if p.at(T![/=]) { return (1, T![/=], Right); }
        (13, op, Left)
    } else if op == T![*] {
        if p.at(T![*=]) { return (1, T![*=], Right); }
        (13, op, Left)
    } else if op == T![.] {
        if p.at(T![..=]) { return (2, T![..=], Left); }
        if p.at(T![..])  { return (2, T![..], Left); }
        NOT_AN_OP
    } else if op == T![!] && p.at(T![!=]) {
        (6, T![!=], Left)
    } else if op == T![-] {
        if p.at(T![-=]) { return (1, T![-=], Right); }
        (12, op, Left)
    } else if op == T![as] {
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
            // `?:` (Elvis) and `|>` (pipe) can never start a statement, so allow block-like
            // expressions such as `try { user?.profile?.email } ?: default` to continue cleanly
            // into them even in statement/tail position.
            if r.ends_stmt(lhs.kind(), blocklike) && !p.at(T![?:]) && !p.at(T![|>]) {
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
        if p.at_fragment_start() || (r.forbid_gt && p.at(T![>])) {
            break;
        }
        let is_range = p.at(T![..]) || p.at(T![..=]);
        let (op_bp, op, associativity) = current_op(p);
        if op_bp < bp {
            break;
        }
        // test as_precedence
        // fn f() { let _ = &1 as *const i32; }
        if p.at(T![as]) {
            lhs = cast_expr(p, lhs);
            blocklike = BlockLike::NotBlock;
            continue;
        }
        let m = lhs.precede(p);
        p.bump(op);
        blocklike = BlockLike::NotBlock;

        if op == T![|>] && at_pipe_match(p, r) {
            p.bump(T![match]);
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
            let has_access_after = p.at(T![.]) && p.nth_at(1, SyntaxKind::IDENT);
            let struct_forbidden = r.forbid_structs && p.at(T!['{']);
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
    if !p.at(T![match]) || !p.nth_at(1, T!['{']) {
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
            if kind == T![#] && p.nth_at(offset + 1, T![!]) && p.nth_at(offset + 2, T!['[']) {
                depth = 1;
                offset += 3;
                continue;
            }
            empty = kind == T!['}'];
        }
        if kind.is_l_delimiter() {
            depth += 1;
        } else if kind.is_r_delimiter() {
            if depth == 0 {
                if kind != T!['}'] {
                    return true;
                }
                if checking_body {
                    // Reserve the second braces for the enclosing match or
                    // condition unless a third group can fill that role.
                    // Prefer the original prefix parse for `if x |> match {} {} {}`.
                    return !((empty || r.match_scrutinee) && p.nth_at(offset + 1, T!['{']));
                }
                // An arrowless nonempty block starts a scrutinee, which may
                // continue through operators or suffixes before its arm list.
                if !empty || !p.nth_at(offset + 1, T!['{']) {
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
        } else if depth == 0 && (!checking_body || !r.match_scrutinee) && p.nth_at(offset, T![=>]) {
            return !checking_body;
        }
        offset += 1;
    }
}

const LHS_FIRST: TokenSet =
    atom::ATOM_EXPR_FIRST.union(TokenSet::new(&[T![&], T![*], T![!], T![.], T![-], T![_], T![#]]));

fn lhs<S: Sink>(p: &mut Parser<'_, S>, r: Restrictions) -> Option<(CompletedMarker, BlockLike)> {
    let m;
    let kind = if p.at(T![&]) {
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
        p.bump(T![&]);
        if p.at_contextual_kw(T![raw]) {
            if [T![mut], T![const]].contains(&p.nth(1)) {
                p.bump_remap(T![raw]);
                p.bump_any();
            } else if p.nth_at(1, SyntaxKind::IDENT) {
                // we treat raw as keyword in this case
                // &raw foo;
                p.bump_remap(T![raw]);
            }
        } else if !p.eat(T![mut]) {
            if uniq::at_expr(p) {
                // `&uniq expr` (`#![blaze::uniq]`): the `mut` of `&mut expr`, spelled `uniq`.
                p.bump_remap(T![mut]);
            } else if p.at_contextual_kw(T![out])
                && matches!(p.nth(1), IDENT | T![self] | T![super] | T![crate] | T![Self])
            {
                // `&out place`: write-only definite-init output reference borrow.
                p.bump_remap(T![out]);
            }
        }
        REF_EXPR
    } else if matches!(p.current(), T![*] | T![!] | T![-]) {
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
        for op in [T![..=], T![..]] {
            if p.at(op) {
                m = p.start();
                p.bump(op);

                // test closure_range_method_call
                // fn foo() {
                //     || .. .method();
                //     || .. .field;
                // }
                let has_access_after = p.at(T![.]) && p.nth_at(1, SyntaxKind::IDENT);
                let struct_forbidden = r.forbid_structs && p.at(T!['{']);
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
        if pending_dot || p.at(T![.]) {
            // test_err postfix_dot_expr_ambiguity
            // fn foo() {
            //     x.
            //     ()
            // }
            if p.at(T![..=]) || p.at(T![..]) {
                break;
            }
            let m = lhs.precede(p);
            if !pending_dot {
                p.bump(T![.]);
            }
            (lhs, pending_dot) = postfix_dot_expr(p, m);
        } else if allow_calls && p.at(T!['(']) {
            // test stmt_postfix_expr_ambiguity
            // fn foo() {
            //     match () {
            //         _ => {}
            //         () => {}
            //         [] => {}
            //     }
            // }
            lhs = call_expr(p, lhs);
        } else if allow_calls && p.at(T!['[']) {
            lhs = index_expr(p, lhs);
        } else if p.at(T![?]) && !p.at(T![?:]) {
            // Only the joint Elvis operator `?:` takes precedence over a postfix `?`.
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
    let expr = if p.at_ts(PATH_NAME_REF_KINDS) && (p.nth(1) == T!['('] || p.nth_at(1, T![::]))
        || p.at(T!['('])
    {
        method_call_expr(p, m)
    } else if p.eat(T!['[']) {
        // Reflected field `x.[f]` (blaze_comptime).
        expr(p);
        p.expect_token(T![']']);
        m.complete(p, INDEX_EXPR)
    } else if p.eat(T![await]) {
        // test await_expr
        // fn foo() {
        //     x.await;
        //     x.0.await;
        //     x.0().await?.hello();
        //     x.0.0.await;
        //     x.0. await;
        // }
        m.complete(p, AWAIT_EXPR)
    } else if p.eat(T![do]) {
        m.complete(p, DO_EXPR)
    } else if p.eat(T![match]) {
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
    assert!(p.at(T!['(']));
    let m = lhs.precede(p);
    arg_list(p);
    m.complete(p, CALL_EXPR)
}

// test index_expr
// fn foo() {
//     x[1][2];
// }
fn index_expr<S: Sink>(p: &mut Parser<'_, S>, lhs: CompletedMarker) -> CompletedMarker {
    assert!(p.at(T!['[']));
    let m = lhs.precede(p);
    p.bump(T!['[']);
    expr(p);
    if p.compute_enabled() {
        while p.eat(T![,]) {
            if p.at(T![']']) {
                break;
            }
            if expr(p).is_none() {
                break;
            }
        }
    }
    p.expect_token(T![']']);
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
    if p.at(T!['(']) {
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
    assert!(p.at(T![?]));
    let m = lhs.precede(p);
    p.bump(T![?]);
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
    assert!(p.at(T![as]));
    let m = lhs.precede(p);
    p.bump(T![as]);
    // Use type_no_bounds(), because cast expressions are not
    // allowed to have bounds. blaze: nor an error union, as `x as u8 | y` is an or.
    p.with_unions(false, types::type_no_bounds);
    m.complete(p, CAST_EXPR)
}

// test_err arg_list_recovery
// fn main() {
//     foo(bar::);
//     foo(bar:);
//     foo(bar+);
//     foo(a, , b);
// }
fn arg_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['(']));
    let m = p.start();
    // test arg_with_attr
    // fn main() {
    //     foo(#[attr] 92)
    // }
    delimited(
        p,
        T!['('],
        T![')'],
        T![,],
        || "expected expression".into(),
        EXPR_FIRST,
        |p| expr(p).is_some(),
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
    if p.at(T!['{']) && !r.forbid_structs {
        record_expr_field_list(p);
        (m.complete(p, RECORD_EXPR), BlockLike::NotBlock)
    } else if p.at(T![!]) && !p.at(T![!=]) {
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
    p.at(T!['{'])
        && p.records_gate()
        && ((p.nth(1) == IDENT
            && (p.nth(2) == T![,] || p.nth(2) == T![:] && p.nth(3) != T![:]))
            || (p.nth(1) == T![.] && p.nth(2) == T![.] && p.nth(3) == T!['}']))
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
    assert!(p.at(T!['{']));
    let m = p.start();
    p.bump(T!['{']);
    while !p.at(EOF) && !p.at(T!['}']) {
        let m = p.start();
        // test record_literal_field_with_attr
        // fn main() {
        //     S { #[cfg(test)] field: 1 }
        // }
        attributes::outer_attrs(p);

        let field = matches!(p.current(), IDENT | INT_NUMBER);
        if field && p.nth_at(1, T![::]) {
            // test_err record_literal_missing_ellipsis_recovery
            // fn main() {
            //     S { S::default() };
            //     S { 0::default() };
            // }
            m.abandon(p);
            p.expect_token(T![..]);
            expr(p);
        } else if field && p.nth_at(1, T![..]) {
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
            if p.nth_at(1, T![:]) {
                name_ref_or_index(p);
                p.bump(T![:]);
            } else if p.nth_at(1, T![=]) {
                name_ref_or_index(p);
                p.err_and_bump("expected `:`");
            }
            expr(p);
            m.complete(p, RECORD_EXPR_FIELD);
        } else if p.at(T![..]) {
            m.abandon(p);
            p.bump(T![..]);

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
            if !p.at(T!['}']) {
                // Under `#![blaze::records]`, record literals permit multiple comma-separated
                // `..expr` spreads and explicit fields in any order (`.{ ..a, ..b, c: 3 }`),
                // while plain Rust FRU (`S { ..x, }`) and bare `..` followed by `,` keep
                // their exact existing diagnostic.
                let allow_comma = p.records_gate() && !p.at(T![,]);
                expr(p);

                if p.at(T![,]) && !allow_comma {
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
        } else if p.at(T!['{']) {
            error_block(p, "expected a field");
            m.abandon(p);
        } else if p.at(T!['}']) {
            p.error("expected identifier");
            m.abandon(p);
        } else {
            p.err_and_bump("expected identifier");
            m.abandon(p);
        }
        if !p.at(T!['}']) {
            p.expect_token(T![,]);
        }
    }
    p.expect_token(T!['}']);
    m.complete(p, RECORD_EXPR_FIELD_LIST);
}
