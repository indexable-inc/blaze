use super::{
    CompletedMarker, Parser, Sink, SyntaxKind, TokenSet, attributes, depth_limit_error, error_block,
    expressions, items, name_r, name_ref_or_index, paths, types, uniq,
};
use crate::SyntaxKind::{
    AMP, AT, BANG, BOX_KW, BOX_PAT, BUILTIN_KW, CFG_KW, CFG_PRED_PAT, COLON, COLON2, COMMA,
    CONST_BLOCK_PAT, CONST_KW, DEREF_KW, DEREF_PAT, DOT, DOT2, DOT2EQ, DOT3, EOF, EQ, ERROR,
    FLOAT_NUMBER, GUARD_PAT, IDENT, IDENT_PAT, IF_KW, INT_NUMBER, LET_KW, LITERAL_PAT, LOOP_KW,
    LTEQ, L_ANGLE, L_BRACK, L_CURLY, L_PAREN, MACRO_CALL, MACRO_PAT, MATCH_GUARD, MATCH_KW, MINUS,
    MUT_KW, NEQ, NOT_NULL, NULL_KW, OR_PAT, PAREN_PAT, PATH_PAT, PIN_KW, PIPE, PIPE2, PIPEEQ, PIPE_GT,
    POUND, RANGE_PAT, RECORD_PAT, RECORD_PAT_FIELD, RECORD_PAT_FIELD_LIST, REF_KW, REF_PAT,
    REGEX_PAT, REGEX_STRING, REST_PAT, R_BRACK, R_CURLY, R_PAREN, SHLEQ, SLICE_PAT, STRING, TUPLE_PAT,
    TUPLE_STRUCT_PAT, UNDERSCORE, WHERE_KW, WHILE_KW, WILDCARD_PAT,
};

pub(super) const PATTERN_FIRST: TokenSet =
    expressions::LITERAL_FIRST.union(paths::PATH_FIRST).union(TokenSet::new(&[
        BOX_KW,
        REF_KW,
        MUT_KW,
        CONST_KW,
        L_PAREN,
        L_BRACK,
        AMP,
        UNDERSCORE,
        MINUS,
        DOT,
        BANG,
    ]));

const PAT_TOP_FIRST: TokenSet = PATTERN_FIRST.union(TokenSet::new(&[PIPE]));

/// Whether the parser is at a record pattern `{ a, b: x, .. }` (`#![blaze::records]`), which
/// [`PATTERN_FIRST`] cannot say: a `{` starts a pattern only under the extension.
pub(super) fn at_record_pat<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(L_CURLY) && p.records_gate()
}

/// Set of possible tokens at the start of a range pattern's end bound.
const RANGE_PAT_END_FIRST: TokenSet =
    expressions::LITERAL_FIRST.union(paths::PATH_FIRST).union(TokenSet::new(&[MINUS, CONST_KW]));

/// Parse a pattern list and report its outer kind for callers requiring a binding.
pub(crate) fn pattern<S: Sink>(p: &mut Parser<'_, S>) -> SyntaxKind {
    pattern_r(p, PAT_RECOVERY_SET).map_or(ERROR, |pat| pat.kind())
}

pub(crate) fn pattern_single<S: Sink>(p: &mut Parser<'_, S>) {
    pattern_single_r(p, PAT_RECOVERY_SET, PatternContext::Pattern);
}

/// Parses a pattern list separated by pipes `|`
/// using the given `recovery_set`.
pub(super) fn pattern_top_r<S: Sink>(p: &mut Parser<'_, S>, recovery_set: TokenSet) {
    pattern_r(p, recovery_set);
}

// test guard_pat
// fn main() {
//     let (a if a, [b | c if true]) = ();
//     let S(d if d, E { f: g if g }) = ();
// }
/// Parses a pattern list separated by pipes `|` that may end in a guard, `pat if cond`
/// (`guard_patterns`): rustc's `parse_pat_allow_top_guard`, for the elements of tuple, slice and
/// tuple struct patterns, a struct pattern's field after its `:`, `builtin#deref` and a `for`
/// loop's pattern. A match arm's guard is the arm's, not its pattern's.
pub(crate) fn pattern_top_guard<S: Sink>(p: &mut Parser<'_, S>) {
    let pat = pattern_r(p, PAT_RECOVERY_SET);
    if p.at(IF_KW) {
        let m = match pat {
            Some(pat) => pat.precede(p),
            None => p.start(),
        };
        let guard = p.start();
        p.bump(IF_KW);
        expressions::expr(p);
        guard.complete(p, MATCH_GUARD);
        m.complete(p, GUARD_PAT);
    }
}

// test or_pattern
// fn main() {
//     match () {
//         (_ | _) => (),
//         &(_ | _) => (),
//         (_ | _,) => (),
//         [_ | _,] => (),
//     }
// }
/// Parses a pattern list separated by pipes `|`, with no leading `|`,using the
/// given `recovery_set`.
fn pattern_r<S: Sink>(p: &mut Parser<'_, S>, recovery_set: TokenSet) -> Option<CompletedMarker> {
    pattern_list(p, recovery_set, PatternContext::Pattern)
}

#[derive(Clone, Copy)]
enum PatternContext {
    Pattern,
    Type,
    IsExpr,
    IsCondition,
}

/// Only a pattern type can consume the `!null` pointer refinement.
pub(super) fn type_pattern<S: Sink>(p: &mut Parser<'_, S>) {
    pattern_list(p, PAT_RECOVERY_SET, PatternContext::Type);
}

/// An unparenthesized condition leaves the following braces for its body.
pub(super) fn is_pattern<S: Sink>(p: &mut Parser<'_, S>, forbid_structs: bool) {
    let context = if forbid_structs { PatternContext::IsCondition } else { PatternContext::IsExpr };
    pattern_list(p, PAT_RECOVERY_SET, context);
}

fn pattern_list<S: Sink>(
    p: &mut Parser<'_, S>,
    recovery_set: TokenSet,
    context: PatternContext,
) -> Option<CompletedMarker> {
    let in_expr = matches!(context, PatternContext::IsExpr | PatternContext::IsCondition);
    let at_bar = |p: &Parser<'_, S>| {
        p.at(PIPE) && !(in_expr && (p.at(PIPE2) || p.at(PIPEEQ) || p.at(PIPE_GT)))
    };
    let m = p.start();
    let has_leading_pipe = at_bar(p) && p.eat(PIPE);

    let (first, _) = pattern_single_r(p, recovery_set, context);

    if !at_bar(p) && !has_leading_pipe {
        m.abandon(p);
        return first;
    }
    while at_bar(p) {
        p.bump(PIPE);
        pattern_single_r(p, recovery_set, context);
    }
    Some(m.complete(p, OR_PAT))
}

/// A pattern without a top-level `|`, and the operator of the range pattern it is, if it is
/// one.
fn pattern_single_r<S: Sink>(
    p: &mut Parser<'_, S>,
    recovery_set: TokenSet,
    context: PatternContext,
) -> (Option<CompletedMarker>, Option<SyntaxKind>) {
    match p.with_depth(|p| pattern_single_r_here(p, recovery_set, context)) {
        Some(res) => res,
        None => {
            depth_limit_error(p);
            (None, None)
        }
    }
}

fn pattern_single_r_here<S: Sink>(
    p: &mut Parser<'_, S>,
    recovery_set: TokenSet,
    context: PatternContext,
) -> (Option<CompletedMarker>, Option<SyntaxKind>) {
    // test range_pat
    // fn main() {
    //     match () {
    //         (..1) => (),
    //         (..=3) => (),
    //         (..2 | 4) => (),
    //     }
    //
    //     match 92 {
    //         0 ... 100 => (),
    //         101 ..= 200 => (),
    //         200 .. 301 => (),
    //         302 .. => (),
    //         ..= 303 => (),
    //     }
    //
    //     match Some(10 as u8) {
    //         Some(0) | None => (),
    //         Some(1..) => (),
    //         Some(..=2) => (),
    //     }
    //
    //     match () {
    //         S { a: 0 } => (),
    //         S { a: 1.. } => (),
    //         S { a: ..=2 } => (),
    //     }
    //
    //     match () {
    //         [0] => (),
    //         [1..] => (),
    //         [..=2] => (),
    //     }
    //
    //     match (10 as u8, 5 as u8) {
    //         (0, _) => (),
    //         (1.., _) => (),
    //         (..=2, _) => (),
    //     }
    //
    // }

    if p.at(DOT2EQ) {
        let m = p.start();
        p.bump(DOT2EQ);
        inclusive_range_end(p, recovery_set, context);
        return (Some(m.complete(p, RANGE_PAT)), Some(DOT2EQ));
    }

    // test exclusive_range_pat
    // fn main() {
    //     match 42 {
    //         ..0 => {}
    //         1..2 => {}
    //     }
    // }

    // test dot_dot_pat
    // fn main() {
    //     let .. = ();
    //     //
    //     // Tuples
    //     //
    //     let (a, ..) = ();
    //     let (a, ..,) = ();
    //     let Tuple(a, ..) = ();
    //     let Tuple(a, ..,) = ();
    //     let (.., ..) = ();
    //     let Tuple(.., ..) = ();
    //     let (.., a, ..) = ();
    //     let Tuple(.., a, ..) = ();
    //     //
    //     // Slices
    //     //
    //     let [..] = ();
    //     let [head, ..] = ();
    //     let [head, tail @ ..] = ();
    //     let [head, .., cons] = ();
    //     let [head, mid @ .., cons] = ();
    //     let [head, .., .., cons] = ();
    //     let [head, .., mid, tail @ ..] = ();
    //     let [head, .., mid, .., cons] = ();
    // }
    let in_expr = matches!(context, PatternContext::IsExpr | PatternContext::IsCondition);
    let at_optional_bound = |p: &Parser<'_, S>| {
        // Without a following predicate, `requires` can itself be the upper bound.
        if matches!(context, PatternContext::Type)
            && p.in_ret_type()
            && (matches!(p.current(), WHERE_KW | L_CURLY)
                || super::verify::at_using_clause_at(p, 0)
                || super::verify::starts_clause_after_range(p))
        {
            return false;
        }
        // Leave ambiguous infix operators to the expression parser unless
        // they start a negative literal or a qualified path.
        if in_expr && p.at(MINUS) {
            return is_literal_pat_start(p);
        }
        if in_expr && p.at(L_ANGLE) {
            return !p.at(LTEQ) && !p.at(SHLEQ) && super::verify::at_qualified_path(p, 0);
        }
        p.at_ts(RANGE_PAT_END_FIRST)
    };
    if p.at(DOT2) {
        let m = p.start();
        p.bump(DOT2);
        if at_optional_bound(p) {
            atom_pat(p, recovery_set, context);
            return (Some(m.complete(p, RANGE_PAT)), Some(DOT2));
        }
        return (Some(m.complete(p, REST_PAT)), None);
    }

    let Some(lhs) = atom_pat(p, recovery_set, context) else { return (None, None) };
    for range_op in [DOT3, DOT2EQ, DOT2] {
        if p.at(range_op) {
            let m = lhs.precede(p);
            p.bump(range_op);
            if range_op != DOT2 {
                inclusive_range_end(p, recovery_set, context);
                return (Some(m.complete(p, RANGE_PAT)), Some(range_op));
            }

            // testing if we're at one of the following positions:
            // `0 .. =>`
            //       ^
            // `let 0 .. =`
            //           ^
            // `let 0..: _ =`
            //         ^
            // (1.., _)
            //     ^
            // `Some(0 .. )`
            //            ^
            // `S { t: 0.. }`
            //             ^
            // `[0..]`
            //      ^
            // `0 .. if`
            //       ^
            // `0 .. | _`
            //       ^
            // A `::` starts the path the range ends at, where a `:` ends the pattern.
            // In an expression or type only a possible bound can continue `1..`. Leave
            // operators, statement terminators and condition bodies to the caller.
            let open_range = (in_expr || matches!(context, PatternContext::Type)) && !at_optional_bound(p);
            let at_boundary = !p.at(COLON2)
                && matches!(
                    p.current(),
                    EQ | COMMA | COLON | R_PAREN | R_CURLY | R_BRACK | IF_KW | PIPE | EOF
                );
            if open_range || at_boundary {
                // test half_open_range_pat
                // fn f() {
                //     let 0 .. = 1u32;
                //     let 0..: _ = 1u32;
                //
                //     match 42 {
                //         0 .. if true => (),
                //         _ => (),
                //     }
                //
                //     let &(0.. | _) = &0_i32;
                // }

                // test range_pat_to_global_path
                // fn f() {
                //     if let 0..=::m::MAX = 1 {}
                // }
            } else {
                atom_pat(p, recovery_set, context);
            }
            return (Some(m.complete(p, RANGE_PAT)), Some(range_op));
        }
    }
    (Some(lhs), None)
}

fn inclusive_range_end<S: Sink>(
    p: &mut Parser<'_, S>,
    recovery_set: TokenSet,
    context: PatternContext,
) {
    if p.at_ts(RANGE_PAT_END_FIRST) && (!p.at(COLON) || p.at(COLON2)) {
        atom_pat(p, recovery_set, context);
    } else {
        p.error("expected an upper bound for an inclusive range pattern");
    }
}

/// rustc's `ban_pat_range_if_ambiguous`, after `&` or `box`: a range pattern but one written
/// with `...` needs parentheses. The error is at the end of the range pattern.
fn ban_pat_range_if_ambiguous<S: Sink>(p: &mut Parser<'_, S>, range_op: Option<SyntaxKind>) {
    if matches!(range_op, Some(DOT2EQ | DOT2)) {
        p.error("the range pattern here has ambiguous interpretation");
    }
}

fn builtin_pat<S: Sink>(p: &mut Parser<'_, S>) -> Option<CompletedMarker> {
    let m = p.start();
    p.bump_remap(BUILTIN_KW);
    p.bump(POUND);
    if p.eat_contextual_kw(DEREF_KW) {
        // test deref_pat
        // fn foo() { let builtin # deref(_) = 1; }
        p.expect_token(L_PAREN);
        pattern_top_guard(p);
        p.expect_token(R_PAREN);
        Some(m.complete(p, DEREF_PAT))
    } else if p.eat_contextual_kw(CFG_KW) {
        // test cfg_pred_pat
        // fn foo() { let builtin # cfg(any(true, x = "y")) = true; }
        p.expect_token(L_PAREN);
        attributes::cfg_predicate(p);
        p.eat(COMMA);
        p.expect_token(R_PAREN);
        Some(m.complete(p, CFG_PRED_PAT))
    } else {
        // Even a truncated `builtin #` must own its tokens when parsed as a root pattern.
        p.error("expected `deref` or `cfg`");
        m.complete(p, ERROR);
        None
    }
}

const PAT_RECOVERY_SET: TokenSet = TokenSet::new(&[
    LET_KW,
    IF_KW,
    WHILE_KW,
    LOOP_KW,
    MATCH_KW,
    R_PAREN,
    R_BRACK,
    R_CURLY,
    COMMA,
    EQ,
    AMP,
]);

fn atom_pat<S: Sink>(
    p: &mut Parser<'_, S>,
    recovery_set: TokenSet,
    context: PatternContext,
) -> Option<CompletedMarker> {
    if p.at_contextual_kw(BUILTIN_KW) && p.nth_at(1, POUND) {
        return builtin_pat(p);
    }

    let forbid_structs = matches!(context, PatternContext::IsCondition)
        || (matches!(context, PatternContext::Type) && p.in_ret_type());
    let kind = p.current();
    let m = if kind == BOX_KW {
        box_pat(p, context)
    } else if matches!(kind, REF_KW | MUT_KW) {
        ident_pat(p, true, context)
    } else if kind == CONST_KW {
        const_block_pat(p)
    } else if kind == IDENT
        && p.nth(1) != L_PAREN
        && (p.nth(1) != BANG || p.nth_at(1, NEQ) || p.test_at(1, Parser::at_ret_effect_bang))
        && (forbid_structs || p.nth(1) != L_CURLY)
        && !p.nth_at(1, COLON2)
    {
        ident_pat(p, true, context)
    } else if paths::is_path_start(p) {
        // test type_path_in_pattern
        // fn main() { let <_>::Foo = (); }
        path_or_macro_pat(p, forbid_structs)
    } else if kind == STRING && p.at_regex_string() {
        regex_pat(p)
    } else if is_literal_pat_start(p) {
        literal_pat(p)
    } else if kind == UNDERSCORE {
        wildcard_pat(p)
    } else if kind == AMP {
        ref_pat(p, context)
    } else if !forbid_structs && kind == L_CURLY && p.records_gate() {
        // blaze, under `#![blaze::records]`: `fn f() { let { a, b: x, .. } = r; }`
        let m = p.start();
        record_pat_field_list(p);
        m.complete(p, RECORD_PAT)
    } else if kind == L_PAREN {
        tuple_pat(p)
    } else if kind == L_BRACK {
        slice_pat(p)
    } else if kind == BANG {
        not_null_pat(p, context)
    } else {
        p.err_recover("expected pattern", recovery_set);
        return None;
    };

    Some(m)
}

fn is_literal_pat_start<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(MINUS) && (p.nth(1) == INT_NUMBER || p.nth(1) == FLOAT_NUMBER)
        || p.at_ts(expressions::LITERAL_FIRST)
}

// test literal_pattern
// fn main() {
//     match () {
//         -1 => (),
//         92 => (),
//         'c' => (),
//         "hello" => (),
//     }
// }
pub(super) fn literal_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(is_literal_pat_start(p));
    let m = p.start();
    p.eat(MINUS);
    expressions::literal(p);
    m.complete(p, LITERAL_PAT)
}

/// Blaze 2040 raw-by-default regex pattern (`re"..."` / `re#"..."#`), gated on Blaze editions.
fn regex_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at_regex_string());
    let m = p.start();
    if !p.regex_pat_gate() {
        p.error("regex pattern literals (`re\"...\"`) require a Blaze edition");
    }
    p.bump_remap(REGEX_STRING);
    m.complete(p, REGEX_PAT)
}

// test path_part
// fn foo() {
//     let foo::Bar = ();
//     let ::Bar = ();
//     let Bar { .. } = ();
//     let Bar(..) = ();
// }
fn path_or_macro_pat<S: Sink>(p: &mut Parser<'_, S>, forbid_structs: bool) -> CompletedMarker {
    assert!(paths::is_path_start(p));
    let m = p.start();
    paths::expr_path(p);
    if p.at(BANG) && !p.at(NEQ) && !p.at_ret_effect_bang() {
        // test marco_pat
        // fn main() {
        //     let m!(x) = 0;
        // }
        items::macro_call_after_excl(p);
        return m.complete(p, MACRO_CALL).precede(p).complete(p, MACRO_PAT);
    }
    let kind = if p.at(L_PAREN) {
        tuple_pat_fields(p);
        TUPLE_STRUCT_PAT
    } else if !forbid_structs && p.at(L_CURLY) {
        record_pat_field_list(p);
        RECORD_PAT
    } else {
        PATH_PAT
    };
    m.complete(p, kind)
}

// test tuple_pat_fields
// fn foo() {
//     let S() = ();
//     let S(_) = ();
//     let S(_,) = ();
//     let S(_, .. , x) = ();
//     let S(| a) = ();
// }
fn tuple_pat_fields<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_PAREN));
    p.bump(L_PAREN);
    pat_list(p, R_PAREN);
    p.expect_token(R_PAREN);
}

// test record_pat_field
// fn foo() {
//     let S { 0: 1 } = ();
//     let S { x: 1 } = ();
//     let S { #[cfg(any())] x: 1 } = ();
// }
fn record_pat_field<S: Sink>(p: &mut Parser<'_, S>) {
    let field = matches!(p.current(), IDENT | INT_NUMBER);
    if field && p.nth(1) == COLON {
        name_ref_or_index(p);
        p.bump(COLON);
        // test record_field_pat_leading_or
        // fn foo() { let R { a: | 1 | 2 } = 0; }
        pattern_top_guard(p);
    } else if field && p.nth(1) == EQ {
        // test_err record_pat_field_eq_recovery
        // fn main() {
        //     let S { field = foo };
        // }
        name_ref_or_index(p);
        p.err_and_bump("expected `:`");
        pattern(p);
    } else if p.at(BOX_KW) {
        // FIXME: not all box patterns should be allowed
        box_pat(p, PatternContext::Pattern);
    } else if matches!(p.current(), REF_KW | MUT_KW | IDENT) {
        ident_pat(p, false, PatternContext::Pattern);
    } else if p.at(R_CURLY) {
        p.error("expected identifier");
    } else {
        p.err_and_bump("expected identifier");
    }
}

// test record_pat_field_list
// fn foo() {
//     let S {} = ();
//     let S { f, ref mut g } = ();
//     let S { h: _, ..} = ();
//     let S { h: _, } = ();
//     let S { #[cfg(any())] .. } = ();
// }
fn record_pat_field_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_CURLY));
    let m = p.start();
    p.bump(L_CURLY);
    while !p.at(EOF) && !p.at(R_CURLY) {
        let m = p.start();
        attributes::outer_attrs(p);

        // A trailing `..` is *not* treated as a REST_PAT.
        if p.at(DOT2) {
            p.bump(DOT2);
            m.complete(p, REST_PAT);
        } else if p.at(L_CURLY) {
            error_block(p, "expected ident");
            m.abandon(p);
        } else {
            record_pat_field(p);
            m.complete(p, RECORD_PAT_FIELD);
        }
        if !p.at(R_CURLY) {
            p.expect_token(COMMA);
        }
    }
    p.expect_token(R_CURLY);
    m.complete(p, RECORD_PAT_FIELD_LIST);
}

// test placeholder_pat
// fn main() { let _ = (); }
fn wildcard_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(UNDERSCORE));
    let m = p.start();
    p.bump(UNDERSCORE);
    if p.typed_pat_gate() && p.at(COLON) && !p.at(COLON2) {
        p.with_unions(false, |p| types::ascription(p));
    }
    m.complete(p, WILDCARD_PAT)
}

// test ref_pat
// fn main() {
//     let &a = ();
//     let &mut b = ();
// }

// test ref_pat_pin
// fn main() {
//     let &pin mut a = ();
//     let &pin const b = ();
//     let &pin = ();
// }

// test_err ambiguous_range_pat
// fn main() {
//     let &0..=1 = ();
//     let box ..2 = ();
//     let &mut 0.. = ();
//     let &0 ... 1 = ();
//     let &(0..=1) = ();
// }
/// `&pat`, `&mut pat`, `&pin const pat` and `&pin mut pat` (rustc's `parse_pat_deref`, with
/// `parse_pin_and_mut`), and under `#![blaze::uniq]` `&uniq pat`.
fn ref_pat<S: Sink>(p: &mut Parser<'_, S>, context: PatternContext) -> CompletedMarker {
    assert!(p.at(AMP));
    let m = p.start();
    p.bump(AMP);
    if p.at_contextual_kw(PIN_KW) && matches!(p.nth(1), MUT_KW | CONST_KW) {
        p.bump_remap(PIN_KW);
        if !p.eat(MUT_KW) {
            p.bump(CONST_KW);
        }
    } else if !p.eat(MUT_KW) && uniq::at_ref_pat(p) {
        // `&uniq pat` (`#![blaze::uniq]`): the `mut` of `&mut pat`, spelled `uniq`.
        p.bump_remap(MUT_KW);
    }
    let (_, range_op) = pattern_single_r(p, PAT_RECOVERY_SET, context);
    ban_pat_range_if_ambiguous(p, range_op);
    m.complete(p, REF_PAT)
}

// test not_null_pat
// fn main() {
//     let (!a | !&0) = ();
// }
fn not_null_pat<S: Sink>(p: &mut Parser<'_, S>, context: PatternContext) -> CompletedMarker {
    assert!(p.at(BANG));
    let m = p.start();
    p.bump(BANG);
    let invalid = match context {
        PatternContext::Type => false,
        // Preserve ordinary negated patterns like `!a`. Nested tuple and
        // record patterns also come through this branch.
        PatternContext::Pattern => p.at_contextual_kw(NULL_KW),
        PatternContext::IsExpr | PatternContext::IsCondition => true,
    };
    if invalid {
        p.error("`!null` is only allowed in a pattern type");
    }
    pattern_single_r(p, PAT_RECOVERY_SET, context);
    m.complete(p, if invalid { ERROR } else { NOT_NULL })
}

// test tuple_pat
// fn main() {
//     let (a, b, ..) = ();
//     let (a,) = ();
//     let (..) = ();
//     let () = ();
//     let (| a | a, | b) = ((),());
// }
fn tuple_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(L_PAREN));
    let m = p.start();
    p.bump(L_PAREN);
    let mut has_comma = false;
    let mut has_pat = false;
    let mut has_rest = false;

    // test_err tuple_pat_leading_comma
    // fn foo() {
    //     let (,);
    // }
    if p.eat(COMMA) {
        p.error("expected pattern");
        has_comma = true;
    }

    while !p.at(EOF) && !p.at(R_PAREN) {
        has_pat = true;
        if !p.at_ts(PAT_TOP_FIRST) && !at_record_pat(p) {
            p.error("expected a pattern");
            break;
        }
        has_rest |= !p.at(DOT2EQ) && p.at(DOT2) && !RANGE_PAT_END_FIRST.contains(p.nth(2));
        p.with_typed_pats(true, pattern_top_guard);
        if !p.at(R_PAREN) {
            has_comma = true;
            p.expect_token(COMMA);
        }
    }
    p.expect_token(R_PAREN);

    m.complete(p, if !has_comma && !has_rest && has_pat { PAREN_PAT } else { TUPLE_PAT })
}

// test slice_pat
// fn main() {
//     let [a, b, ..] = [];
//     let [| a, ..] = [];
// }
fn slice_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(L_BRACK));
    let m = p.start();
    p.bump(L_BRACK);
    pat_list(p, R_BRACK);
    p.expect_token(R_BRACK);
    m.complete(p, SLICE_PAT)
}

fn pat_list<S: Sink>(p: &mut Parser<'_, S>, ket: SyntaxKind) {
    while !p.at(EOF) && !p.at(ket) {
        p.with_typed_pats(true, pattern_top_guard);
        if !p.eat(COMMA) {
            if p.at_ts(PAT_TOP_FIRST) || at_record_pat(p) {
                // alloc: error path only, the message names the token found
                p.error(format!("expected {:?}, got {:?}", COMMA, p.current()));
            } else {
                break;
            }
        }
    }
}

// test bind_pat
// fn main() {
//     let a = ();
//     let mut b = ();
//     let ref c = ();
//     let ref mut d = ();
//     let e @ _ = ();
//     let ref mut f @ g @ _ = ();
// }
fn ident_pat<S: Sink>(p: &mut Parser<'_, S>, with_at: bool, context: PatternContext) -> CompletedMarker {
    assert!(matches!(p.current(), REF_KW | MUT_KW | IDENT));
    let m = p.start();
    if p.eat(REF_KW) && uniq::at_ref_binding(p) {
        // `ref uniq x` (`#![blaze::uniq]`): the `mut` of `ref mut x`, spelled `uniq`.
        p.bump_remap(MUT_KW);
    } else {
        p.eat(MUT_KW);
    }
    name_r(p, PAT_RECOVERY_SET);
    if with_at && p.eat(AT) {
        pattern_single_r(p, PAT_RECOVERY_SET, context);
    } else if p.typed_pat_gate() && p.at(COLON) && !p.at(COLON2) {
        p.with_unions(false, |p| types::ascription(p));
    }
    m.complete(p, IDENT_PAT)
}

// test box_pat
// fn main() {
//     let box i = ();
//     let box Outer { box i, j: box Inner(box &x) } = ();
//     let box ref mut i = ();
// }
fn box_pat<S: Sink>(p: &mut Parser<'_, S>, context: PatternContext) -> CompletedMarker {
    assert!(p.at(BOX_KW));
    let m = p.start();
    p.bump(BOX_KW);
    let (_, range_op) = pattern_single_r(p, PAT_RECOVERY_SET, context);
    ban_pat_range_if_ambiguous(p, range_op);
    m.complete(p, BOX_PAT)
}

// test const_block_pat
// fn main() {
//     let const { 15 } = ();
//     let const { foo(); bar() } = ();
//
//     match 42 {
//         const { 0 } .. const { 1 } => (),
//         .. const { 0 } => (),
//         const { 2 } .. => (),
//     }
//
//     let (const { () },) = ();
// }
fn const_block_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(CONST_KW));
    let m = p.start();
    p.bump(CONST_KW);
    expressions::block_expr(p);
    m.complete(p, CONST_BLOCK_PAT)
}
