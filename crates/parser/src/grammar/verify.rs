//! blaze_verify's native specification syntax (docs/plan/design/contracts.md): Verus's clauses
//! as blaze grammar, with no `verus! { }` around them.
//!
//! Ported from verus-analyzer's `crates/parser/src/grammar/verus.rs`
//! (<https://github.com/verus-lang/verus-analyzer>, MIT or Apache-2.0, commit
//! 2ac834c8158e0e0969b0e03afe2f27127d6ea9f8), the subset blaze lowers so far: `requires`,
//! `recommends`, `ensures` and `decreases` on a function, `invariant`, `ensures` and
//! `decreases` on a loop, and a named return type `-> (r: T)`.
//!
//! The parser takes the clauses in every crate: each sits where Rust has no valid program (after
//! a function's where clause, after a loop's head, `( name :` in a return type), so no program
//! the pinned nightly accepts parses differently. hir-def's body lowering refuses them in a crate
//! without `#![feature(blaze_verify)]`.

use super::{Parser, Sink, expressions, patterns, types};
use crate::SyntaxKind::{
    self, AMP2, AS_KW, BANG, CARET, COLON, COLON2, COMMA, CONST_KW, DECREASES_KW, DOT, ENSURES_KW,
    EOF, EQ, ERROR, IDENT, INVARIANT_KW, L_ANGLE, L_BRACK, L_CURLY, L_PAREN, NEQ, PERCENT, PIPE,
    PLUS, QUESTION, RECOMMENDS_KW, REQUIRES_KW, RET_TYPE, R_ANGLE, R_BRACK, R_CURLY, R_PAREN,
    SEMICOLON, SLASH, SPEC_CLAUSE, THIN_ARROW, TYPE_KW, WHERE_KW,
};

fn at_clause_end<S: Sink>(p: &Parser<'_, S>) -> bool {
    matches!(p.current(), EOF | L_CURLY | SEMICOLON | R_CURLY)
}

/// Answers for each token in the last angle scan. A comparison such as
/// `ensures < x < y` can otherwise rescan every later comma-separated predicate.
#[derive(Default)]
struct ClauseAngles {
    base: usize,
    qualified: Vec<bool>,
}

/// After a comma, predicate starters take precedence over calls, indexing,
/// macro invocations and ambiguous infix operators on a clause name.
fn starts_next_clause<S: Sink>(p: &Parser<'_, S>, angles: &mut ClauseAngles) -> bool {
    if !at_clause_kw(p, 0) {
        return false;
    }
    // A qualified path starts a predicate, but `ensures < 5` continues one.
    if p.nth(1) == L_ANGLE {
        return qualified_clause_path(p, 1, angles);
    }
    // Raw leading tokens also cover ==, >=, >> and ||.
    !matches!(
        p.nth(1),
        EOF | L_CURLY | SEMICOLON | R_CURLY | COMMA | DOT | PLUS | SLASH | PERCENT
            | CARET | PIPE | QUESTION | AS_KW | EQ | R_ANGLE
    ) && !p.nth_at(1, NEQ) && !p.nth_at(1, AMP2)
}

fn qualified_clause_path<S: Sink>(
    p: &Parser<'_, S>,
    start: usize,
    angles: &mut ClauseAngles,
) -> bool {
    let open = p.token_index() + start;
    if let Some(&qualified) = angles.qualified.get(open - angles.base) {
        return qualified;
    }
    angles.base = open;
    angles.qualified.clear();
    angles.qualified.push(false);
    let mut nested = Vec::new();
    let mut offset = start + 1;
    loop {
        let kind = p.peek_kind(offset);
        if matches!(kind, EOF | L_CURLY | R_CURLY | SEMICOLON) {
            return false;
        }
        angles.qualified.push(false);
        if kind == L_ANGLE {
            nested.push(Some(offset - start));
        } else if kind == COMMA {
            // The comma rules out only its innermost opener. Keep its depth
            // so the corresponding close cannot match an enclosing opener.
            let Some(inner) = nested.last_mut() else { return false };
            *inner = None;
        } else if kind == R_ANGLE && !p.nth_at(offset - 1, THIN_ARROW) {
            let qualified = p.nth_at(offset + 1, COLON2);
            match nested.pop() {
                Some(Some(index)) => angles.qualified[index] = qualified,
                Some(None) => {}
                None => {
                    angles.qualified[0] = qualified;
                    return qualified;
                }
            }
        }
        offset += 1;
    }
}

#[test]
fn nested_clause_angles_share_one_scan() {
    let text = "ensures < x < y, ensures <A, B>::C, ensures <fn() -> T>::OK";
    let edition = crate::Edition::CURRENT;
    let input = crate::LexedStr::new(edition, text).to_input(edition);
    let mut p = Parser::new(&input);
    let mut angles = ClauseAngles::default();
    let mut answers = Vec::new();
    while !p.at(EOF) {
        if at_clause_kw(&p, 0) {
            answers.push(starts_next_clause(&p, &mut angles));
            assert_eq!(angles.base, 1);
        }
        p.bump_any();
    }
    assert_eq!(answers, [false, false, true]);
}

/// The clause keyword the parser is at.
fn clause_kw<S: Sink>(p: &Parser<'_, S>) -> Option<SyntaxKind> {
    [REQUIRES_KW, RECOMMENDS_KW, ENSURES_KW, DECREASES_KW, INVARIANT_KW]
        .into_iter()
        .find(|&kw| p.at_contextual_kw(kw))
}

pub(super) fn at_clause_kw<S: Sink>(p: &Parser<'_, S>, n: usize) -> bool {
    p.nth_at_contextual_kw(n, REQUIRES_KW)
        || p.nth_at_contextual_kw(n, RECOMMENDS_KW)
        || p.nth_at_contextual_kw(n, ENSURES_KW)
        || p.nth_at_contextual_kw(n, DECREASES_KW)
        || p.nth_at_contextual_kw(n, INVARIANT_KW)
}

/// After a predicate, a trailing comma may introduce another predicate whose
/// type happens to be named `requires`, e.g. `where T: Copy, requires<T>: Clone`.
pub(super) fn clause_after_predicate<S: Sink>(p: &Parser<'_, S>, comma: bool) -> bool {
    if !at_clause_kw(p, 0) {
        return false;
    }
    !comma || follows_clause_keyword(p)
}

/// A contextual clause keyword may itself name a type in a where predicate.
pub(super) fn follows_clause_keyword<S: Sink>(p: &Parser<'_, S>) -> bool {
    if matches!(p.nth(1), COLON | L_ANGLE) {
        return false;
    }
    // Only the colon after the group distinguishes a type macro
    // (`requires!(T): Clone`) from a negation (`requires !(x > 0)`).
    if p.nth(1) != BANG || !matches!(p.nth(2), L_PAREN | L_BRACK | L_CURLY) {
        return true;
    }
    let mut depth = 1usize;
    let mut offset = 3usize;
    while depth != 0 {
        let kind = p.peek_kind(offset);
        if kind == EOF {
            return true;
        }
        if matches!(kind, L_PAREN | L_BRACK | L_CURLY) {
            depth += 1;
        } else if matches!(kind, R_PAREN | R_BRACK | R_CURLY) {
            depth -= 1;
        }
        offset += 1;
    }
    p.peek_kind(offset) != COLON
}

/// The comma-separated expressions of a clause, up to the next clause or the body.
fn expr_list<S: Sink>(p: &mut Parser<'_, S>, angles: &mut ClauseAngles) {
    if at_clause_end(p) {
        p.error("expected a contract expression");
        return;
    }
    loop {
        expressions::expr_no_struct(p);
        if !p.eat(COMMA) || at_clause_end(p) || starts_next_clause(p, angles) {
            break;
        }
    }
}

/// One clause: its keyword, then its expressions.
fn clause<S: Sink>(p: &mut Parser<'_, S>, kw: SyntaxKind, angles: &mut ClauseAngles) {
    let m = p.start();
    p.bump_remap(kw);
    // Clauses are part of the signature: parsed in full in an outline too.
    p.in_full(|p| expr_list(p, angles));
    m.complete(p, SPEC_CLAUSE);
}

/// A function's clauses, between its where clause and its body.
pub(super) fn fn_clauses<S: Sink>(p: &mut Parser<'_, S>) {
    let mut angles = ClauseAngles::default();
    for kw in [REQUIRES_KW, RECOMMENDS_KW, ENSURES_KW, DECREASES_KW] {
        if p.at_contextual_kw(kw) {
            clause(p, kw, &mut angles);
        }
    }
    if at_clause_kw(p, 0) {
        // A clause out of order, or twice: Verus's order is requires, recommends, ensures,
        // decreases.
        let m = p.start();
        p.error("expected the function's body: clauses come in the order `requires`, `recommends`, `ensures`, `decreases`, each once");
        while let Some(kw) = clause_kw(p) {
            clause(p, kw, &mut angles);
        }
        m.complete(p, ERROR);
    }
}

/// A loop's clauses, between its head and its body, in any order, as Verus takes them.
pub(super) fn loop_clauses<S: Sink>(p: &mut Parser<'_, S>) {
    let mut angles = ClauseAngles::default();
    loop {
        let kw = if p.at_contextual_kw(INVARIANT_KW) {
            INVARIANT_KW
        } else if p.at_contextual_kw(ENSURES_KW) {
            ENSURES_KW
        } else if p.at_contextual_kw(DECREASES_KW) {
            DECREASES_KW
        } else {
            break;
        };
        clause(p, kw, &mut angles);
    }
}

/// Optional inline refinement predicate (`where <expr>`) on a delimited parameter
/// (`x: T where <expr>`) or named return type (`-> (r: T where <expr>)`).
pub(super) fn opt_refinement_clause<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at(WHERE_KW) {
        let c = p.start();
        p.bump(WHERE_KW);
        p.in_full(expressions::expr_no_struct);
        c.complete(p, SPEC_CLAUSE);
    }
}

/// `-> (name: Type)` or `-> (name: Type where <expr>)`: a function's return type with a name for
/// its `ensures` and optional inline refinement predicate.
fn at_named_ret_type<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(L_PAREN) && p.nth_at(1, IDENT) && p.nth_at(2, COLON) && !p.nth_at(2, COLON2)
}

/// Preserve a type item following an incomplete signature. A metatype return
/// may instead introduce a contract such as `-> type ensures <T as Tr>::OK`.
pub(super) fn at_type_item<S: Sink>(p: &Parser<'_, S>) -> bool {
    if !p.at(TYPE_KW) {
        return false;
    }
    if !p.nth_at(1, IDENT) {
        return p.nth_at(1, CONST_KW);
    }
    if at_clause_kw(p, 1)
        && (p.nth_at(2, COLON2)
            || (p.nth_at(2, L_ANGLE) && qualified_clause_path(p, 2, &mut ClauseAngles::default())))
    {
        return false;
    }
    matches!(p.nth(2), EQ | L_ANGLE | SEMICOLON | COLON | WHERE_KW)
}

/// A function's return type, named or not. The name is looked for after `->` is bumped: the
/// parser's positions count raw tokens, and `->` is two of them (`-`, `>`).
pub(super) fn fn_ret_type<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if !p.at(THIN_ARROW) {
        return false;
    }
    let m = p.start();
    p.bump(THIN_ARROW);
    if at_named_ret_type(p) {
        p.bump(L_PAREN);
        patterns::pattern(p);
        p.expect_token(COLON);
        types::type_no_bounds(p);
        opt_refinement_clause(p);
        p.expect_token(R_PAREN);
    } else if at_type_item(p) {
        // Leave a following type item for its enclosing item list. In particular,
        // `-> type {` starts a body, while `-> type Foo =` is missing a return type.
        p.error("expected type");
    } else {
        p.with_ret_type(types::type_no_bounds);
    }
    m.complete(p, RET_TYPE);
    true
}
