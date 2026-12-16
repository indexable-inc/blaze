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

use super::*;

fn at_clause_end<S: Sink>(p: &Parser<'_, S>) -> bool {
    matches!(p.current(), EOF | T!['{'] | T![;] | T!['}'])
}

/// After a comma, predicate starters take precedence over calls, indexing,
/// macro invocations and ambiguous infix operators on a clause name.
fn starts_next_clause<S: Sink>(p: &Parser<'_, S>) -> bool {
    if !at_clause_kw(p, 0) {
        return false;
    }
    // A qualified path starts a predicate, but `ensures < 5` continues one.
    if p.nth(1) == T![<] {
        let mut depth = 1usize;
        let mut offset = 2usize;
        loop {
            let kind = p.peek_kind(offset);
            if matches!(kind, EOF | T!['{'] | T!['}'] | T![;]) || (depth == 1 && kind == T![,]) {
                return false;
            }
            if kind == T![<] {
                depth += 1;
            } else if kind == T![>] && !p.nth_at(offset - 1, T![->]) {
                depth -= 1;
                if depth == 0 {
                    return p.nth_at(offset + 1, T![::]);
                }
            }
            offset += 1;
        }
    }
    // Raw leading tokens also cover ==, >=, >> and ||.
    !matches!(
        p.nth(1),
        EOF | T!['{'] | T![;] | T!['}'] | T![,] | T![.] | T![+] | T![/] | T![%]
            | T![^] | T![|] | T![?] | T![as] | T![=] | T![>]
    ) && !p.nth_at(1, T![!=]) && !p.nth_at(1, T![&&])
}

/// The clause keyword the parser is at.
fn clause_kw<S: Sink>(p: &Parser<'_, S>) -> Option<SyntaxKind> {
    [T![requires], T![recommends], T![ensures], T![decreases], T![invariant]]
        .into_iter()
        .find(|&kw| p.at_contextual_kw(kw))
}

pub(super) fn at_clause_kw<S: Sink>(p: &Parser<'_, S>, n: usize) -> bool {
    p.nth_at_contextual_kw(n, T![requires])
        || p.nth_at_contextual_kw(n, T![recommends])
        || p.nth_at_contextual_kw(n, T![ensures])
        || p.nth_at_contextual_kw(n, T![decreases])
        || p.nth_at_contextual_kw(n, T![invariant])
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
    if matches!(p.nth(1), T![:] | T![<]) {
        return false;
    }
    // Only the colon after the group distinguishes a type macro
    // (`requires!(T): Clone`) from a negation (`requires !(x > 0)`).
    if p.nth(1) != T![!] || !matches!(p.nth(2), T!['('] | T!['['] | T!['{']) {
        return true;
    }
    let mut depth = 1usize;
    let mut offset = 3usize;
    while depth != 0 {
        let kind = p.peek_kind(offset);
        if kind == EOF {
            return true;
        }
        if matches!(kind, T!['('] | T!['['] | T!['{']) {
            depth += 1;
        } else if matches!(kind, T![')'] | T![']'] | T!['}']) {
            depth -= 1;
        }
        offset += 1;
    }
    p.peek_kind(offset) != T![:]
}

/// The comma-separated expressions of a clause, up to the next clause or the body.
fn expr_list<S: Sink>(p: &mut Parser<'_, S>) {
    if at_clause_end(p) {
        p.error("expected a contract expression");
        return;
    }
    loop {
        expressions::expr_no_struct(p);
        if !p.eat(T![,]) || at_clause_end(p) || starts_next_clause(p) {
            break;
        }
    }
}

/// One clause: its keyword, then its expressions.
fn clause<S: Sink>(p: &mut Parser<'_, S>, kw: SyntaxKind) {
    let m = p.start();
    p.bump_remap(kw);
    // Clauses are part of the signature: parsed in full in an outline too.
    p.in_full(expr_list);
    m.complete(p, SPEC_CLAUSE);
}

/// A function's clauses, between its where clause and its body.
pub(super) fn fn_clauses<S: Sink>(p: &mut Parser<'_, S>) {
    for kw in [T![requires], T![recommends], T![ensures], T![decreases]] {
        if p.at_contextual_kw(kw) {
            clause(p, kw);
        }
    }
    if at_clause_kw(p, 0) {
        // A clause out of order, or twice: Verus's order is requires, recommends, ensures,
        // decreases.
        let m = p.start();
        p.error("expected the function's body: clauses come in the order `requires`, `recommends`, `ensures`, `decreases`, each once");
        while let Some(kw) = clause_kw(p) {
            clause(p, kw);
        }
        m.complete(p, ERROR);
    }
}

/// A loop's clauses, between its head and its body, in any order, as Verus takes them.
pub(super) fn loop_clauses<S: Sink>(p: &mut Parser<'_, S>) {
    loop {
        let kw = if p.at_contextual_kw(T![invariant]) {
            T![invariant]
        } else if p.at_contextual_kw(T![ensures]) {
            T![ensures]
        } else if p.at_contextual_kw(T![decreases]) {
            T![decreases]
        } else {
            break;
        };
        clause(p, kw);
    }
}

/// Optional inline refinement predicate (`where <expr>`) on a delimited parameter
/// (`x: T where <expr>`) or named return type (`-> (r: T where <expr>)`).
pub(super) fn opt_refinement_clause<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at(T![where]) {
        let c = p.start();
        p.bump(T![where]);
        p.in_full(expressions::expr_no_struct);
        c.complete(p, SPEC_CLAUSE);
    }
}

/// `-> (name: Type)` or `-> (name: Type where <expr>)`: a function's return type with a name for
/// its `ensures` and optional inline refinement predicate.
fn at_named_ret_type<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(T!['(']) && p.nth_at(1, IDENT) && p.nth_at(2, T![:]) && !p.nth_at(2, T![::])
}

/// A function's return type, named or not. The name is looked for after `->` is bumped: the
/// parser's positions count raw tokens, and `->` is two of them (`-`, `>`).
pub(super) fn fn_ret_type<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if !p.at(T![->]) {
        return false;
    }
    let m = p.start();
    p.bump(T![->]);
    if at_named_ret_type(p) {
        p.bump(T!['(']);
        patterns::pattern(p);
        p.expect(T![:]);
        types::type_no_bounds(p);
        opt_refinement_clause(p);
        p.expect(T![')']);
    } else {
        p.with_ret_type(types::type_no_bounds);
    }
    m.complete(p, RET_TYPE);
    true
}
