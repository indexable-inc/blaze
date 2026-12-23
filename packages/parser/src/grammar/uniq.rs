//! `&uniq` and `ref uniq` (`#![blaze::uniq]`, docs/plan/design/edition.md, change 10).
//!
//! In a crate that says `#![blaze::uniq]` ([`crate::Extensions::UNIQ`]), `uniq` is a keyword
//! in exactly five places and an identifier everywhere else; in every other crate it is always
//! an identifier and the grammar is rustc's, token for token. The crate is the one whose source
//! wrote the `uniq` token (`Parser::uniq_gate`): in a macro's expansion, the macro's crate for
//! the macro's own tokens and the caller's for the tokens it passed, as with editions. Where
//! it is the keyword it goes in the tree as a `mut` token whose text is `uniq`
//! (`Parser::bump_remap`), so the tree has the shape of the `mut` spelling and everything after
//! the parser reads one form of each.
//!
//! Which `uniq` is the keyword is told by the token after it, as `&raw const` and `&raw mut`
//! are told from a borrow of a variable named `raw`:
//! - a type, `&uniq T` and `&'a uniq T`: the next token starts a type and is none of `<`, `::`
//!   and `!`, which go on with a path or a type macro named `uniq` (`&uniq<T>`, `&uniq::X`,
//!   `&uniq!()`), nor a lifetime;
//! - an expression, `&uniq expr`: the next token starts an expression and is none of `<`, `::`,
//!   `!`, `.`, `{` and `#`, which go on with an expression `uniq` (a path, a macro call, a field
//!   or method, a range, a struct literal) or start an attribute;
//! - a receiver, `&uniq self` and `&'a uniq self`: `self` follows (and no `::`, as for `mut`);
//! - a binding, `ref uniq x`: an identifier follows;
//! - a reference pattern, `&uniq pat`: the next token starts a pattern and is none of `<`,
//!   `::`, `!` and `.`, which go on with a pattern `uniq` (a path, a macro call, a range from
//!   a constant).
//!
//! So `&uniq` before `;`, `,`, `)`, `]`, `}`, `.`, `::`, `<`, `=`, `as` or `?` is a shared borrow
//! of the variable `uniq`, as in rustc, and in a pattern `&uniq` before `,`, `)`, `]`, `}`,
//! `=`, `:`, `|`, `@`, `if`, `in` or `=>` is a shared reference pattern that binds `uniq`.
//! Under the gate, a token that starts an expression and could also go on with `uniq` (`-`,
//! `*`, `&`, `&&`, `|`, `||`, `(`, `[`) starts the operand: `&uniq - 1`, `&uniq * x`,
//! `&uniq (x)` and `&uniq [0]`, which rustc reads as arithmetic on, a call of or an index into
//! `uniq`, are unique borrows of `-1`, `*x`, `(x)` and `[0]`; `&uniq (A)` in a type is a
//! unique reference to `(A)`, not the `Fn`-style path `uniq(A)`; and `&uniq (a, b)` in a
//! pattern is a unique reference pattern over the tuple `(a, b)`, not a shared one over a
//! tuple struct `uniq(a, b)`: the gate is the crate's opt-in to that reading. An operand that
//! starts with one of the tokens left out is written in parentheses: `&uniq (<T>::new())`.

use super::{Parser, Sink, TokenSet, expressions, patterns, types};
use crate::SyntaxKind::{BANG, COLON, DOT, IDENT, LIFETIME_IDENT, L_ANGLE, L_CURLY, POUND, UNIQ_KW};

/// The tokens after `uniq` that keep it the name of a type: a path's `<` or `::`, a type macro's
/// `!`, and a lifetime (no type starts with one).
const TYPE_GOES_ON: TokenSet = TokenSet::new(&[L_ANGLE, COLON, BANG, LIFETIME_IDENT]);

/// The tokens after `uniq` that keep it an expression of its own: a path's `<` or `::`, a macro
/// call's `!`, a field's, method's or range's `.`, a struct literal's `{`, and an attribute's
/// `#`.
const EXPR_GOES_ON: TokenSet =
    TokenSet::new(&[L_ANGLE, COLON, BANG, DOT, L_CURLY, POUND]);

/// The tokens after `uniq` that keep it a pattern of its own: a path's `<` or `::`, a macro
/// call's `!`, and the `.` of a range from a constant `uniq`.
const PAT_GOES_ON: TokenSet = TokenSet::new(&[L_ANGLE, COLON, BANG, DOT]);

/// Whether the parser, just past the `&` of a reference pattern, is at the keyword `uniq` of
/// `&uniq pat`.
pub(super) fn at_ref_pat<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(UNIQ_KW)
        && p.uniq_gate(0)
        && !PAT_GOES_ON.contains(p.nth(1))
        && patterns::PATTERN_FIRST.contains(p.nth(1))
}

/// Whether the parser, just past the `&` and lifetime of a reference type, is at the keyword
/// `uniq` of `&uniq T`.
pub(super) fn at_type<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(UNIQ_KW)
        && p.uniq_gate(0)
        && !TYPE_GOES_ON.contains(p.nth(1))
        && types::TYPE_FIRST.contains(p.nth(1))
}

/// Whether the parser, just past the `&` of a borrow, is at the keyword `uniq` of
/// `&uniq expr`.
pub(super) fn at_expr<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(UNIQ_KW)
        && p.uniq_gate(0)
        && !EXPR_GOES_ON.contains(p.nth(1))
        && expressions::EXPR_FIRST.contains(p.nth(1))
}

/// Whether token `n` is the `uniq` of a receiver `&uniq self`; the caller checks that an
/// isolated `self` follows it.
pub(super) fn nth_at_receiver<S: Sink>(p: &Parser<'_, S>, n: usize) -> bool {
    p.nth_at_contextual_kw(n, UNIQ_KW) && p.uniq_gate(n)
}

/// Whether the parser, just past the `ref` of a binding, is at the keyword `uniq` of
/// `ref uniq x`.
pub(super) fn at_ref_binding<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(UNIQ_KW) && p.uniq_gate(0) && p.nth_at(1, IDENT)
}
