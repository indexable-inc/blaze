//! `discarded-error` (`blaze::discarded_error`; docs/plan/design/errors-must-be-handled.md,
//! class 1 of the 2026-11-27 cleanup): an error dropped where nothing says so. An error is
//! propagated (`?`, returned), matched by variant, turned into `None` for named variants only
//! (`bstd::error::Absent::absent_if`), or given to the one sink, `bstd::error::ignored(err,
//! why)`, which counts it on the profile ring by reason. The token shapes below are the forms
//! that dropped one about 5,100 times in blaze's own code (tools/ratchets/discarded-errors.txt).
//!
//! A token rule has no types, so it cannot know that a call returns a `Result`. It reports only
//! shapes whose spelling is a `Result`'s and nothing else's, and says what it misses; the
//! checker's rule on `#[blaze::must_handle]` error types (the spec, "The checker rule") is the
//! typed, flow-sensitive form that replaces it crate by crate.
//!
//! | kind | shape | why it is a `Result` |
//! |---|---|---|
//! | `ok` | `.ok()`, not then `.ok_or(`/`.ok_or_else(` | only `Result` (and a few user types) have `ok()`; `Option` has none. `.ok()?` counts: the error becomes "absent" |
//! | `let-underscore` | `let _ = <expr>;` or `_ = <expr>;` whose expression ends in a call's `)` | not known: the one shape here that also fires on a non-`Result` call (see below) |
//! | `closure-wildcard` | `.unwrap_or_else(\|_\| ..)`, `.map_or_else(\|_\| ..`, `.or_else(\|_\| ..)` | `Option`'s three take a closure of no argument |
//! | `err-wildcard` | a pattern `Err(_)`, `Err(..)`, `Err(_name)` | `Err` is `Result`'s |
//! | `if-let-ok` | `if let Ok(..) = <expr> { .. }` with no `else` | `Ok` is `Result`'s |
//! | `is-ok-statement` | `.is_ok();` or `.is_err();` as a statement | a test whose answer is thrown away |
//! | `conversion` | `try_from(..)`, `try_into()`, `parse(..)`, `from_str_radix(..)`, `from_utf8(..)` then `.unwrap_or(`, `.unwrap_or_default()` or `.map_or(` | the five return `Result` by their traits' and core's definitions |
//!
//! Not reported, on purpose:
//! - a `Result` whose `Err` is no error: the receiver or scrutinee is a call of
//!   `binary_search`, `binary_search_by`, `binary_search_by_key` (the insertion point),
//!   `compare_exchange`, `compare_exchange_weak` (the value found);
//! - a discard whose replacement is a stop or another error: a wildcard closure or arm whose
//!   body starts with `panic!`, `unreachable!`, `todo!`, `unimplemented!`, `return Err` or `Err(`
//!   (the cause is lost, which `map_err` keeps, but nothing goes on as if it had succeeded);
//! - `.map_err(|_| ..)`: the error is replaced by another one and still propagated;
//! - `let _ = <expr>?;` (the error is propagated; the value dropped), `let _ = name;`,
//!   `let _: T = ..`.
//!
//! Missed (a type would tell): `unwrap_or(..)`, `unwrap_or_default()` and `map_or(..)` on a
//! `Result` from any other call (`Option` has all three, so the shape alone says nothing);
//! `let Ok(..) = .. else`, `while let Ok(..)`, a `Result` bound to a name and never used; a
//! `Result`-returning call written as a bare statement (`f();`), which rustc's `unused_must_use`
//! already reports.
//!
//! False positives: `let-underscore` on a call that returns no `Result` (a `bool`, an
//! `Option`): write the call as a statement, or `drop(..)` when the value must drop there; the
//! other kinds only on a user type that names a method `ok`, `or_else` or a variant `Err`.
//!
//! No kind has a mechanical fix: which of `?`, a variant match, `absent_if` or `ignored` is
//! right is the author's decision, so the message names all four.

use super::{Kind, Module, Sink, View};
use crate::engine::K;
use crate::sequences::{
    W_ERR, W_FROM_STR_RADIX, W_FROM_UTF8, W_IF, W_IS_ERR, W_IS_OK, W_LET, W_MAP_OR_ELSE, W_OK, W_OR_ELSE, W_PARSE,
    W_TRY_FROM, W_TRY_INTO, W_UNDERSCORE, W_UNWRAP_OR_ELSE,
};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::DiscardedError,
    template: Template::DiscardedError,
    name: "discarded-error",
    lint: "discarded_error",
    version: 16,
    exempt: TestBits::ANY,
    kinds: &KINDS,
};

const OK: u8 = 0;
const LET_UNDERSCORE: u8 = 1;
const CLOSURE_WILDCARD: u8 = 2;
const ERR_WILDCARD: u8 = 3;
const IF_LET_OK: u8 = 4;
const IS_OK_STATEMENT: u8 = 5;
const CONVERSION: u8 = 6;

/// What to write instead, the same for every kind but `conversion`.
const INSTEAD: &str = "propagate it (`?`), match it by variant, keep it for named variants only \
                       (`result.absent_if(|e| matches!(e, E::NotFound { .. }))`), or drop it on \
                       purpose with a reason (`bstd::error::ignored(err, reason)`, counted in the profile)";

const KINDS: [Kind; 7] = [
    Kind {
        name: "ok",
        message: "turns any error into `None`: propagate it (`?`), match it by variant, `absent_if` its named \
                  variants (`bstd::error::Absent`), or `bstd::error::ignored(err, reason)` (errors-must-be-handled.md)",
    },
    Kind {
        name: "let-underscore",
        message: "drops what the call returns: if it is a `Result`, propagate it (`?`), match it by variant, \
                  `absent_if` its named variants, or `bstd::error::ignored(err, reason)`; if it is not, write \
                  the call as a statement (or `drop(..)` where the value must drop)",
    },
    Kind {
        name: "closure-wildcard",
        message: "replaces any error by a value, unread: propagate it (`?`), match it by variant, `absent_if` its \
                  named variants, or `bstd::error::ignored(err, reason)` (errors-must-be-handled.md)",
    },
    Kind {
        name: "err-wildcard",
        message: "an arm that matches every error and reads none: match the variants it means and propagate the \
                  rest, or `bstd::error::ignored(err, reason)` (errors-must-be-handled.md)",
    },
    Kind {
        name: "if-let-ok",
        message: "goes on as if nothing happened when it fails (no `else`): propagate the error (`?`), match it by \
                  variant, `absent_if` its named variants, or `bstd::error::ignored(err, reason)`",
    },
    Kind {
        name: "is-ok-statement",
        message: "asks whether it failed and throws the answer away: propagate the error (`?`), match it, or \
                  `bstd::error::ignored(err, reason)` (errors-must-be-handled.md)",
    },
    Kind {
        name: "conversion",
        message: "replaces a failed conversion by a value: for integers say what happens with blaze-int \
                  (`widen_to` where nothing is lost, `saturate`, `truncate_to`, `narrow()?`, `narrow_or_stop()` \
                  with its invariant); otherwise propagate the error (`?`) or match it by variant",
    },
];

// `INSTEAD` is the words every message above spells out; kept as one constant for the spec.
const _: &str = INSTEAD;

/// The calls whose `Err` is no error: a `Result` of them may be dropped or matched loosely.
const NOT_ERRORS: [&str; 5] = ["binary_search", "binary_search_by", "binary_search_by_key", "compare_exchange", "compare_exchange_weak"];
/// What replaces a conversion's failure by a value.
const DEFAULTS: [&str; 3] = ["unwrap_or", "unwrap_or_default", "map_or"];
/// The first words of a body that stops or is another error: not a silent discard.
const STOPS: [&str; 4] = ["panic", "unreachable", "todo", "unimplemented"];
/// How far back a `match`'s scrutinee is looked for from its `{` (rule 18).
const MOST_SCRUTINEE: usize = 64;

/// Fused single-pass entry point called from `Pass::on_word` for words with `WC_MOD_DISCARDED`.
#[inline]
pub(crate) fn check_word(
    v: &View<'_, '_>, i: usize, word_id: u16, brace: Option<usize>, ignored_fallible: bool, sink: &mut Sink<'_, '_>,
) {
    match word_id {
        W_OK => ok(v, i, ignored_fallible, sink),
        W_LET => let_underscore(v, i, ignored_fallible, sink),
        W_UNDERSCORE => bare_underscore(v, i, sink),
        W_ERR => err_wildcard(v, i, brace, sink),
        W_IF => if_let_ok(v, i, sink),
        W_IS_OK | W_IS_ERR => is_ok_statement(v, i, sink),
        W_UNWRAP_OR_ELSE | W_MAP_OR_ELSE | W_OR_ELSE => closure_wildcard(v, i, sink),
        W_TRY_FROM | W_TRY_INTO | W_PARSE | W_FROM_STR_RADIX | W_FROM_UTF8 => conversion(v, i, sink),
        _ => {}
    }
}

/// The name of the call whose `)` is at `close`: the identifier before its `(`, a turbofish
/// (`f::<T>(`) passed over.
pub(super) fn callee<'u>(v: &View<'u, '_>, close: usize) -> Option<&'u str> {
    v.path_ident(callee_index(v, close)?)
}

pub(super) fn callee_index(v: &View<'_, '_>, close: usize) -> Option<usize> {
    segment_before(v, v.opening(close)?)
}

/// The last path segment before an argument list or the end of a bare pipe target.
pub(super) fn segment_before(v: &View<'_, '_>, open: usize) -> Option<usize> {
    segment_name(v, before_arguments(v, open)?)
}

/// A type-qualified associated call starts at the outer '<' even when
/// the method owner is a nested path. Do not interpret a trait in
/// `<T as Trait>` as the type, or change ordinary callee recognition.
pub(super) fn associated_owner(v: &View<'_, '_>, separator: usize) -> Option<(usize, usize)> {
    let at = before_arguments(v, separator)?;
    if v.punct(at, b'<') && !(at >= 2 && v.colons(at - 2)) {
        let (owner, end) = super::path_end(v, at + 1)?;
        return (end + 1 == separator).then_some((owner, at));
    }
    let name = segment_name(v, at)?;
    Some((name, name))
}

fn segment_name(v: &View<'_, '_>, mut at: usize) -> Option<usize> {
    if v.punct(at, b'<') {
        at = at.checked_sub(3)?;
        if !v.colons(at + 1) {
            return None;
        }
    }
    v.path_ident(at).map(|_| at)
}

/// Return the last token before a call or separator, backing up to the
/// opening angle if it ends with generic arguments or a qualified type.
fn before_arguments(v: &View<'_, '_>, open: usize) -> Option<usize> {
    let mut at = open.checked_sub(1)?;
    if v.punct(at, b'>') {
        // `name::<..>(`: back over the generic arguments to the `::`.
        let mut depth = 0usize;
        // Jump whole groups (including const expressions). A malformed '>' must
        // never walk back through preceding calls, statements or enclosing groups.
        loop {
            if v.punct(at, b'>') {
                if v.after_pipe(at + 1) {
                    return None;
                } else if at > 0 && v.pair(at - 1, b'-', b'>') {
                    at -= 1;
                } else {
                    depth += 1;
                }
            } else if v.punct(at, b'<') {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    break;
                }
            } else if matches!(v.kind(at), Some(K::P(b')' | b']' | b'}'))) {
                at = v.opening(at)?;
            } else if v.is_ident(at, "match")
                || matches!(v.kind(at), Some(K::P(b'.' | b';' | b'(' | b'[' | b'{') | K::Hole))
            {
                return None;
            }
            at = at.checked_sub(1)?;
        }
    }
    Some(at)
}

/// Whether the call ending at `close` is one whose `Err` is no error.
pub(super) fn not_an_error(v: &View<'_, '_>, mut close: usize) -> bool {
    // Peel grouping parentheses, never the argument list of an outer call.
    while v.punct(close, b')') {
        let Some(open) = v.opening(close) else { return false };
        if open > 0 && !matches!(v.kind(open - 1), Some(K::P(b'(' | b'[' | b'{' | b'=' | b',' | b';' | b'|')))
            && !matches!(v.ident(open - 1), Some("return" | "break" | "if" | "while" | "match"))
        {
            return callee(v, close).is_some_and(|name| NOT_ERRORS.contains(&name));
        }
        close -= 1;
    }
    false
}

/// Jump nested expressions. Only the first condition supplies the scrutinee,
/// but `if let Ok` also needs the block after any chained conditions.
fn condition_end(v: &View<'_, '_>, mut at: usize, stop_at_chain: bool) -> Option<usize> {
    while let Some(t) = v.tok(at) {
        if v.match_receiver_end(at).is_some() {
            at = v.closing(at + 1)? + 1;
            continue;
        }
        if matches!(t.k, K::P(b'{' | b';' | b')' | b']' | b'}')) || (stop_at_chain && v.pair(at, b'&', b'&')) {
            return Some(at);
        }
        if (stop_at_chain && t.word() == W_LET) || t.word() == W_IF {
            return None;
        }
        if matches!(t.k, K::P(b'(' | b'[')) {
            at = v.closing(at)?;
        }
        at += 1;
    }
    None
}

/// Whether the body starting at `at` (a `{` passed over) stops or is another error.
fn stops_or_errs(v: &View<'_, '_>, mut at: usize) -> bool {
    if v.punct(at, b'{') {
        at += 1;
    }
    match v.ident(at) {
        Some(w) if STOPS.contains(&w) => v.punct(at + 1, b'!'),
        Some("return") => v.is_ident(at + 1, "Err"),
        Some("Err") => v.punct(at + 1, b'('),
        Some(_) | None => false,
    }
}

/// Inclusive operator and call bounds for a zero-argument method or
/// its pipe spelling. A pipe can omit the argument list entirely.
pub(super) fn unary_result_call(v: &View<'_, '_>, i: usize) -> Option<(usize, usize)> {
    let empty = v.punct(i + 1, b'(') && v.punct(i + 2, b')');
    if i >= 2 && v.punct(i - 1, b'.') {
        return empty.then_some((i - 1, i + 2));
    }
    let root = super::lossy_map_err::pipe_target(v, i)?;
    if root < 3 || !crate::loop_tokens::terminal_target(v, i) {
        return None;
    }
    let end = if empty {
        i + 2
    } else if v.punct(i + 1, b'(') {
        if !v.is_ident(i + 2, "_") || !v.punct(i + 3, b')') {
            return None;
        }
        i + 3
    } else {
        i
    };
    Some((root - 2, end))
}

/// `.ok()`, not then `.ok_or(`/`.ok_or_else(`, on a receiver that is not a non-error call.
fn ok(v: &View<'_, '_>, i: usize, ignored_fallible: bool, sink: &mut Sink<'_, '_>) {
    let Some((start, last)) = unary_result_call(v, i) else { return };
    if v.punct(last + 1, b'.') && matches!(v.ident(last + 2), Some("ok_or" | "ok_or_else")) {
        return;
    }
    if v.pair(last + 1, b'|', b'>') && matches!(v.ident(last + 3), Some("ok_or" | "ok_or_else")) {
        return;
    }
    if not_an_error(v, start - 1) {
        return;
    }
    if ignored_fallible && ends_ignored_call(v, i, last + 1) {
        return;
    }
    sink.report(v.span(start, last), OK);
}

/// A terminal `.ok()` may already belong to the more specific wildcard
/// binding rule. Jump argument groups back to the start of this statement.
fn ends_ignored_call(v: &View<'_, '_>, mut at: usize, after_call: usize) -> bool {
    let mut end = after_call;
    while v.punct(end, b')') {
        let Some(open) = v.opening(end) else { return false };
        // Only consecutive grouping parentheses can enclose the complete
        // initializer. In `(tx.send(r.ok()))`, `.ok()` belongs to the argument.
        if end > after_call && open + 1 != at {
            return false;
        }
        at = open;
        end += 1;
    }
    if !v.punct(end, b';') || end > after_call && (at == 0 || !v.punct(at - 1, b'=')) {
        return false;
    }
    while let Some(prev) = at.checked_sub(1) {
        if v.punct(prev, b'=') {
            return prev >= 2 && v.is_ident(prev - 2, "let") && super::ignored_fallible_result::check_at(v, prev - 2);
        }
        match v.kind(prev) {
            Some(K::P(b')' | b']' | b'}')) => {
                let Some(open) = v.opening(prev) else { return false };
                at = open;
            }
            Some(K::P(b';' | b'(' | b'[' | b'{')) | None => return false,
            Some(K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other) => at = prev,
        }
    }
    false
}

/// The `;` that ends the statement whose expression starts at `from`, brackets passed over.
pub(super) fn statement_end(v: &View<'_, '_>, from: usize) -> Option<usize> {
    let mut j = from;
    // Bounded: each turn moves `j` forward, to the last token at most.
    while let Some(k) = v.kind(j) {
        if v.is_ident(j, "let") && v.is_ident(j + 1, "_") && assigns(v, j + 2) {
            return None;
        }
        match k {
            K::P(b';') => return Some(j),
            K::P(b'(' | b'[' | b'{') => j = v.closing(j)?,
            K::P(b')' | b']' | b'}') => return None,
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        j += 1;
    }
    None
}

/// The expression from `from` to the statement's `;` drops a call's value: it ends in `)`, not
/// in `?`, and is not a non-error call.
fn report_dropped_call(v: &View<'_, '_>, start: usize, from: usize, ignored_fallible: bool, sink: &mut Sink<'_, '_>) {
    let Some(end) = statement_end(v, from) else { return };
    let last = end.saturating_sub(1);
    if last < from || not_an_error(v, last) {
        return;
    }
    let bare_pipe = !v.punct(last, b')');
    if bare_pipe && v.path_ident(last).is_none() {
        return;
    }
    let fallible = (bare_pipe || ignored_fallible) && super::ignored_fallible_result::fallible(v, from, end);
    if (bare_pipe && !fallible) || (ignored_fallible && fallible) {
        return;
    }
    sink.report(v.span(start, last), LET_UNDERSCORE);
}

/// `=` at `at` is an assignment: not `==` or `=>`.
pub(super) fn assigns(v: &View<'_, '_>, at: usize) -> bool {
    v.punct(at, b'=') && !v.pair(at, b'=', b'=') && !v.pair(at, b'=', b'>')
}

/// `let _ = <call>;`.
fn let_underscore(v: &View<'_, '_>, i: usize, ignored_fallible: bool, sink: &mut Sink<'_, '_>) {
    if v.is_ident(i + 1, "_") && assigns(v, i + 2) {
        report_dropped_call(v, i, i + 3, ignored_fallible, sink);
    }
}

/// `_ = <call>;` at the start of a statement.
fn bare_underscore(v: &View<'_, '_>, i: usize, sink: &mut Sink<'_, '_>) {
    let starts = i == 0 || matches!(v.kind(i - 1), Some(K::P(b';' | b'{' | b'}')));
    if starts && assigns(v, i + 1) {
        report_dropped_call(v, i, i + 2, false, sink);
    }
}

/// `.unwrap_or_else(|_| ..)` and its two kin, whose body neither stops nor is an error.
fn closure_wildcard(v: &View<'_, '_>, i: usize, sink: &mut Sink<'_, '_>) {
    let Some((operator, pipe)) = super::lossy_map_err::handler_start(v, i) else { return };
    if !v.punct(pipe, b'|') || !v.is_ident(pipe + 1, "_") || !v.punct(pipe + 2, b'|') || stops_or_errs(v, pipe + 3) {
        return;
    }
    if not_an_error(v, operator - 1) {
        return;
    }
    sink.report(v.span(operator, pipe + 2), CLOSURE_WILDCARD);
}

/// Use the walk's innermost brace so no arm scans its preceding siblings.
pub(super) fn in_match_of_not_an_error(v: &View<'_, '_>, brace: Option<usize>) -> bool {
    let Some(open) = brace else { return false };
    let from = open.saturating_sub(MOST_SCRUTINEE);
    let Some(word) = (from..open).rev().find(|&k| v.is_ident(k, "match")) else { return false };
    if word + 1 == open {
        return v.match_receiver_end(word).is_some_and(|last| not_an_error(v, last));
    }
    names_not_an_error(v, word + 1, open)
}

fn names_not_an_error(v: &View<'_, '_>, mut scrutinee: usize, end: usize) -> bool {
    if scrutinee >= end {
        return false;
    }
    let mut last = end - 1;
    // A group enclosing the complete scrutinee is transparent to the exemption.
    while scrutinee < last && v.punct(scrutinee, b'(') && v.opening(last) == Some(scrutinee) {
        scrutinee += 1;
        last -= 1;
    }
    not_an_error(v, last)
}

/// A pattern `Err(_)`, `Err(..)` or `Err(_name)`: followed by `=>`, `|`, `if` (a guard) or the
/// `=` of an `if let`/`let .. else`.
fn err_wildcard(v: &View<'_, '_>, i: usize, brace: Option<usize>, sink: &mut Sink<'_, '_>) {
    if !v.punct(i + 1, b'(') {
        return;
    }
    let close = if v.ident(i + 2).is_some_and(|w| w.starts_with('_')) && v.punct(i + 3, b')') {
        i + 3
    } else if v.pair(i + 2, b'.', b'.') && v.punct(i + 4, b')') {
        i + 4
    } else {
        return;
    };
    let after = close + 1;
    if v.pair(after, b'=', b'>') {
        if stops_or_errs(v, after + 2) || in_match_of_not_an_error(v, brace) {
            return;
        }
    } else if assigns(v, after) {
        if condition_end(v, after + 1, true).is_some_and(|to| names_not_an_error(v, after + 1, to)) {
            return;
        }
    } else if !((v.punct(after, b'|') && !v.pair(after, b'|', b'>')) || v.is_ident(after, "if")) {
        return;
    } else if in_match_of_not_an_error(v, brace) {
        return;
    }
    sink.report(v.span(i, close), ERR_WILDCARD);
}

/// `if let Ok(..) = <expr> { .. }` with no `else`.
fn if_let_ok(v: &View<'_, '_>, i: usize, sink: &mut Sink<'_, '_>) {
    if !(v.is_ident(i + 1, "let") && v.is_ident(i + 2, "Ok") && v.punct(i + 3, b'(')) {
        return;
    }
    let Some(close) = v.closing(i + 3) else { return };
    if !assigns(v, close + 1) {
        return;
    }
    let Some(first) = condition_end(v, close + 2, true) else { return };
    if names_not_an_error(v, close + 2, first) {
        return;
    }
    let block = if v.pair(first, b'&', b'&') {
        let Some(block) = condition_end(v, first + 2, false) else { return };
        block
    } else {
        first
    };
    if !v.punct(block, b'{') {
        return;
    }
    let Some(end) = v.closing(block) else { return };
    if v.is_ident(end + 1, "else") {
        return;
    }
    sink.report(v.span(i, close), IF_LET_OK);
}

/// `.is_ok();` / `.is_err();`.
fn is_ok_statement(v: &View<'_, '_>, i: usize, sink: &mut Sink<'_, '_>) {
    if i > 0 && v.punct(i - 1, b'.') && v.punct(i + 1, b'(') && v.punct(i + 2, b')') && v.punct(i + 3, b';') {
        if i >= 2 && not_an_error(v, i - 2) {
            return;
        }
        sink.report(v.span(i - 1, i + 3), IS_OK_STATEMENT);
    }
}

/// `try_from(..)` and kin, then `.unwrap_or(`, `.unwrap_or_default()` or `.map_or(`.
fn conversion(v: &View<'_, '_>, i: usize, sink: &mut Sink<'_, '_>) {
    // `parse::<T>(`: the call's `(` after the turbofish.
    let mut open = i + 1;
    if v.colons(open) && v.punct(open + 2, b'<') {
        let Some(end) = super::scope_track::matching_angle_close(v, open + 2) else { return };
        open = end + 1;
    }
    if !v.punct(open, b'(') {
        return;
    }
    let Some(close) = v.closing(open) else { return };
    if v.punct(close + 1, b'.') && v.ident(close + 2).is_some_and(|w| DEFAULTS.contains(&w)) && v.punct(close + 3, b'(') {
        sink.report(v.span(i, close + 2), CONVERSION);
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{found, kinds, none, FILE};
    use crate::{Rule, Template};

    const R: Rule = Rule::DiscardedError;

    #[test]
    fn names_and_registration() {
        assert_eq!(R.name(), "discarded-error");
        assert_eq!(Rule::from_lint("discarded_error"), Some(R));
        assert_eq!(Template::DiscardedError.rule(), R);
    }

    /// Each kind fires on its shape; the control beside it (one token changed) does not. The
    /// comment names the line of the rule whose removal flips the pair.
    #[test]
    fn piped_results_and_match_conditions() {
        assert_eq!(found(R, "fn f() { r |> Result::ok }", FILE), [("ok", "|> Result::ok")]);
        assert_eq!(kinds(R, "fn f() { r |> ok(_) }"), ["ok"]);
        assert_eq!(kinds(R, "fn f() { r |> Result::or_else(_, move |_| Ok(1)) }"), ["closure-wildcard"]);
        assert_eq!(kinds(R, "fn f() { let _ = p |> try_read; }"), ["let-underscore"]);
        assert_eq!(kinds(R, "fn f() { if let Ok(v) = x.match { A => a(), B => b() } {} }"), ["if-let-ok"]);
        none(R, &[
            "fn f() { if let Ok(v) = x |> match { A => a(), B => b() } {} else { fail() } }",
            "fn f() { Err(_cause) |> handle }",
            "fn f() { r |> other::Result::ok }",
            "fn f() { r |> ok!(); }",
            "fn f() { xs.binary_search(k) |> Result::ok }",
            "fn f() { r |> ok |> ok_or(E) }",
            "fn f() { let _ = p |> try_read?; }",
            "fn f() { r |> or_else(|_| Err(E)) }",
        ]);
    }

    #[test]
    fn ok_and_its_controls() {
        assert_eq!(found(R, "fn f() { let m = fs.stat(p).ok(); }", FILE), [("ok", ".ok()")]);
        assert_eq!(kinds(R, "fn f() -> Option<u8> { Some(u8::from_str_radix(s, 16).ok()?) }"), ["ok"]);
        // `ok`'s `ok_or` check: the error is replaced by another and propagated.
        none(R, &["fn f() -> Result<u8, E> { r.ok().ok_or(E::Gone) }"]);
        // `ok`'s `not_an_error`: the insertion point is no error.
        none(R, &["fn f() -> Option<usize> { v.binary_search(&k).ok() }"]);
        none(R, &["fn f() -> Option<usize> { ((v.binary_search(&k))).ok() }"]);
        assert_eq!(kinds(R, "fn f() { wrap(v.binary_search(&k)).ok(); }"), ["ok"]);
        none(R, &["fn f() { v.binary_search_by::<fn() -> T>(cmp).ok() }"]);
        assert_eq!(kinds(R, "fn f() { a > (x).ok(); b > (y).ok(); }"), ["ok", "ok"]);
        // `exempt: TestBits::ANY`: test code.
        none(R, &["#[test]\nfn t() { let m = fs.stat(p).ok(); }"]);
    }

    #[test]
    fn let_underscore_and_its_controls() {
        assert_eq!(found(R, "fn f() { let _ = fs.remove(p); }", FILE), [("let-underscore", "let _ = fs.remove(p)")]);
        assert_eq!(kinds(R, "fn f() { _ = write!(out, \"x\"); }"), ["let-underscore"]);
        // `report_dropped_call`'s `)` check: the error is propagated; a name is no call.
        none(R, &["fn f() -> R { let _ = fs.remove(p)?; Ok(()) }", "fn f() { let _ = pid; }", "fn f() { let _: u8 = g(); }"]);
        // `assigns`: a comparison is no binding.
        none(R, &["fn f() { if x == _ {} }"]);
    }

    #[test]
    fn ignored_outer_call_does_not_own_argument_errors() {
        use crate::{Findings, RuleSet, Unit, lint};
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let rules = RuleSet::only(&[R, Rule::IgnoredFallibleResult]);
        let text = "fn f() { let _ = (tx.send(r.ok())); let _ = ((s.ok())); }";
        assert!(lint(&rules, &Unit { text, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert_eq!(out.list.len(), 3);
        assert_eq!(out.list.iter().filter(|f| f.template.rule() == R && f.range.of(text) == ".ok()").count(), 1);
    }

    #[test]
    fn closure_wildcard_and_its_controls() {
        assert_eq!(found(R, "fn f() { let t = r.unwrap_or_else(|_| 0); }", FILE), [("closure-wildcard", ".unwrap_or_else(|_|")]);
        assert_eq!(kinds(R, "fn f() { r.or_else(|_| Ok(1)) }"), ["closure-wildcard"]);
        // `stops_or_errs`: a stop or another error goes on as nothing.
        none(R, &[
            "fn f() { r.unwrap_or_else(|_| unreachable!(\"two holders\")) }",
            "fn f() { r.or_else(|_| Err(E::Other)) }",
            // A closure that reads the error.
            "fn f() { r.unwrap_or_else(|e| fail(e)) }",
            // `Option`'s takes no argument.
            "fn f() { o.unwrap_or_else(|| 0) }",
        ]);
    }

    #[test]
    fn err_wildcard_and_its_controls() {
        assert_eq!(found(R, "fn f() { match r { Ok(v) => v, Err(_) => 0 } }", FILE), [("err-wildcard", "Err(_)")]);
        assert_eq!(kinds(R, "fn f() { match r { Ok(v) => v, Err(_e) => 0 } }"), ["err-wildcard"]);
        assert_eq!(kinds(R, "fn f() { if let Err(..) = r { g() } }"), ["err-wildcard"]);
        assert_eq!(kinds(R, "fn f() { if let Err(_) = read(v.binary_search(&k)) {} }"), ["err-wildcard"]);
        none(R, &[
            // `stops_or_errs` after `=>`.
            "fn f() { match r { Ok(v) => v, Err(_) => panic!(\"no\") } }",
            "fn f() { match r { Ok(v) => v, Err(_) => return Err(E::Gone) } }",
            // `in_match_of_not_an_error`.
            "fn f() { match v.binary_search(&k) { Ok(i) => i, Err(_) => 0 } }",
            "fn f() { v.binary_search(&k).match { Ok(i) => i, Err(_) => 0 } }",
            "fn f() { v.binary_search(&k) |> match { Ok(i) => i, Err(_) => 0 } }",
            "fn f() { match (v.binary_search(&k)) { Ok(i) => i, Err(_) => 0 } }",
            "fn f() { match v.binary_search(&k) { Ok(i) => { g(i) }, Err(_) if b => 0, Err(_) => 1 } }",
            // A named error is read.
            "fn f() { match r { Ok(v) => v, Err(e) => return Err(e) } }",
            // An expression, not a pattern.
            "fn f() { g(Err(_x)); }",
        ]);
    }

    #[test]
    fn if_let_ok_and_its_controls() {
        assert_eq!(found(R, "fn f() { if let Ok(t) = clock.now() { use_it(t); } next(); }", FILE), [("if-let-ok", "if let Ok(t)")]);
        assert_eq!(kinds(R, "fn f() { if let Ok(t) = read() && ready(t) {} }"), ["if-let-ok"]);
        // The `else` check: the failure has a branch.
        none(R, &[
            "fn f() { if let Ok(t) = clock.now() { use_it(t); } else { return Err(E::Clock); } }",
            // `names_not_an_error`.
            "fn f() { if let Ok(at) = v.binary_search(&k) { v.remove(at); } }",
            "fn f() { if let Some(t) = o { use_it(t); } }",
        ]);
    }

    #[test]
    fn is_ok_statement_and_its_controls() {
        assert_eq!(found(R, "fn f() { fs.sync(d).is_ok(); }", FILE), [("is-ok-statement", ".is_ok();")]);
        // The `;` check: the answer is read.
        none(R, &["fn f() -> bool { fs.sync(d).is_ok() }", "fn f() { if r.is_err() { g() } }"]);
    }

    #[test]
    fn conversion_and_its_controls() {
        assert_eq!(found(R, "fn f() { let n = u32::try_from(len).unwrap_or(u32::MAX); }", FILE), [("conversion", "try_from(len).unwrap_or")]);
        assert_eq!(kinds(R, "fn f() { let n = s.parse::<u16>().unwrap_or_default(); }"), ["conversion"]);
        assert_eq!(kinds(R, "fn f() { let n = s.trim().parse::<Vec<u8>>().map_or(0, |v| v.len()); }"), ["conversion"]);
        // `DEFAULTS`: `?` and `map_err` propagate.
        none(R, &["fn f() -> R { let n = u32::try_from(len)?; Ok(()) }", "fn f() -> R { u32::try_from(len).map_err(E::from) }"]);
        // An `Option`'s `unwrap_or` from any other call is not known to be a `Result`'s.
        none(R, &["fn f() { let n = v.first().copied().unwrap_or(0); }"]);
    }
}
