#![blaze::spelling_table = "deduplicating set/map and Vec container names checked by the token-level collect-then-iter lint"]
//! `collect-then-iter` (`blaze::collect_then_iter`): warns by default on needless intermediate
//! `.collect()` calls that defeat stream fusion (`stream_fusion` + `inline` + `SROA`):
//! 1. Chained `.collect::<Vec<_>>().into_iter()` / `.collect().into_iter()` /
//!    `.collect::<Vec<_>>().iter()` / `.collect::<Vec<_>>().iter_mut()`.
//! 2. Single-use intermediate `let tmp: Vec<_> = expr.collect();` (or `.collect::<Vec<_>>()`)
//!    whose ONLY subsequent use is linear iteration (`for x in tmp` / `for x in &tmp` /
//!    `for x in tmp.into_iter()` / `tmp.into_iter().<pipeline>` / `tmp.iter().<pipeline>`).
//!
//! Carefully skips:
//! - deduplicating/sorting set, map, heap, or string targets (`HashSet`, `BTreeSet`, `HashMap`,
//!   `BTreeMap`, `BinaryHeap`, `String`, custom `FromIterator` types on `let` bindings),
//! - fallible validation barriers (`.collect::<Result<Vec<_>, _>>()?`),
//! - non-linear or `DoubleEndedIterator`-requiring chains (`.rev()`, `.windows()`, `.chunks()`,
//!   `.rposition()`, `.nth_back()`, `.next_back()`),
//! - borrow-release snapshots where the collected source receiver is referenced/mutated in
//!   intervening statements or inside the consuming loop (e.g. `map.remove(&k)`),
//! - multi-use, indexed, sorted, mutated, passed-to-function, or returned bindings,
//! - test code (`TestBits::ANY`) and `#[expect(blaze::collect_then_iter, reason = "...")]` /
//!   `#[allow(blaze::collect_then_iter)]` / `#![expect(blaze::collect_then_iter, reason = "...")]`.
//!
//! Dispatched directly from `Pass::on_word` on `W_COLLECT` (`SAW_COLLECT`), paying 0 ns on units
//! without `.collect`.

use crate::engine::K;
use crate::rules::func_scan::{
    find_enclosing_block_close, find_for_in_kw, find_stmt_semi, is_for_loop_start,
    is_inside_move_closure, iter_expr_consumes_buf, parse_let_binding_name, range_mentions_ident,
    skip_let_type_to_eq,
};
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close};
use crate::rules::{Kind, Module, Sink, View, find_loop_body_open, nested_item_end};
use crate::sequences::{W_INTO_ITER, W_ITER, W_ITER_MUT};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::CollectThenIter,
    template: Template::CollectThenIter,
    name: "collect-then-iter",
    lint: "collect_then_iter",
    version: 15,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "collect-then-iter",
            message: "`.collect()` allocates a temporary collection only to immediately iterate it: \
                      remove `.collect()` so `stream_fusion` + `inline` + `SROA` fuse the pipeline \
                      into one zero-allocation loop",
        },
        Kind {
            name: "collect-let-then-iter",
            message: "`.collect()` materializes a temporary `Vec` whose only use is linear iteration: \
                      remove `.collect()` and chain the iterator directly so `stream_fusion` + `inline` \
                      + `SROA` fuse the pipeline into one zero-allocation loop",
        },
    ],
};

const COLLECT_THEN_ITER: u8 = 0;
const COLLECT_LET_THEN_ITER: u8 = 1;

/// Target collection types whose `.collect::<T>()` performs semantic deduplication, sorting,
/// priority-queuing, string-joining, or fallible short-circuiting rather than a pure temp buffer.
const SEMANTIC_COLLECT_TYPES: [&str; 26] = [
    "Set",
    "Map",
    "FlatSet",
    "FlatMap",
    "OrderSet",
    "OrderMap",
    "HashSet",
    "BTreeSet",
    "IndexSet",
    "ByHashSet",
    "FxHashSet",
    "AHashSet",
    "UnmanagedSet",
    "FrameSet",
    "HashMap",
    "BTreeMap",
    "IndexMap",
    "ByHash",
    "FxHashMap",
    "AHashMap",
    "UnmanagedMap",
    "FrameMap",
    "BinaryHeap",
    "String",
    "Result",
    "Option",
];

/// Explicit sequential buffer types safe to deforest on single-use `let` bindings.
const VEC_LIKE_COLLECT_TYPES: [&str; 7] = [
    "Vec",
    "SVec",
    "StdVec",
    "SmallVec",
    "TinyVec",
    "ArrayVec",
    "VecDeque",
];

/// Iterator methods that require `DoubleEndedIterator` or a materialized slice/exact length.
const NON_LINEAR_ITER_METHODS: [&str; 7] = [
    "rev",
    "rposition",
    "nth_back",
    "next_back",
    "as_slice",
    "len",
    "is_empty",
];

/// Terminal iterator consumers that produce a value rather than returning an iterator that could
/// depend on owned storage outliving a local borrow.
const TERMINAL_ITER_METHODS: [&str; 13] = [
    "sum",
    "product",
    "count",
    "for_each",
    "try_for_each",
    "fold",
    "try_fold",
    "reduce",
    "any",
    "all",
    "find",
    "find_map",
    "position",
];

/// A method needs `()`. A pipe target can be bare or spell out the input slot.
fn after_unary_call(view: &View<'_, '_>, args: usize, pipe: bool) -> Option<usize> {
    if !view.punct(args, b'(') {
        return (pipe && crate::loop_tokens::terminal_target(view, args - 1)).then_some(args);
    }
    let close = view.closing(args)?;
    let empty = close == args + 1;
    let placeholder = pipe && view.is_ident(args + 1, "_")
        && (close == args + 2 || (close == args + 3 && view.punct(args + 2, b',')));
    (empty || placeholder).then_some(close + 1)
}

/// Fused single-pass entry point for method and pipe calls to `collect`.
#[inline]
pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    if i == 0 || view.tok(i).is_some_and(|tok| tok.in_comptime()) {
        return;
    }
    let pipe = view.after_pipe(i);
    let operator = if pipe { i - 2 } else { i - 1 };
    let mut cur = i + 1;

    // Optional turbofish `::<Type>`.
    let mut turbo_range: Option<(usize, usize)> = None;
    if view.colons(cur) && view.punct(cur + 2, b'<') {
        let Some(gt) = matching_angle_close(view, cur + 2) else {
            return;
        };
        turbo_range = Some((cur + 3, gt));
        cur = gt + 1;
    }

    let Some(after_collect) = after_unary_call(view, cur, pipe) else { return };

    // 1. Inline chained `.collect().into_iter()` / `.iter()` / `.iter_mut()`.
    let iter_pipe = view.pair(after_collect, b'|', b'>');
    if view.punct(after_collect, b'.') || iter_pipe {
        if turbo_range.is_some_and(|(from, gt)| turbofish_is_semantic(view, from, gt)) {
            return;
        }
        let iter_tok = after_collect + if iter_pipe { 2 } else { 1 };
        if !view
            .tok(iter_tok)
            .is_some_and(|t| matches!(t.word(), W_INTO_ITER | W_ITER | W_ITER_MUT))
        {
            return;
        }
        let Some(after_iter) = after_unary_call(view, iter_tok + 1, iter_pipe) else { return };
        // Skip `.collect().into_iter().rev()` etc. where `.collect()` provides `DoubleEndedIterator`.
        if (view.punct(after_iter, b'.')
            && view.ident(after_iter + 1).is_some_and(|m| NON_LINEAR_ITER_METHODS.contains(&m)))
            || (view.pair(after_iter, b'|', b'>')
                && view.ident(after_iter + 2).is_some_and(|m| NON_LINEAR_ITER_METHODS.contains(&m)))
        {
            return;
        }
        if is_locally_allowed(view, i, "collect_then_iter") {
            return;
        }
        sink.report(view.span(operator, after_iter - 1), COLLECT_THEN_ITER);
        return;
    }

    // 2. Single-use intermediate `let [mut] tmp [: Vec<_>] = <expr>.collect[::<Vec<_>>]();`.
    if view.punct(after_collect, b';') {
        check_let_binding(view, sink, operator, turbo_range, after_collect);
    }
}

/// Inspects a statement ending in `.collect[::<...>]();` to detect a single-use intermediate
/// `Vec` binding whose sole subsequent use in its enclosing block is linear iteration.
fn check_let_binding(
    view: &View<'_, '_>,
    sink: &mut Sink<'_, '_>,
    dot: usize,
    turbo_range: Option<(usize, usize)>,
    semi_idx: usize,
) {
    let Some((let_idx, eq_idx)) = find_enclosing_let(view, dot) else {
        return;
    };
    let Some(name) = parse_let_binding_name(view, let_idx) else {
        return;
    };
    let after_name = if view.is_ident(let_idx + 1, "mut") { let_idx + 3 } else { let_idx + 2 };
    let ty_range = if view.punct(after_name, b':') && !view.colons(after_name) && after_name + 1 < eq_idx {
        Some((after_name + 1, eq_idx))
    } else {
        None
    };

    // Require at least one explicit sequential Vec-like type annotation or turbofish so custom
    // `FromIterator` / set / map / Result / Option types NEVER produce false positives.
    let mut saw_vec_type = false;
    if let Some((from, to)) = ty_range {
        if !outermost_type_is_vec_like(view, from, to) {
            return;
        }
        saw_vec_type = true;
    }
    if let Some((from, to)) = turbo_range {
        if !outermost_type_is_vec_like(view, from, to) {
            return;
        }
        saw_vec_type = true;
    }
    if !saw_vec_type {
        return;
    }

    // Skip if RHS contains `.await` (moving async suspension across loop iterations changes semantics).
    if range_has_await(view, eq_idx + 1, dot) {
        return;
    }

    let Some(block_close) = find_enclosing_block_close(view, let_idx) else {
        return;
    };
    // A run of distinct bindings would otherwise rescan every suffix of a
    // large block. Decline advice unless the *whole* use interval fits.
    if semi_idx >= block_close || block_close - semi_idx > 4096 {
        return;
    }

    // Count ALL variable uses of `name` in the rest of the enclosing block (up to any shadow).
    let Some(use_idx) = find_sole_use(view, semi_idx + 1, block_close, name) else {
        return;
    };

    // Extract root receiver of the `.collect()` chain to protect borrow-release snapshots
    // (e.g. `let keys: Vec<_> = map.keys().copied().collect(); for k in keys { map.remove(&k); }`).
    let source_root = extract_source_root(view, eq_idx + 1, dot);

    // Form A: `for <pat> in tmp` / `&tmp` / `&mut tmp` / `&uniq tmp` / `tmp.iter()` / `tmp.into_iter()`.
    if let Some((for_idx, loop_close)) = match_sole_for_consumer(view, semi_idx + 1, block_close, use_idx, name) {
        if source_root.is_some_and(|root| range_mentions_ident(view, semi_idx + 1, loop_close + 1, root)) {
            return;
        }
        if is_locally_allowed(view, let_idx, "collect_then_iter")
            || is_locally_allowed(view, for_idx, "collect_then_iter")
        {
            return;
        }
        sink.report(view.span(let_idx, semi_idx), COLLECT_LET_THEN_ITER);
        return;
    }

    // Form B: direct chained iterator pipeline `tmp.into_iter().<adapter>...` / `tmp.iter().<adapter>...`.
    if let Some(consumer_end) = match_sole_pipeline_consumer(view, semi_idx + 1, block_close, use_idx) {
        if source_root.is_some_and(|root| {
            range_mentions_ident(view, semi_idx + 1, (consumer_end + 1).min(block_close), root)
        }) {
            return;
        }
        if is_locally_allowed(view, let_idx, "collect_then_iter")
            || is_locally_allowed(view, use_idx, "collect_then_iter")
        {
            return;
        }
        sink.report(view.span(let_idx, semi_idx), COLLECT_LET_THEN_ITER);
    }
}

/// Walks backward from `dot` (before `collect`) at expression depth 0 to find a directly enclosing
/// `let [mut] <name> [: <ty>] = <rhs>.collect();`, returning `(let_idx, eq_idx)`.
fn find_enclosing_let(view: &View<'_, '_>, dot: usize) -> Option<(usize, usize)> {
    // 1. Walk backward over the RHS to find the depth-0 `=`.
    let mut p = dot;
    let mut eq_idx: Option<usize> = None;
    // Bounded: `p` strictly decreases down to 0.
    while p > 0 {
        p -= 1;
        let tok = view.tok(p)?;
        if tok.in_attr() {
            continue;
        }
        match tok.k {
            K::P(b')' | b']' | b'}') => {
                let open = view.opening(p)?;
                p = open;
            }
            K::P(b'(' | b'[' | b'{' | b';') => return None,
            K::P(b'=') => {
                let is_eq_eq = view.pair(p, b'=', b'=') || (p > 0 && view.pair(p - 1, b'=', b'='));
                let is_fat_arrow = view.pair(p, b'=', b'>');
                let is_cmp_or_op_eq = p > 0
                    && matches!(
                        view.kind(p - 1),
                        Some(K::P(b'!' | b'<' | b'>' | b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^'))
                    )
                    && view.touching(p - 1);
                if !is_eq_eq && !is_fat_arrow && !is_cmp_or_op_eq {
                    eq_idx = Some(p);
                    break;
                }
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
    let eq = eq_idx?;

    // 2. Walk backward from `eq` past optional `: <ty>` and `[mut] <name>` to find `let`.
    let mut q = eq;
    let mut angle_depth = 0u32;
    // Bounded: `q` strictly decreases down to 0.
    while q > 0 {
        q -= 1;
        let tok = view.tok(q)?;
        if tok.in_attr() {
            continue;
        }
        match tok.k {
            K::P(b')' | b']' | b'}') => {
                let open = view.opening(q)?;
                q = open;
            }
            K::P(b'>') if !view.after_pipe(q + 1) && !(q > 0 && view.pair(q - 1, b'-', b'>')) => {
                angle_depth = angle_depth.saturating_add(1);
            }
            K::P(b'<') => angle_depth = angle_depth.saturating_sub(1),
            K::P(b'(' | b'[' | b'{' | b';') => return None,
            K::Ident if angle_depth == 0 && !tok.after_dot() && !tok.after_colons() && view.is_ident(q, "let") => {
                // Verify `skip_let_type_to_eq` agrees with `eq` (ensuring a clean simple `let`).
                let after_name = if view.is_ident(q + 1, "mut") { q + 3 } else { q + 2 };
                if skip_let_type_to_eq(view, after_name) == Some(eq) {
                    return Some((q, eq));
                }
                return None;
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
    None
}

/// Returns the token index of `name` if and only if `name` is referenced EXACTLY ONCE in
/// `from..to` (stopping at a top-level shadow of `name`, skipping nested items and attributes).
fn find_sole_use(view: &View<'_, '_>, from: usize, to: usize, name: &str) -> Option<usize> {
    let mut found_idx: Option<usize> = None;
    let mut k = from;
    let mut brace_depth = 0u32;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        let Some(tok) = view.tok(k) else { break };
        if tok.in_attr() {
            k += 1;
            continue;
        }
        match tok.k {
            K::P(b'{') => brace_depth = brace_depth.saturating_add(1),
            K::P(b'}') => brace_depth = brace_depth.saturating_sub(1),
            K::Ident if !tok.after_dot() && !tok.after_colons() && !tok.is_decl_name() => {
                if brace_depth == 0
                    && view.is_ident(k, "let")
                    && parse_let_binding_name(view, k) == Some(name)
                {
                    // Check initializer of the shadowing `let` for reads of the old binding.
                    let after_name = if view.is_ident(k + 1, "mut") { k + 3 } else { k + 2 };
                    let Some(eq) = skip_let_type_to_eq(view, after_name) else { break };
                    let Some(semi) = find_stmt_semi(view, eq + 1, to) else { break };
                    let mut r = eq + 1;
                    while r < semi {
                        if view.tok(r).is_some_and(|rtok| {
                            !rtok.in_attr() && !rtok.after_dot() && !rtok.after_colons() && !rtok.is_decl_name()
                        }) && view.is_ident(r, name) {
                            if found_idx.is_some() {
                                return None;
                            }
                            found_idx = Some(r);
                        }
                        r += 1;
                    }
                    break;
                }
                if view.is_ident(k, name) {
                    if found_idx.is_some() {
                        return None;
                    }
                    found_idx = Some(k);
                }
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        k += 1;
    }
    found_idx
}

/// Checks if the sole use at `use_idx` is the linear iterator expression of a `for` loop
/// (`for x in tmp`, `for x in &tmp`, `for x in tmp.iter()`, `for x in tmp.into_iter()`, ...).
fn match_sole_for_consumer(
    view: &View<'_, '_>,
    after_let: usize,
    block_close: usize,
    use_idx: usize,
    name: &str,
) -> Option<(usize, usize)> {
    // Walk back past `&`, `&mut`, `&uniq` to find `in`.
    let mut in_kw = use_idx;
    if in_kw > after_let && matches!(view.ident(in_kw - 1), Some("mut" | "uniq")) {
        in_kw -= 1;
    }
    if in_kw > after_let && view.punct(in_kw - 1, b'&') {
        in_kw -= 1;
    }
    if in_kw <= after_let || !view.is_ident(in_kw - 1, "in") {
        return None;
    }
    in_kw -= 1;

    // Walk back from `in_kw` across `<pat>` to find the `for` keyword.
    let mut p = in_kw;
    let mut for_idx: Option<usize> = None;
    // Bounded: `p` strictly decreases down to `after_let`.
    while p > after_let {
        p -= 1;
        let tok = view.tok(p)?;
        if tok.in_attr() {
            continue;
        }
        match tok.k {
            K::P(b')' | b']' | b'}') => {
                let open = view.opening(p)?;
                if open < after_let {
                    return None;
                }
                p = open;
            }
            K::P(b'(' | b'[' | b'{' | b';') => return None,
            K::Ident if is_for_loop_start(view, p) => {
                for_idx = Some(p);
                break;
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
    let for_i = for_idx?;
    let loop_open = find_loop_body_open(view, for_i + 1)?;
    let loop_close = view.closing(loop_open)?;
    if loop_close >= block_close || find_for_in_kw(view, for_i, loop_open) != Some(in_kw) {
        return None;
    }
    if !iter_expr_consumes_buf(view, in_kw + 1, loop_open, name) {
        return None;
    }
    Some((for_i, loop_close))
}

/// Checks if the sole use at `use_idx` is a chained linear iterator pipeline
/// `tmp.into_iter().<adapter>...` / `tmp.iter().<adapter>...` / `tmp.iter_mut().<adapter>...`.
/// Returns the end token index of the consuming statement/chain.
fn match_sole_pipeline_consumer(
    view: &View<'_, '_>,
    after_let: usize,
    block_close: usize,
    use_idx: usize,
) -> Option<usize> {
    if use_idx + 6 >= block_close {
        return None;
    }
    if !view.punct(use_idx + 1, b'.') {
        return None;
    }
    if !view
        .tok(use_idx + 2)
        .is_some_and(|t| matches!(t.word(), W_INTO_ITER | W_ITER | W_ITER_MUT))
    {
        return None;
    }
    if !view.punct(use_idx + 3, b'(') || !view.punct(use_idx + 4, b')') {
        return None;
    }
    // Must be chained with a method (skips bare `return tmp.into_iter()` and `take_iter(tmp.into_iter())`).
    if !view.punct(use_idx + 5, b'.') {
        return None;
    }
    // Reject non-linear / DoubleEnded methods immediately after `.iter()`/`.into_iter()`.
    if view.ident(use_idx + 6).is_some_and(|m| NON_LINEAR_ITER_METHODS.contains(&m)) {
        return None;
    }
    // Skip if inside a `move |...|` closure that might require owned capture.
    if is_inside_move_closure(view, after_let, use_idx) {
        return None;
    }
    // Walk forward along the `.method(...)` chain to find the last method name and chain end.
    let mut cur = use_idx + 5;
    let mut last_method: Option<&str> = None;
    // Bounded: advances `cur` strictly forward up to `block_close`.
    while cur < block_close && view.punct(cur, b'.') {
        let m = view.ident(cur + 1)?;
        if NON_LINEAR_ITER_METHODS.contains(&m) {
            return None;
        }
        last_method = Some(m);
        let mut next = cur + 2;
        if next + 2 < block_close && view.colons(next) && view.punct(next + 2, b'<') {
            let gt = matching_angle_close(view, next + 2)?;
            next = gt + 1;
        }
        if next < block_close && view.punct(next, b'(') {
            let close = view.closing(next)?;
            cur = close + 1;
        } else {
            // A field, `.await` or postfix `.match` is not a method call.
            return None;
        }
    }

    // If this pipeline is a tail expression or `return` expression, only fire when it ends in a
    // terminal consumer (`.sum()`, `.count()`, `.any()`, etc.) so `fn f() -> impl Iterator` never
    // gets a false positive on owned `tmp.into_iter().map(...)`.
    let is_terminal = last_method.is_some_and(|m| TERMINAL_ITER_METHODS.contains(&m));
    let is_returned_expr = is_return_or_tail(view, after_let, block_close, use_idx, cur);
    if is_returned_expr && !is_terminal {
        return None;
    }

    Some(cur.min(block_close.saturating_sub(1)))
}

/// True when the expression `use_idx..chain_end` is part of a `return ...` statement or is the
/// trailing expression of the enclosing block ending at `block_close`.
fn is_return_or_tail(
    view: &View<'_, '_>,
    after_let: usize,
    block_close: usize,
    use_idx: usize,
    chain_end: usize,
) -> bool {
    if chain_end >= block_close || view.punct(chain_end, b'}') {
        return true;
    }
    // Check if preceded at statement depth by `return`.
    let mut p = use_idx;
    // Bounded: `p` strictly decreases down to `after_let`.
    while p > after_let {
        p -= 1;
        let Some(tok) = view.tok(p) else { break };
        if tok.in_attr() {
            continue;
        }
        match tok.k {
            K::P(b')' | b']' | b'}') => match view.opening(p) {
                Some(open) if open >= after_let => p = open,
                Some(_) | None => break,
            },
            K::P(b';' | b'{') => break,
            K::Ident if !tok.after_dot() && !tok.after_colons() && view.is_ident(p, "return") => {
                return true;
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
    false
}

/// Extracts the leading receiver identifier of `<expr>.collect()` (e.g. `map` in
/// `map.keys().copied().collect()`, `self` in `self.entries.iter().collect()`).
fn extract_source_root<'u>(view: &View<'u, '_>, from: usize, to: usize) -> Option<&'u str> {
    let mut k = from;
    // Bounded: skips leading unary `&`, `mut`, `uniq`, `*`, `(`.
    while k < to {
        if view.punct(k, b'&') || view.punct(k, b'*') || view.punct(k, b'(') {
            k += 1;
            continue;
        }
        if matches!(view.ident(k), Some("mut" | "uniq")) {
            k += 1;
            continue;
        }
        break;
    }
    let root = view.ident(k)?;
    if k + 1 < to && (view.punct(k + 1, b'.') || view.punct(k + 1, b'[')) {
        Some(root)
    } else {
        None
    }
}

/// True when `from..to` (skipping nested items) contains `.await`.
fn range_has_await(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        if view.tok(k).is_some_and(|tok| !tok.in_attr() && tok.after_dot()) && view.is_ident(k, "await") {
            return true;
        }
        k += 1;
    }
    false
}

/// Checks the outermost type name inside `::<...>` (stopping before nested `<...>`).
fn turbofish_is_semantic(view: &View<'_, '_>, from: usize, gt: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` up to `gt` or nested `<`.
    while k < gt {
        if view.punct(k, b'<') || view.punct(k, b'(') || view.punct(k, b'[') {
            break;
        }
        if view.ident(k).is_some_and(|ident| SEMANTIC_COLLECT_TYPES.contains(&ident)) {
            return true;
        }
        k += 1;
    }
    false
}

/// True when the outermost type name in `from..to` (ignoring module path segments `std::vec::`)
/// is a known sequential Vec-like buffer (`VEC_LIKE_COLLECT_TYPES`).
fn outermost_type_is_vec_like(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    let mut last_ident: Option<&str> = None;
    let mut k = from;
    // Bounded: advances `k` up to `to` or nested `<`/`(`/ `[`.
    while k < to {
        if view.punct(k, b'<') || view.punct(k, b'(') || view.punct(k, b'[') {
            break;
        }
        if let Some(ident) = view.ident(k) {
            last_ident = Some(ident);
        }
        k += 1;
    }
    last_ident.is_some_and(|ident| VEC_LIKE_COLLECT_TYPES.contains(&ident))
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::CollectThenIter;

    #[test]
    fn pipe_stages_and_postfix_match_are_distinct() {
        assert_eq!(
            found(R, "fn f() { xs.iter() |> collect::<Vec<_>> |> into_iter; }", FILE),
            [("collect-then-iter", "|> collect::<Vec<_>> |> into_iter")]
        );
        assert_eq!(
            found(R, "fn f() { let v: Vec<_> = xs.iter() |> collect(_); for x in v { emit(x); } }", FILE),
            [("collect-let-then-iter", "let v: Vec<_> = xs.iter() |> collect(_);")]
        );
        none(R, &[
            "fn f() { xs.iter() |> collect::<HashSet<_>> |> into_iter; }",
            "fn f() { xs.iter().collect::<Vec<_>>() |> iter::consume; }",
            "fn f() { xs.iter().collect::<Vec<_>>() |> iter!(); }",
            "fn f() { xs.iter().collect::<Vec<_>>() |> into_iter |> rev; }",
            "fn f() { let v: Vec<_> = xs.iter().collect(); v.into_iter().match { it => consume(it) }; }",
            "fn f() { comptime { xs.iter().collect::<Vec<_>>().iter(); } }",
        ]);
    }

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "collect-then-iter");
        assert!(Rule::from_name("collect-then-iter") == Some(R));
        assert!(R.lint() == Some("collect_then_iter"));
        assert!(Rule::from_lint("collect_then_iter") == Some(R));
        assert!(Template::CollectThenIter.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::collect_then_iter)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_collect_immediately_followed_by_iter_or_into_iter() {
        assert!(
            found(R, "fn f(xs: &[u32]) { for x in xs.iter().map(|x| x + 1).collect::<Vec<_>>().into_iter() {} }", FILE)
                == [("collect-then-iter", ".collect::<Vec<_>>().into_iter()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) -> usize { xs.iter().filter(|x| **x > 0).collect::<Vec<_>>().iter().count() }", FILE)
                == [("collect-then-iter", ".collect::<Vec<_>>().iter()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { let _ = xs.iter().collect().into_iter(); }", FILE)
                == [("collect-then-iter", ".collect().into_iter()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { let _ = xs.iter().collect::<std::vec::Vec<u32>>().iter_mut(); }", FILE)
                == [("collect-then-iter", ".collect::<std::vec::Vec<u32>>().iter_mut()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { let _ = xs.iter().collect().iter(); }", FILE)
                == [("collect-then-iter", ".collect().iter()")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[u32]) { let _ = xs.iter().collect::<Vec<_>>().into_iter(); }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains("stream_fusion"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("zero-allocation"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("remove `.collect()`"), "msg: {}", msg.as_str());
    }

    #[test]
    fn flags_single_use_let_collect_then_iter() {
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { let tmp: Vec<_> = xs.iter().map(|x| x + 1).collect(); for x in tmp { emit(x); } }",
                FILE,
            ) == [("collect-let-then-iter", "let tmp: Vec<_> = xs.iter().map(|x| x + 1).collect();")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { let tmp = xs.iter().copied().collect::<Vec<_>>(); for &x in &tmp { emit(x); } }",
                FILE,
            ) == [("collect-let-then-iter", "let tmp = xs.iter().copied().collect::<Vec<_>>();")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { let tmp: Vec<u32> = xs.iter().copied().collect(); for x in tmp.into_iter() { emit(x); } }",
                FILE,
            ) == [("collect-let-then-iter", "let tmp: Vec<u32> = xs.iter().copied().collect();")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> u32 { let tmp: Vec<u32> = xs.iter().copied().collect(); let s: u32 = tmp.into_iter().filter(|x| *x > 0).sum(); s }",
                FILE,
            ) == [("collect-let-then-iter", "let tmp: Vec<u32> = xs.iter().copied().collect();")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> u32 { let tmp = xs.iter().copied().collect::<Vec<_>>(); tmp.into_iter().sum() }",
                FILE,
            ) == [("collect-let-then-iter", "let tmp = xs.iter().copied().collect::<Vec<_>>();")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { if flag { work(); } let tmp: Vec<_> = xs.iter().map(|x| { x * 2 }).collect(); tmp.iter().for_each(|x| emit(*x)); }",
                FILE,
            ) == [("collect-let-then-iter", "let tmp: Vec<_> = xs.iter().map(|x| { x * 2 }).collect();")]
        );
        // Source referenced ONLY AFTER the consuming loop still fires cleanly.
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> usize { let tmp: Vec<_> = xs.iter().copied().collect(); for x in tmp { emit(x); } xs.len() }",
                FILE,
            ) == [("collect-let-then-iter", "let tmp: Vec<_> = xs.iter().copied().collect();")]
        );
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_on_valid_collects_sets_fallible_and_tests() {
        none(
            R,
            &[
                // Chained iterator adapters directly: zero warnings.
                "fn f(xs: &[u32]) -> usize { xs.iter().map(|x| x + 1).filter(|x| *x > 2).count() }",
                // Collecting into a variable that is sorted / indexed / returned / checked / multi-use.
                "fn f(xs: &[u32]) -> Vec<u32> { let mut v: Vec<u32> = xs.iter().copied().collect(); v.sort(); v }",
                "fn f(xs: &[u32]) { let mut v: Vec<u32> = xs.iter().copied().collect(); v.sort(); for x in v { emit(x); } }",
                "fn f(xs: &[u32]) { let v: Vec<u32> = xs.iter().copied().collect(); if v.is_empty() { return; } for x in v { emit(x); } }",
                "fn f(xs: &[u32]) { let v: Vec<u32> = xs.iter().copied().collect(); let first = v[0]; emit(first); }",
                "fn f(xs: &[u32]) { let v: Vec<u32> = xs.iter().copied().collect(); for &x in &v { emit(x); } for &x in &v { emit(x); } }",
                "fn f(xs: &[u32]) { let v: Vec<u32> = xs.iter().copied().collect(); consume(&v); }",
                "fn f(xs: &[u32]) -> Vec<u32> { let v: Vec<u32> = xs.iter().copied().collect(); v }",
                // Non-linear iteration (`.rev()`, `.windows()`, `.chunks()`) needs materialized Vec.
                "fn f(xs: &[u32]) { let v: Vec<u32> = xs.iter().copied().collect(); for x in v.into_iter().rev() { emit(x); } }",
                "fn f(xs: &[u32]) { let v: Vec<u32> = xs.iter().copied().collect(); for w in v.windows(2) { emit(w); } }",
                "fn f(xs: &[u32]) { for x in xs.iter().copied().collect::<Vec<_>>().into_iter().rev() { emit(x); } }",
                // Borrow-release snapshot: mutating the source map/self during or before iteration.
                "fn f(map: &mut HashMap<u32, u32>) { let keys: Vec<_> = map.keys().copied().collect(); for k in keys { map.remove(&k); } }",
                "fn f(&mut self) { let items: Vec<_> = self.entries.iter().copied().collect(); self.entries.clear(); for x in items { self.add(x); } }",
                // Returning owned iterator out of function or passing concrete `vec::IntoIter` to callee.
                "fn f(xs: &[u32]) -> impl Iterator<Item = u32> { let v: Vec<u32> = xs.iter().copied().collect(); v.into_iter().map(|x| x + 1) }",
                "fn f(xs: &[u32]) { let v: Vec<u32> = xs.iter().copied().collect(); take_vec_iter(v.into_iter()); }",
                // Deduplicating / sorting / heap / custom `FromIterator` targets are semantically meaningful.
                "fn f(xs: &[u32]) { for x in xs.iter().copied().collect::<bstd::cap::Set<_>>().into_iter() {} }",
                "fn f(xs: &[(u32, u32)]) { for pair in xs.iter().copied().collect::<Map<_, _>>().into_iter() {} }",
                "fn f(xs: &[u32]) { for x in xs.iter().copied().collect::<HashSet<_>>().into_iter() {} }",
                "fn f(xs: &[u32]) { for x in xs.iter().copied().collect::<std::collections::BTreeSet<_>>().into_iter() {} }",
                "fn f(xs: &[u32]) { for x in xs.iter().copied().collect::<BinaryHeap<_>>().into_iter() {} }",
                "fn f(xs: &[(u32, u32)]) { for (k, v) in xs.iter().copied().collect::<HashMap<_, _>>().into_iter() {} }",
                "fn f(xs: &[u32]) { let set: HashSet<_> = xs.iter().copied().collect(); for x in set { emit(x); } }",
                "fn f(xs: &[u32]) { let custom: MyDedup = xs.iter().copied().collect(); for x in custom { emit(x); } }",
                // Fallible validation barrier via `?` before iterating.
                "fn f(xs: &[&str]) -> Result<(), E> { for x in xs.iter().map(|s| s.parse::<u32>()).collect::<Result<Vec<_>, _>>()?.into_iter() {} Ok(()) }",
                "fn f(xs: &[&str]) -> Result<(), E> { let v: Vec<_> = xs.iter().map(|s| s.parse::<u32>()).collect::<Result<Vec<_>, _>>()?; for x in v { emit(x); } Ok(()) }",
                // Non-iterator methods on collected result.
                "fn f(xs: &[u32]) -> usize { xs.iter().collect::<Vec<_>>().len() }",
                // Comments and string literals never trigger.
                "const S: &str = \"xs.iter().collect::<Vec<_>>().into_iter()\";",
                // Scoped allows & expects.
                "#[allow(blaze::collect_then_iter)]\nfn f(xs: &[u32]) { let _ = xs.iter().collect::<Vec<_>>().into_iter(); }",
                "fn f(xs: &[u32]) { #[expect(blaze::collect_then_iter, reason = \"borrow release\")] let _ = xs.iter().collect::<Vec<_>>().into_iter(); }",
                "fn f(xs: &[u32]) { #[expect(blaze::collect_then_iter, reason = \"borrow release\")] let v: Vec<_> = xs.iter().copied().collect(); for x in v { emit(x); } }",
                "#![allow(blaze::collect_then_iter)]\nfn f(xs: &[u32]) { let _ = xs.iter().collect().into_iter(); }",
                // Test code is exempt.
                "#[test]\nfn t() { let _ = [1, 2].iter().collect::<Vec<_>>().into_iter(); }",
                "#[cfg(test)]\nmod tests { fn h(xs: &[u32]) { let v: Vec<_> = xs.iter().copied().collect(); for x in v { emit(x); } } }",
            ],
        );

        let partial = "fn f(xs: &[u32]) { #[allow(blaze::collect_then_iter)] let _ = xs.iter().collect().into_iter(); let _ = xs.iter().collect::<Vec<_>>().iter(); }";
        assert!(found(R, partial, FILE) == [("collect-then-iter", ".collect::<Vec<_>>().iter()")]);
        assert!(found(R, "fn f(xs: &[u32]) { let _ = xs.iter().collect().into_iter(); }", Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
