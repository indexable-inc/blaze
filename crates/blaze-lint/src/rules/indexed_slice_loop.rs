#![blaze::spelling_table = "loop header, length, and mutating slice method names checked by the token-level indexed-slice-loop lint"]
//! `indexed-slice-loop` (`blaze::indexed_slice_loop`): warns by default on manual indexed slice
//! scans (`for i in 0..<expr>.len() { .. x[i] .. }` and `while i < <expr>.len() { .. x[i] .. }`)
//! where `.iter()`, `.iter().enumerate()`, `.windows(2)`, `bstd::iter::zip_exact()`, or
//! `eq_ignore_ascii_case()` eliminates per-element bounds checks, avoids silent truncation, and
//! enables auto-vectorization.
//!
//! Carefully skips:
//! - loops that never index any slice by `i` (e.g. `i` used purely as a counter/value),
//! - `while` loops that mutate `i` non-monotonically (`i += 2`, `i = next`, conditional advances,
//!   `&mut i`) or carry extra `&&`/`||` scanner predicates,
//! - complex stride/offset/slicing expressions (`buf[i * 2]`, `buf[i + k]`, `s[i..]`),
//! - loops that structurally mutate the indexed `Vec` (`push`/`pop`/`resize`/...) or write `a[i]`
//!   while also reading `a[other]`,
//! - test code (`TestBits::ANY`), and locally allowed scopes (`#[allow(blaze::indexed_slice_loop)]`
//!   / `#[expect(blaze::indexed_slice_loop)]` / `#![allow(blaze::indexed_slice_loop)]`).

use crate::engine::K;
use crate::rules::scope_track::{AttrStep, ScopeTrack, is_method_at};
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::IndexedSliceLoop,
    template: Template::IndexedSliceLoop,
    name: "indexed-slice-loop",
    lint: "indexed_slice_loop",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "indexed-slice-loop",
            message: "manual indexed slice loop pays per-element bounds checks and inhibits \
                      auto-vectorization: prefer `.iter()` / `.iter_mut()` (or `.windows()` for \
                      neighbors, `bstd::iter::zip_exact()` for parallel slices, \
                      `eq_ignore_ascii_case()` for ASCII comparisons; \
                      `#[allow(blaze::indexed_slice_loop)]` to silence)",
        },
        Kind {
            name: "indexed-slice-enumerate",
            message: "manual indexed slice loop pays per-element bounds checks and inhibits \
                      auto-vectorization: prefer `.iter().enumerate()` / \
                      `.iter_mut().enumerate()` (`#[allow(blaze::indexed_slice_loop)]` to silence)",
        },
        Kind {
            name: "indexed-multi-slice-loop",
            message: "manual lockstep indexed loop over multiple slices pays per-element bounds \
                      checks and inhibits auto-vectorization: prefer `bstd::iter::zip_exact()` / \
                      `try_zip_exact()` / `zip_exact_mut()` (single upfront length check, zero \
                      bounds checks, no silent truncation) or `eq_ignore_ascii_case()` for ASCII \
                      byte comparisons (`#[allow(blaze::indexed_slice_loop)]` to silence)",
        },
        Kind {
            name: "indexed-window-loop",
            message: "manual neighbor-indexed slice loop pays per-element bounds checks and \
                      inhibits auto-vectorization: prefer `.windows(2)` (or \
                      `.array_windows::<2>()`) (`#[allow(blaze::indexed_slice_loop)]` to silence)",
        },
    ],
    check,
};

const INDEXED_SLICE_LOOP: u8 = 0;
const INDEXED_SLICE_ENUMERATE: u8 = 1;
const INDEXED_MULTI_SLICE_LOOP: u8 = 2;
const INDEXED_WINDOW_LOOP: u8 = 3;

const MAX_TRACKED_SLICES: usize = 8;

const STRUCTURAL_MUT_METHODS: [&str; 16] = [
    "push",
    "pop",
    "insert",
    "remove",
    "swap_remove",
    "extend",
    "truncate",
    "clear",
    "resize",
    "drain",
    "retain",
    "splice",
    "insert_shift",
    "remove_shift",
    "push_within_capacity",
    "try_push",
];

const NON_RECEIVER_KEYWORDS: [&str; 22] = [
    "return", "in", "match", "if", "else", "let", "mut", "const", "ref", "as", "yield", "break",
    "continue", "where", "type", "fn", "pub", "for", "while", "loop", "move", "unsafe",
];

struct LoopMatch<'u> {
    idx_name: &'u str,
    header_end: usize,
    body_open: usize,
    body_close: usize,
    is_while: bool,
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut track = ScopeTrack::new();
    let mut i = 0;
    // Bounded: each iteration advances `i` strictly forward up to `len`.
    while i < len {
        match track.step_attr(view, i, "indexed_slice_loop") {
            AttrStep::AllowWholeUnit => return,
            AttrStep::SkipTo(next) => {
                i = next;
                continue;
            }
            AttrStep::NotAttr => {}
        }

        let in_impl_header = track.in_impl_header();
        track.step_token(view, i);

        if !track.is_allowed(i) {
            let matched = if !in_impl_header && view.is_ident(i, "for") {
                match_for_len_loop(view, i)
            } else if view.is_ident(i, "while") {
                match_while_len_loop(view, i)
            } else {
                None
            };

            if let Some(m) = matched
                && let Some(kind) = analyze_body(view, &m)
            {
                sink.report(view.span(i, m.header_end), kind);
            }
        }
        i += 1;
    }
}

/// Matches `for <idx> in 0..<bound> { ... }` (or `for <idx> in (0..<bound>) { ... }`)
/// where `<bound>` ends in `.len()`, `.len() - 1`, `.len().saturating_sub(1)`, or a `.min` of
/// `.len()` expressions.
fn match_for_len_loop<'u>(view: &View<'u>, for_at: usize) -> Option<LoopMatch<'u>> {
    // Skip `for<'a>`, `for const`, `for mut`, `for _`.
    let idx_name = view.ident(for_at + 1)?;
    if matches!(idx_name, "const" | "mut" | "_") {
        return None;
    }
    if !view.is_ident(for_at + 2, "in") {
        return None;
    }

    let body_open = find_loop_body_open(view, for_at + 3)?;
    let body_close = view.closing(body_open)?;
    if body_open <= for_at + 3 {
        return None;
    }

    // Peel a single outer `(...)` around `0..<bound>` if present.
    let mut range_start = for_at + 3;
    let mut range_end = body_open - 1;
    if view.punct(range_start, b'(') && view.closing(range_start) == Some(range_end) {
        range_start += 1;
        range_end = range_end.checked_sub(1)?;
    }

    if !is_zero_int(view, range_start) {
        return None;
    }
    let dot_at = range_start + 1;
    if !view.pair(dot_at, b'.', b'.')
        || view.punct(dot_at + 2, b'=')
        || view.punct(dot_at + 2, b'.')
    {
        return None;
    }

    let bound_start = dot_at + 2;
    if bound_start > range_end || !is_len_bound(view, bound_start, range_end) {
        return None;
    }

    Some(LoopMatch {
        idx_name,
        header_end: body_open - 1,
        body_open,
        body_close,
        is_while: false,
    })
}

/// Matches `while <idx> < <bound> { ... }` or `while <idx> < <bound1> && <idx> < <bound2> { ... }`.
fn match_while_len_loop<'u>(view: &View<'u>, while_at: usize) -> Option<LoopMatch<'u>> {
    let idx_name = view.ident(while_at + 1)?;
    if matches!(idx_name, "let" | "const" | "mut" | "_") {
        return None;
    }
    if !is_strict_lt(view, while_at + 2) {
        return None;
    }

    let body_open = find_loop_body_open(view, while_at + 3)?;
    let body_close = view.closing(body_open)?;
    if body_open <= while_at + 3 {
        return None;
    }

    let cond_end = body_open - 1;
    // Scan top-level logical operators (`&&` / `||`) in the `while` condition.
    let mut top_and: Option<usize> = None;
    let mut j = while_at + 3;
    let mut group = 0u32;
    // Bounded: advances `j` strictly forward up to `body_open`.
    while j < body_open {
        if view.punct(j, b'(') || view.punct(j, b'[') {
            group = group.saturating_add(1);
        } else if view.punct(j, b')') || view.punct(j, b']') {
            group = group.saturating_sub(1);
        } else if group == 0 {
            if view.pair(j, b'|', b'|') {
                return None;
            }
            if view.pair(j, b'&', b'&') {
                if top_and.is_some() {
                    return None;
                }
                top_and = Some(j);
                j += 2;
                continue;
            }
        }
        j += 1;
    }

    if let Some(amp) = top_and {
        // Only accept `while i < <a_expr>.len() && i < <b_expr>.len()`.
        if amp <= while_at + 3 || amp + 4 > cond_end {
            return None;
        }
        if !is_len_bound(view, while_at + 3, amp - 1) {
            return None;
        }
        if !view.is_ident(amp + 2, idx_name) || !is_strict_lt(view, amp + 3) {
            return None;
        }
        if !is_len_bound(view, amp + 4, cond_end) {
            return None;
        }
    } else if !is_len_bound(view, while_at + 3, cond_end) {
        return None;
    }

    Some(LoopMatch {
        idx_name,
        header_end: cond_end,
        body_open,
        body_close,
        is_while: true,
    })
}

/// Scans forward from `start` to the `{` opening the loop body, respecting nested `()` and `[]`.
fn find_loop_body_open(view: &View<'_>, start: usize) -> Option<usize> {
    let len = view.len();
    let mut j = start;
    let mut group = 0u32;
    // Bounded: advances `j` strictly forward up to `len`.
    while j < len {
        if view.punct(j, b'(') || view.punct(j, b'[') {
            group = group.saturating_add(1);
        } else if view.punct(j, b')') || view.punct(j, b']') {
            group = group.checked_sub(1)?;
        } else if group == 0 {
            if view.punct(j, b'{') {
                return Some(j);
            }
            if view.punct(j, b';') || view.punct(j, b'}') {
                return None;
            }
        }
        j += 1;
    }
    None
}

#[inline]
fn is_strict_lt(view: &View<'_>, i: usize) -> bool {
    view.punct(i, b'<')
        && !view.pair(i, b'<', b'=')
        && !view.pair(i, b'<', b'<')
        && !view.pair(i, b'<', b'-')
}

#[inline]
fn is_zero_int(view: &View<'_>, i: usize) -> bool {
    view.kind(i) == Some(K::Int) && matches!(view.str_at(i), "0" | "0usize" | "0_usize")
}

#[inline]
fn is_one_int(view: &View<'_>, i: usize) -> bool {
    view.kind(i) == Some(K::Int) && matches!(view.str_at(i), "1" | "1usize" | "1_usize")
}

/// True if tokens `start..=end` represent a `.len()` upper bound:
/// - `<expr>.len()`
/// - `<expr>.len() - 1`
/// - `<expr>.len().saturating_sub(1)`
/// - `<a_expr>.len().min(<b_expr>.len())`
/// - `[path::]min(<a_expr>.len(), <b_expr>.len())`
fn is_len_bound(view: &View<'_>, mut start: usize, mut end: usize) -> bool {
    // Peel outer matching parens, bounded by token span width.
    while start < end && view.punct(start, b'(') && view.closing(start) == Some(end) {
        start += 1;
        end -= 1;
    }
    if start > end {
        return false;
    }
    if ends_with_dot_len(view, start, end) {
        return true;
    }
    // `<expr>.len() - 1`
    if end >= start + 5
        && is_one_int(view, end)
        && view.punct(end - 1, b'-')
        && ends_with_dot_len(view, start, end - 2)
    {
        return true;
    }
    // `<expr>.len().saturating_sub(1)`
    if end >= start + 9
        && view.punct(end, b')')
        && is_one_int(view, end - 1)
        && view.punct(end - 2, b'(')
        && view.is_ident(end - 3, "saturating_sub")
        && is_method_at(view, end - 3)
        && ends_with_dot_len(view, start, end - 5)
    {
        return true;
    }
    // `<a_expr>.len().min(<b_expr>.len())`
    if view.punct(end, b')')
        && let Some(open) = view.opening(end)
        && open >= start + 5
        && view.is_ident(open - 1, "min")
        && is_method_at(view, open - 1)
        && ends_with_dot_len(view, start, open - 3)
        && open + 1 < end
        && ends_with_dot_len(view, open + 1, end - 1)
    {
        return true;
    }
    // `min(<a_expr>.len(), <b_expr>.len())` or `core::cmp::min(...)`
    if view.punct(end, b')')
        && let Some(open) = view.opening(end)
        && open > start
        && view.is_ident(open - 1, "min")
        && let Some(comma) = find_top_comma(view, open + 1, end)
        && comma > open + 1
        && comma + 1 < end
        && ends_with_dot_len(view, open + 1, comma - 1)
        && ends_with_dot_len(view, comma + 1, end - 1)
    {
        return true;
    }
    false
}

/// True if tokens `start..=end` end with `.len()` and contain no top-level `;` or `{` or `..`.
fn ends_with_dot_len(view: &View<'_>, start: usize, end: usize) -> bool {
    if end < start + 4 {
        return false;
    }
    if !view.punct(end, b')')
        || !view.punct(end - 1, b'(')
        || !view.is_ident(end - 2, "len")
        || !is_method_at(view, end - 2)
    {
        return false;
    }
    // Guard against range chaining or unrelated expressions inside the bound.
    let mut j = start;
    let mut group = 0u32;
    // Bounded: advances `j` up to `end - 3`.
    while j <= end - 3 {
        if view.punct(j, b'(') || view.punct(j, b'[') {
            group = group.saturating_add(1);
        } else if view.punct(j, b')') || view.punct(j, b']') {
            group = group.saturating_sub(1);
        } else if group == 0 && (view.pair(j, b'.', b'.') || view.punct(j, b';')) {
            return false;
        }
        j += 1;
    }
    true
}

fn find_top_comma(view: &View<'_>, start: usize, end: usize) -> Option<usize> {
    let mut j = start;
    let mut group = 0u32;
    // Bounded: advances `j` strictly forward up to `end`.
    while j < end {
        if view.punct(j, b'(') || view.punct(j, b'[') {
            group = group.saturating_add(1);
        } else if view.punct(j, b')') || view.punct(j, b']') {
            group = group.saturating_sub(1);
        } else if group == 0 && view.punct(j, b',') {
            return Some(j);
        }
        j += 1;
    }
    None
}

#[derive(Default)]
struct SliceSet<'u> {
    keys: [&'u str; MAX_TRACKED_SLICES],
    len: usize,
    overflowed: bool,
}

impl<'u> SliceSet<'u> {
    fn insert(&mut self, key: &'u str) -> Option<usize> {
        let mut idx = 0;
        // Bounded: at most `MAX_TRACKED_SLICES` slots.
        while idx < self.len {
            if self.keys[idx] == key {
                return Some(idx);
            }
            idx += 1;
        }
        if self.len < MAX_TRACKED_SLICES {
            let slot = self.len;
            self.keys[slot] = key;
            self.len += 1;
            Some(slot)
        } else {
            self.overflowed = true;
            None
        }
    }

    fn contains(&self, key: &str) -> bool {
        let mut idx = 0;
        // Bounded: at most `MAX_TRACKED_SLICES` slots.
        while idx < self.len {
            if self.keys[idx] == key {
                return true;
            }
            idx += 1;
        }
        false
    }
}

/// Inspects the loop body `{ body_open + 1 .. body_close }` and returns the finding kind to emit,
/// or `None` if the loop is non-monotonic, does not index any slice by `idx_name`, or uses a
/// complex/conflicting indexing pattern.
fn analyze_body(view: &View<'_>, m: &LoopMatch<'_>) -> Option<u8> {
    let mut indexed = SliceSet::default();
    let mut other_indexed = SliceSet::default();
    let mut structurally_mutated = SliceSet::default();
    let mut mutated_mask = 0u16;

    let mut has_neighbor_index = false;
    let mut has_complex_index = false;
    let mut idx_used_outside = false;
    let mut top_level_inc_by_one = 0u32;
    let mut other_mutations = 0u32;

    let mut depth = 0u32;
    let mut k = m.body_open + 1;
    // Bounded: each iteration advances `k` strictly forward up to `m.body_close`.
    while k < m.body_close {
        // Skip attributes `#[...]` / `#![...]`.
        if view.punct(k, b'#') {
            let open = if view.punct(k + 1, b'!') { k + 2 } else { k + 1 };
            if view.punct(open, b'[')
                && let Some(close) = view.closing(open)
            {
                k = close + 1;
                continue;
            }
        }

        // Skip nested item bodies (`fn name`, `impl`, `trait`, `mod`) for `whole == split`.
        if let Some(skip_to) = skip_nested_item(view, k, m.body_close) {
            k = skip_to;
            continue;
        }

        // Track brace depth inside the loop body.
        if view.punct(k, b'{') {
            depth = depth.saturating_add(1);
            k += 1;
            continue;
        }
        if view.punct(k, b'}') {
            depth = depth.saturating_sub(1);
            k += 1;
            continue;
        }

        // Track `&mut <idx>` / `&uniq <idx>` mutations.
        if view.punct(k, b'&')
            && matches!(view.ident(k + 1), Some("mut" | "uniq"))
            && view.is_ident(k + 2, m.idx_name)
        {
            other_mutations = other_mutations.saturating_add(1);
            k += 3;
            continue;
        }

        // Detect structural mutations like `xs.push(...)`, `xs.truncate(...)`.
        if is_method_at(view, k)
            && let Some(method) = view.ident(k)
            && STRUCTURAL_MUT_METHODS.contains(&method)
            && view.punct(k + 1, b'(')
            && k >= 2
            && let Some(recv) = receiver_key(view, k - 2, m.body_open + 1)
        {
            structurally_mutated.insert(recv);
        }

        // Detect indexing expressions `<recv>[...]`.
        if view.punct(k, b'[')
            && is_index_open(view, k, m.body_open + 1)
            && let Some(close) = view.closing(k)
            && close < m.body_close
        {
            let recv = receiver_key(view, k - 1, m.body_open + 1);
            let inner_start = k + 1;
            if is_direct_idx(view, inner_start, close, m.idx_name) {
                if let Some(recv_key) = recv
                    && let Some(slot) = indexed.insert(recv_key)
                    && is_assign_op(view, close + 1)
                {
                    mutated_mask |= 1u16 << slot;
                } else if recv.is_none() {
                    indexed.insert("<expr>");
                }
                // Consume `[i]` so `i` does not count as `idx_used_outside`.
                k = close + 1;
                continue;
            } else if is_neighbor_idx(view, inner_start, close, m.idx_name) {
                if let Some(recv_key) = recv {
                    indexed.insert(recv_key);
                } else {
                    indexed.insert("<expr>");
                }
                has_neighbor_index = true;
                k = close + 1;
                continue;
            } else if top_level_mentions_ident(view, inner_start, close, m.idx_name) {
                has_complex_index = true;
                k = close + 1;
                continue;
            } else {
                // Indexed by a non-`idx_name` expression (e.g. `a[j]` or `b[a[i]]`).
                if let Some(recv_key) = recv {
                    other_indexed.insert(recv_key);
                }
                // Do not jump past `close`: nested `a[i]` inside `b[a[i]]` should still be scanned!
                k += 1;
                continue;
            }
        }

        // Inspect occurrences of `<idx>` outside `[i]` / `[i +- 1]`.
        if view.is_ident(k, m.idx_name) && is_value_ident_use(view, k) {
            if let Some(next_k) = check_idx_mutation(view, k, depth, m.body_close) {
                match next_k {
                    IdxMut::TopIncByOne(after) => {
                        top_level_inc_by_one = top_level_inc_by_one.saturating_add(1);
                        k = after;
                        continue;
                    }
                    IdxMut::Other(after) => {
                        other_mutations = other_mutations.saturating_add(1);
                        k = after;
                        continue;
                    }
                }
            }
            idx_used_outside = true;
        }

        k += 1;
    }

    if m.is_while {
        if top_level_inc_by_one != 1 || other_mutations != 0 {
            return None;
        }
    } else if other_mutations != 0 {
        return None;
    }

    if indexed.len == 0 && !indexed.overflowed {
        return None;
    }
    if has_complex_index {
        return None;
    }

    // Skip if any indexed receiver is structurally mutated (`v.push(..)`, `v.truncate(..)`, ...)
    // or both written at `v[i]` and read/written at a different index `v[other]`.
    let mut s = 0;
    // Bounded: at most `MAX_TRACKED_SLICES` entries.
    while s < indexed.len {
        let key = indexed.keys[s];
        if structurally_mutated.contains(key) {
            return None;
        }
        if (mutated_mask & (1u16 << s)) != 0 && other_indexed.contains(key) {
            return None;
        }
        s += 1;
    }

    if has_neighbor_index {
        Some(INDEXED_WINDOW_LOOP)
    } else if indexed.len >= 2 || indexed.overflowed {
        Some(INDEXED_MULTI_SLICE_LOOP)
    } else if idx_used_outside {
        Some(INDEXED_SLICE_ENUMERATE)
    } else {
        Some(INDEXED_SLICE_LOOP)
    }
}

enum IdxMut {
    TopIncByOne(usize),
    Other(usize),
}

/// Checks if token `k` (`<idx>`) is the LHS of an assignment or compound assignment.
fn check_idx_mutation(view: &View<'_>, k: usize, depth: u32, limit: usize) -> Option<IdxMut> {
    if k + 1 >= limit {
        return None;
    }
    // `i += <rhs>`
    if view.pair(k + 1, b'+', b'=') {
        if depth == 0
            && is_one_int(view, k + 3)
            && (k + 4 >= limit || matches!(view.kind(k + 4), Some(K::P(b';' | b'}'))))
        {
            return Some(IdxMut::TopIncByOne(k + 4));
        }
        return Some(IdxMut::Other(k + 3));
    }
    // `i -=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`
    if view.pair(k + 1, b'-', b'=')
        || view.pair(k + 1, b'*', b'=')
        || view.pair(k + 1, b'/', b'=')
        || view.pair(k + 1, b'%', b'=')
        || view.pair(k + 1, b'&', b'=')
        || view.pair(k + 1, b'|', b'=')
        || view.pair(k + 1, b'^', b'=')
    {
        return Some(IdxMut::Other(k + 3));
    }
    // `i <<=`, `i >>=`
    if (view.pair(k + 1, b'<', b'<') || view.pair(k + 1, b'>', b'>'))
        && view.punct(k + 3, b'=')
        && view.touching(k + 2)
    {
        return Some(IdxMut::Other(k + 4));
    }
    // Plain `i = ...` (not `==`, not `=>`, not preceded by `=`, `!`, `<`, `>`).
    if view.punct(k + 1, b'=') && !view.pair(k + 1, b'=', b'=') && !view.pair(k + 1, b'=', b'>') {
        return Some(IdxMut::Other(k + 2));
    }
    None
}

/// True when token `at` starts an assignment or compound assignment (`=`, `+=`, `-=`, ...).
fn is_assign_op(view: &View<'_>, at: usize) -> bool {
    if view.punct(at, b'=') && !view.pair(at, b'=', b'=') && !view.pair(at, b'=', b'>') {
        return true;
    }
    view.pair(at, b'+', b'=')
        || view.pair(at, b'-', b'=')
        || view.pair(at, b'*', b'=')
        || view.pair(at, b'/', b'=')
        || view.pair(at, b'%', b'=')
        || view.pair(at, b'&', b'=')
        || view.pair(at, b'|', b'=')
        || view.pair(at, b'^', b'=')
        || ((view.pair(at, b'<', b'<') || view.pair(at, b'>', b'>'))
            && view.punct(at + 2, b'=')
            && view.touching(at + 1))
}

/// True when `k` is a real variable use (not `.field`, `::ident`, or struct field `ident:`).
fn is_value_ident_use(view: &View<'_>, k: usize) -> bool {
    if is_method_at(view, k) {
        return false;
    }
    if k >= 2 && view.colons(k - 2) {
        return false;
    }
    if view.punct(k + 1, b':') && !view.colons(k + 1) {
        return false;
    }
    true
}

/// True when `[` at `k` is an indexing bracket `<expr>[...]` (not an array literal, slice type,
/// attribute, or macro invocation).
fn is_index_open(view: &View<'_>, k: usize, floor: usize) -> bool {
    if k <= floor {
        return false;
    }
    let prev = k - 1;
    if let Some(word) = view.ident(prev) {
        return !NON_RECEIVER_KEYWORDS.contains(&word);
    }
    matches!(view.kind(prev), Some(K::P(b')' | b']')))
}

/// Extracts the receiver expression slice text ending at `end` (e.g. `xs`, `self.buf`, `a.b.c`).
fn receiver_key<'u>(view: &View<'u>, end: usize, floor: usize) -> Option<&'u str> {
    let mut cur = end;
    if view.ident(cur).is_none() {
        return None;
    }
    // Walk backward across `.ident` field projections (`self.buf.bytes`).
    // Bounded: decreases `cur` by 2 each step until `floor`.
    while cur >= floor + 2 && is_method_at(view, cur) && view.ident(cur - 2).is_some() {
        cur -= 2;
    }
    let start_byte = view.tok(cur)?.start as usize;
    let end_byte = view.tok(end)?.end as usize;
    Some(&view.text[start_byte..end_byte])
}

#[inline]
fn is_direct_idx(view: &View<'_>, start: usize, close: usize, idx_name: &str) -> bool {
    close == start + 1 && view.is_ident(start, idx_name)
}

#[inline]
fn is_neighbor_idx(view: &View<'_>, start: usize, close: usize, idx_name: &str) -> bool {
    if close != start + 3 {
        return false;
    }
    let plus_one =
        view.is_ident(start, idx_name) && view.punct(start + 1, b'+') && is_one_int(view, start + 2);
    let one_plus =
        is_one_int(view, start) && view.punct(start + 1, b'+') && view.is_ident(start + 2, idx_name);
    let minus_one =
        view.is_ident(start, idx_name) && view.punct(start + 1, b'-') && is_one_int(view, start + 2);
    plus_one || one_plus || minus_one
}

/// True if `idx_name` appears inside `[start..close]` outside nested `[...]` brackets
/// (so `buf[i * 2]`, `buf[i + k]`, `buf[i..]` return `true`, while `b[a[i]]` returns `false`
/// for the outer bracket so `a[i]` can still be inspected).
fn top_level_mentions_ident(view: &View<'_>, start: usize, close: usize, idx_name: &str) -> bool {
    let mut j = start;
    // Bounded: advances `j` strictly forward up to `close`.
    while j < close {
        if view.punct(j, b'[')
            && let Some(inner_close) = view.closing(j)
            && inner_close < close
        {
            j = inner_close + 1;
            continue;
        }
        if view.is_ident(j, idx_name) && is_value_ident_use(view, j) {
            return true;
        }
        j += 1;
    }
    false
}

/// If token `k` begins a nested item (`fn name`, `impl`, `trait`, `mod`), returns the token index
/// right after its `{ ... }` body (or `;`).
fn skip_nested_item(view: &View<'_>, k: usize, limit: usize) -> Option<usize> {
    let is_item = match view.ident(k) {
        Some("fn") => view.ident(k + 1).is_some(),
        Some("impl" | "trait" | "mod") => true,
        _ => false,
    };
    if !is_item {
        return None;
    }
    let mut j = k + 1;
    let mut group = 0u32;
    // Bounded: advances `j` strictly forward up to `limit`.
    while j < limit {
        if view.punct(j, b'(') || view.punct(j, b'[') {
            group = group.saturating_add(1);
        } else if view.punct(j, b')') || view.punct(j, b']') {
            group = group.saturating_sub(1);
        } else if group == 0 {
            if view.punct(j, b'{') {
                return Some(view.closing(j).map_or(limit, |c| (c + 1).min(limit)));
            }
            if view.punct(j, b';') {
                return Some(j + 1);
            }
        }
        j += 1;
    }
    Some(limit)
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{
        Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint,
        show_message,
    };

    const R: Rule = Rule::IndexedSliceLoop;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "indexed-slice-loop");
        assert!(Rule::from_name("indexed-slice-loop") == Some(R));
        assert!(R.lint() == Some("indexed_slice_loop"));
        assert!(Rule::from_lint("indexed_slice_loop") == Some(R));
        assert!(Template::IndexedSliceLoop.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::indexed_slice_loop)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_single_slice_for_and_while_loops() {
        assert!(
            found(
                R,
                "fn sum(xs: &[u32]) -> u32 { let mut s = 0; for i in 0..xs.len() { s += xs[i]; } s }",
                FILE
            ) == [("indexed-slice-loop", "for i in 0..xs.len()")]
        );
        assert!(
            found(
                R,
                "fn sum(xs: &[u32]) -> u32 { let mut s = 0; let mut i = 0; while i < xs.len() { s += xs[i]; i += 1; } s }",
                FILE
            ) == [("indexed-slice-loop", "while i < xs.len()")]
        );
        // Field projection receiver (`self.buf.len()`).
        assert!(
            found(
                R,
                "impl Foo { fn f(&self) -> u32 { let mut s = 0; for i in 0..self.buf.len() { s += self.buf[i]; } s } }",
                FILE
            ) == [("indexed-slice-loop", "for i in 0..self.buf.len()")]
        );
        // Index also used as a value -> suggests `.iter().enumerate()`.
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { for i in 0..xs.len() { record(i, xs[i]); } }",
                FILE
            ) == [("indexed-slice-enumerate", "for i in 0..xs.len()")]
        );
    }

    #[test]
    fn flags_multi_slice_lockstep_and_neighbor_windows_with_actionable_messages() {
        let multi_src = "fn eq_ci(a: &[u8], b: &[u8]) -> bool { let mut i = 0; while i < a.len() { if a[i].to_ascii_lowercase() != b[i].to_ascii_lowercase() { return false; } i += 1; } true }";
        assert!(found(R, multi_src, FILE) == [("indexed-multi-slice-loop", "while i < a.len()")]);

        let multi_for = "fn dot(a: &[f32], b: &[f32]) -> f32 { let mut acc = 0.0; for i in 0..a.len().min(b.len()) { acc += a[i] * b[i]; } acc }";
        assert!(
            found(R, multi_for, FILE)
                == [("indexed-multi-slice-loop", "for i in 0..a.len().min(b.len())")]
        );

        let multi_while_both = "fn add(a: &mut [u32], b: &[u32]) { let mut i = 0; while i < a.len() && i < b.len() { a[i] += b[i]; i += 1; } }";
        assert!(
            found(R, multi_while_both, FILE)
                == [("indexed-multi-slice-loop", "while i < a.len() && i < b.len()")]
        );

        let win_src = "fn is_sorted(xs: &[u32]) -> bool { for i in 0..xs.len().saturating_sub(1) { if xs[i] > xs[i + 1] { return false; } } true }";
        assert!(
            found(R, win_src, FILE)
                == [("indexed-window-loop", "for i in 0..xs.len().saturating_sub(1)")]
        );

        let win_minus = "fn deltas(xs: &[i32]) -> i32 { let mut d = 0; for i in 0..xs.len() - 1 { d += xs[i + 1] - xs[i]; } d }";
        assert!(found(R, win_minus, FILE) == [("indexed-window-loop", "for i in 0..xs.len() - 1")]);

        // Verify diagnostic messages name the exact replacements.
        let alloc = blaze_own::testing::heap().alloc();
        let only = RuleSet::only(&[R]);
        for (src, needles) in [
            (
                "fn f(xs: &[u32]) { for i in 0..xs.len() { use_u32(xs[i]); } }",
                [".iter()", "zip_exact()", "windows()", "eq_ignore_ascii_case()"].as_slice(),
            ),
            (
                "fn f(xs: &[u32]) { for i in 0..xs.len() { record(i, xs[i]); } }",
                [".iter().enumerate()", "bounds checks"].as_slice(),
            ),
            (
                multi_src,
                ["bstd::iter::zip_exact()", "no silent truncation", "eq_ignore_ascii_case()"]
                    .as_slice(),
            ),
            (win_src, [".windows(2)", "bounds checks"].as_slice()),
        ] {
            let mut out = Findings::new_in(alloc);
            assert!(
                lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok()
            );
            assert_eq!(out.list.len(), 1, "expected 1 finding for {src}");
            let mut msg = OwnString::new_in(alloc);
            show_message(&only, src, &out, &out.list[0], &mut msg);
            for needle in needles {
                assert!(msg.as_str().contains(needle), "expected {needle:?} in: {}", msg.as_str());
            }
        }
    }

    #[test]
    fn zero_false_positives_on_idiomatic_and_non_monotonic_controls() {
        none(
            R,
            &[
                // Idiomatic `zip_exact` / `.iter()` / `.windows()` / `eq_ignore_ascii_case`: zero warnings.
                "fn eq_ci(a: &[u8], b: &[u8]) -> bool { a.eq_ignore_ascii_case(b) }",
                "fn dot(a: &[u32], b: &[u32]) -> u32 { let mut s = 0; for (&x, &y) in bstd::iter::zip_exact(a, b) { s += x * y; } s }",
                "fn sum(xs: &[u32]) -> u32 { let mut s = 0; for &x in xs.iter() { s += x; } s }",
                "fn pairs(xs: &[u32]) -> bool { xs.windows(2).all(|w| w[0] <= w[1]) }",
                // `i` used as a numeric value without indexing any slice: zero warnings.
                "fn count(xs: &[u32]) -> usize { let mut s = 0; for i in 0..xs.len() { s += i; } s }",
                "fn push_indices(xs: &[u32], out: &mut Vec<usize>) { let mut i = 0; while i < xs.len() { out.push(i); i += 1; } }",
                // Non-monotonic `while` loops (parsers/lexers/decoders): zero warnings.
                "fn lex(b: &[u8]) { let mut i = 0; while i < b.len() { if b[i] == b'\\\\' { i += 2; continue; } i += 1; } }",
                "fn skip_spaces(b: &[u8]) -> usize { let mut i = 0; while i < b.len() && b[i] == b' ' { i += 1; } i }",
                "fn step_var(b: &[u8], step: usize) { let mut i = 0; while i < b.len() { use_u8(b[i]); i += step; } }",
                "fn reassign(b: &[u8]) { let mut i = 0; while i < b.len() { i = next_tok(b, i); } }",
                "fn mut_borrow(b: &[u8]) { let mut i = 0; while i < b.len() { consume(b[i], &mut i); } }",
                // Complex stride/offset/slicing indexing: zero warnings.
                "fn strided(b: &[u8]) { for i in 0..b.len() { use_u8(b[i * 2]); } }",
                "fn suffix_scan(s: &[u8], p: &[u8]) -> bool { for i in 0..s.len() { if s[i..].starts_with(p) { return true; } } false }",
                "fn offset_read(b: &[u8], off: usize) { for i in 0..b.len() { use_u8(b[i + off]); } }",
                // Structural mutation on the indexed Vec or conflicting `a[i] = a[j]` write: zero warnings.
                "fn grow(v: &mut Vec<u32>) { for i in 0..v.len() { let x = v[i]; v.push(x); } }",
                "fn remap(a: &mut [usize], p: &[usize]) { for i in 0..a.len() { a[i] = a[p[i]]; } }",
                // Non-loop `for` constructs (`impl Trait for Type`, `for<'a>`, `for const`).
                "impl Foo for Bar { fn f(xs: &[u32]) { let _ = xs[0]; } }",
                "fn f<F: for<'a> Fn(&'a [u8])>(xs: &[u8]) { let _ = xs[0]; }",
                // Scoped allows (`#[allow]`, `#[expect]`, `#![allow]`).
                "#[allow(blaze::indexed_slice_loop)]\nfn f(xs: &[u32]) { for i in 0..xs.len() { use_u32(xs[i]); } }",
                "fn f(xs: &[u32]) { #[allow(blaze::indexed_slice_loop)] for i in 0..xs.len() { use_u32(xs[i]); } }",
                "fn f(xs: &[u32]) { #[expect(blaze::indexed_slice_loop, reason = \"random access\")] for i in 0..xs.len() { use_u32(xs[i]); } }",
                "#![allow(blaze::indexed_slice_loop)]\nfn f(xs: &[u32]) { for i in 0..xs.len() { use_u32(xs[i]); } }",
                "fn f(xs: &[u32]) { #![allow(blaze::indexed_slice_loop)] for i in 0..xs.len() { use_u32(xs[i]); } }",
                // Test code is exempt.
                "#[test]\nfn t() { let xs = [1, 2, 3]; for i in 0..xs.len() { assert_eq!(xs[i], i + 1); } }",
                "#[cfg(test)]\nmod tests { fn h(xs: &[u32]) { for i in 0..xs.len() { let _ = xs[i]; } } }",
            ],
        );

        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { for i in 0..xs.len() { let _ = xs[i]; } }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
