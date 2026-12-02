//! Complexity guardrail lint [`Rule::LinearInLoop`] (`blaze::linear_in_loop`): detects known
//! `O(N)` collection operations called inside a `for`, `while`, or `loop` body, preventing
//! accidental `O(N²)` blowups.
//!
//! Flagged high-confidence patterns inside loops:
//! - `O(N)` shifts: `.insert_shift(..)`, `.remove_shift(..)`, `.insert_slice_shift(..)`,
//!   `.try_insert_slice_shift(..)`, `.insert(0, ..)` (excluding known `Map`/`Set` receivers),
//!   and `.remove(0)` (literal integer `0`, excluding `&0` map removals and known `Map`/`Set`
//!   receivers).
//! - `O(N)` linear scans: `.iter().{any,find,position,rposition}(..)`,
//!   `.iter().rev().{find,position,any}(..)`, `.iter_mut()` equivalents, `.scan_for(..)`, and
//!   `.contains(..)` when the receiver is provably a local `Vec`/`AVec`/`FixedVec`/`VecDeque` or
//!   unsized slice (`&[T]`) — never flagging `.contains(..)` on `HashSet`/`BTreeSet`/`Map`/
//!   unknown receivers or inline array literals `[a, b].iter().any(..)`.
//!
//! Respects `#[allow(blaze::linear_in_loop)]`, `#[expect(blaze::linear_in_loop)]`, and inner
//! `#![allow(blaze::linear_in_loop)]` / `#![expect(blaze::linear_in_loop)]` attributes.

use crate::engine::{Cand, K, Pass, Plan, Tok};
use crate::{Rule, Span, Template};

/// Maximum tracked `{` brace nesting depth without heap allocation.
const MAX_BLOCK_DEPTH: usize = 128;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameKind {
    /// Any non-loop, non-item block (`if`, `match`, closure block, plain block).
    Normal,
    /// A `for`, `while`, or `loop` body `{ .. }`.
    LoopBody,
    /// A nested item body (`fn`, `impl`, `trait`, `mod`) that resets `loop_depth` so
    /// whole-file linting matches item-by-item linting with holes.
    ItemBoundary { saved_loops: u32, saved_fn_start: usize },
}

#[derive(Clone, Copy)]
struct BlockFrame {
    kind: FrameKind,
    allow_inside: bool,
}

impl BlockFrame {
    const EMPTY: BlockFrame = BlockFrame { kind: FrameKind::Normal, allow_inside: false };
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LocalKind {
    LinearSeq,
    MapOrSet,
    Other,
}

#[inline]
fn text_slice(text: &str, span: Span) -> &str {
    let start = usize::try_from(span.start).unwrap_or(usize::MAX);
    let end = usize::try_from(span.end).unwrap_or(usize::MAX);
    text.get(start..end).unwrap_or("")
}

#[inline]
fn tok_str<'u>(text: &'u str, tok: Tok) -> &'u str {
    text_slice(text, Span::new(tok.start, tok.end))
}

#[inline]
fn is_ident(text: &str, tok: Tok, want: &str) -> bool {
    tok.k == K::Ident && tok_str(text, tok) == want
}

#[inline]
fn is_punct(tok: Tok, ch: u8) -> bool {
    tok.k == K::P(ch)
}

#[inline]
fn is_double_colon(toks: &[Tok], at: usize) -> bool {
    match (toks.get(at), toks.get(at + 1)) {
        (Some(a), Some(b)) => is_punct(*a, b':') && is_punct(*b, b':') && a.end == b.start,
        _ => false,
    }
}

/// True when `toks[i]` immediately follows a single `.` (not `..`).
#[inline]
fn is_method_at(toks: &[Tok], i: usize) -> bool {
    match i.checked_sub(1).and_then(|p| toks.get(p)) {
        Some(dot) if is_punct(*dot, b'.') => {
            !i.checked_sub(2).and_then(|p| toks.get(p)).is_some_and(|t| is_punct(*t, b'.') && t.end == dot.start)
        }
        _ => false,
    }
}

/// Finds the matching closer for `toks[open]` (`(`, `[`, or `{`).
fn matching_close(toks: &[Tok], open: usize, open_ch: u8, close_ch: u8) -> Option<usize> {
    let mut depth = 0u32;
    let mut i = open;
    // Bounded: advances by 1 each iteration up to `toks.len()`.
    while let Some(t) = toks.get(i) {
        if is_punct(*t, open_ch) {
            depth = depth.saturating_add(1);
        } else if is_punct(*t, close_ch) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// Finds the matching opener backwards from `toks[close]` (`]`).
fn matching_open_back(toks: &[Tok], close: usize, open_ch: u8, close_ch: u8) -> Option<usize> {
    let mut depth = 0u32;
    let mut i = close;
    // Bounded: `i` strictly decreases on each step down to 0.
    loop {
        let tok = *toks.get(i)?;
        if is_punct(tok, close_ch) {
            depth = depth.saturating_add(1);
        } else if is_punct(tok, open_ch) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(i);
            }
        }
        if i == 0 {
            return None;
        }
        i -= 1;
    }
}

/// True when an integer literal token denotes `0` (e.g. `0`, `0usize`, `0_usize`, `0_u32`).
fn is_zero_int_lit(s: &str) -> bool {
    let digits = s
        .strip_suffix("usize")
        .or_else(|| s.strip_suffix("u64"))
        .or_else(|| s.strip_suffix("u32"))
        .or_else(|| s.strip_suffix("u16"))
        .or_else(|| s.strip_suffix("u8"))
        .unwrap_or(s);
    let mut saw_digit = false;
    for b in digits.bytes() {
        if b == b'_' {
            continue;
        }
        if b != b'0' {
            return false;
        }
        saw_digit = true;
    }
    saw_digit
}

/// True when `toks[i]` (where `toks[i - 1]` is `.`) is invoked on an inline array literal
/// `[a, b, c].iter()...`, which has compile-time constant length `O(1)`.
fn receiver_is_array_literal(text: &str, toks: &[Tok], dot_idx: usize) -> bool {
    let Some(close_bracket) = dot_idx.checked_sub(1) else { return false };
    if !toks.get(close_bracket).is_some_and(|t| is_punct(*t, b']')) {
        return false;
    }
    let Some(open_bracket) = matching_open_back(toks, close_bracket, b'[', b']') else {
        return false;
    };
    let Some(prev_idx) = open_bracket.checked_sub(1) else {
        return true;
    };
    let Some(&prev) = toks.get(prev_idx) else {
        return true;
    };
    match prev.k {
        // After a closing delimiter, literal, or non-keyword identifier, `[..]` is indexing.
        K::Raw | K::Int | K::Float | K::Lit | K::P(b')' | b']' | b'}') => false,
        K::Ident => matches!(
            tok_str(text, prev),
            "return" | "break" | "in" | "if" | "else" | "while" | "match" | "let" | "mut" | "ref" | "uniq" | "const" | "static"
        ),
        _ => true,
    }
}

/// True when a bare identifier name strongly suggests a `Map`/`Set` rather than a `Vec`/`Slice`.
fn is_map_or_set_name(name: &str) -> bool {
    matches!(name, "map" | "maps" | "set" | "sets" | "memo" | "cache" | "table" | "seen" | "visited")
        || name.ends_with("_map")
        || name.ends_with("_set")
        || name.ends_with("_memo")
        || name.ends_with("_cache")
        || name.ends_with("_table")
}

fn is_linear_seq_type_name(name: &str) -> bool {
    matches!(name, "Vec" | "AVec" | "StdVec" | "FixedVec" | "VecDeque" | "ADeque")
}

fn is_map_or_set_type_name(name: &str) -> bool {
    matches!(
        name,
        "HashMap"
            | "BTreeMap"
            | "IndexMap"
            | "ByHash"
            | "SharedMap"
            | "FxHashMap"
            | "AHashMap"
            | "DashMap"
            | "SlotMap"
            | "Slab"
            | "HashSet"
            | "BTreeSet"
            | "IndexSet"
            | "ByHashSet"
            | "FxHashSet"
            | "AHashSet"
            | "BitSet"
    )
}

/// Classifies a type syntax starting at `at` (after `:` in a `let` or parameter).
fn classify_type_at(text: &str, toks: &[Tok], mut at: usize) -> LocalKind {
    // Strip leading `&`, optional lifetime, and `mut`/`uniq`.
    // Bounded: advances `at` monotonically up to `toks.len()`.
    while let Some(&t) = toks.get(at) {
        if is_punct(t, b'&') || t.k == K::Life {
            at += 1;
        } else if t.k == K::Ident && matches!(tok_str(text, t), "mut" | "uniq") {
            at += 1;
        } else {
            break;
        }
    }
    let Some(&first) = toks.get(at) else { return LocalKind::Other };
    // Unsized slice `[T]` (no top-level `;` inside `[..]` — fixed arrays `[T; N]` are O(1) constant size).
    if is_punct(first, b'[') {
        if let Some(close) = matching_close(toks, at, b'[', b']') {
            let mut k = at + 1;
            let mut depth = 0u32;
            // Bounded: walks tokens inside `[..]`.
            while k < close {
                if let Some(&tk) = toks.get(k) {
                    if is_punct(tk, b'(') || is_punct(tk, b'[') || is_punct(tk, b'{') {
                        depth = depth.saturating_add(1);
                    } else if is_punct(tk, b')') || is_punct(tk, b']') || is_punct(tk, b'}') {
                        depth = depth.saturating_sub(1);
                    } else if depth == 0 && is_punct(tk, b';') {
                        return LocalKind::Other;
                    }
                }
                k += 1;
            }
            return LocalKind::LinearSeq;
        }
        return LocalKind::Other;
    }
    // Path ending in a known collection type name (e.g. `blaze_own::Vec<..>`, `AVec<'_, T>`, `HashSet<..>`).
    if is_double_colon(toks, at) {
        at += 2;
    }
    let mut last_seg: Option<&str> = None;
    // Bounded: advances `at` strictly on each path segment.
    while let Some(&t) = toks.get(at) {
        if t.k != K::Ident {
            break;
        }
        last_seg = Some(tok_str(text, t));
        at += 1;
        if is_double_colon(toks, at) {
            at += 2;
        } else {
            break;
        }
    }
    match last_seg {
        Some(seg) if is_linear_seq_type_name(seg) => LocalKind::LinearSeq,
        Some(seg) if is_map_or_set_type_name(seg) => LocalKind::MapOrSet,
        _ => LocalKind::Other,
    }
}

/// Classifies an initializer expression starting at `at` (after `=` in `let x = ...`).
fn classify_init_at(text: &str, toks: &[Tok], mut at: usize) -> LocalKind {
    if is_double_colon(toks, at) {
        at += 2;
    }
    let Some(&first) = toks.get(at) else { return LocalKind::Other };
    if first.k == K::Ident
        && matches!(tok_str(text, first), "vec" | "vec_in")
        && toks.get(at + 1).is_some_and(|t| is_punct(*t, b'!'))
    {
        return LocalKind::LinearSeq;
    }
    let mut type_seg: Option<&str> = None;
    // Bounded: advances `at` strictly on each path segment before `::method(` / `::<`.
    while let Some(&t) = toks.get(at) {
        if t.k != K::Ident {
            break;
        }
        let s = tok_str(text, t);
        if is_linear_seq_type_name(s) || is_map_or_set_type_name(s) {
            type_seg = Some(s);
        }
        at += 1;
        if is_double_colon(toks, at) {
            if let Some(&next) = toks.get(at + 2) {
                if next.k == K::Ident && tok_str(text, next).bytes().next().is_some_and(|b| b.is_ascii_lowercase()) {
                    // `Type::new_in(...)` / `Type::with_capacity(...)`
                    if is_linear_seq_type_name(s) || is_map_or_set_type_name(s) {
                        type_seg = Some(s);
                    }
                    break;
                }
                if is_punct(next, b'<') {
                    // `Type::<T>::new_in(...)`
                    break;
                }
            }
            at += 2;
        } else {
            return LocalKind::Other;
        }
    }
    match type_seg {
        Some(seg) if is_linear_seq_type_name(seg) => LocalKind::LinearSeq,
        Some(seg) if is_map_or_set_type_name(seg) => LocalKind::MapOrSet,
        _ => LocalKind::Other,
    }
}

/// Classifies local variable `name` by scanning its bindings in `from..to` (the enclosing `fn`).
/// Returns `Some(kind)` only when at least one binding declares `kind` and no binding disagrees.
fn classify_local(text: &str, toks: &[Tok], name: &str, from: usize, to: usize) -> Option<LocalKind> {
    let mut agreed: Option<LocalKind> = None;
    let mut k = from;
    // Bounded: advances `k` by 1 each iteration up to `to`.
    while k < to {
        let Some(&tok) = toks.get(k) else { break };
        if is_ident(text, tok, name) {
            let prev = k.checked_sub(1).and_then(|p| toks.get(p)).copied();
            let prev2 = k.checked_sub(2).and_then(|p| toks.get(p)).copied();
            let next = toks.get(k + 1).copied();
            let typed = next.is_some_and(|c| is_punct(c, b':')) && !is_double_colon(toks, k + 1);
            let after_let = prev.is_some_and(|p| is_ident(text, p, "let"))
                || (prev.is_some_and(|p| is_ident(text, p, "mut")) && prev2.is_some_and(|p| is_ident(text, p, "let")));
            let param_open = |t: Option<Tok>| t.is_some_and(|p| is_punct(p, b'(') || is_punct(p, b','));
            let param = typed && (param_open(prev) || (prev.is_some_and(|p| is_ident(text, p, "mut")) && param_open(prev2)));
            let closure = prev.is_some_and(|p| is_punct(p, b'|')) || next.is_some_and(|c| is_punct(c, b'|'));
            let bound = prev.is_some_and(|p| is_ident(text, p, "for"))
                || next.is_some_and(|c| is_punct(c, b'@'))
                || (prev.is_some_and(|p| is_punct(p, b'('))
                    && next.is_some_and(|c| is_punct(c, b')'))
                    && prev2.is_some_and(|p| p.k == K::Ident && tok_str(text, p).bytes().next().is_some_and(|b| b.is_ascii_uppercase())));

            let says = if after_let {
                if typed {
                    Some(classify_type_at(text, toks, k + 2))
                } else if next.is_some_and(|c| is_punct(c, b'=')) {
                    Some(classify_init_at(text, toks, k + 2))
                } else {
                    Some(LocalKind::Other)
                }
            } else if param {
                Some(classify_type_at(text, toks, k + 2))
            } else if closure || bound {
                Some(LocalKind::Other)
            } else {
                None
            };

            if let Some(kind) = says {
                if kind == LocalKind::Other {
                    return None;
                }
                if agreed.is_some_and(|a| a != kind) {
                    return None;
                }
                agreed = Some(kind);
            }
        }
        k += 1;
    }
    agreed
}

/// Checks if an attribute token slice `toks[open_bracket + 1 .. close_bracket]` contains
/// `allow(..)` or `expect(..)` naming `blaze::linear_in_loop` (or `linear_in_loop` /
/// `blaze::general`).
fn attr_allows_linear_in_loop(text: &str, toks: &[Tok], open_bracket: usize, close_bracket: usize) -> bool {
    let mut k = open_bracket + 1;
    // Bounded: advances `k` up to `close_bracket`.
    while k < close_bracket {
        let Some(&t) = toks.get(k) else { break };
        if t.k == K::Ident
            && matches!(tok_str(text, t), "allow" | "expect")
            && toks.get(k + 1).is_some_and(|n| is_punct(*n, b'('))
        {
            if let Some(end_paren) = matching_close(toks, k + 1, b'(', b')') {
                let limit = end_paren.min(close_bracket);
                let mut j = k + 2;
                // Bounded: walks tokens inside `allow(..)` / `expect(..)`.
                while j < limit {
                    if let Some(&tj) = toks.get(j) {
                        if is_ident(text, tj, "linear_in_loop") {
                            let preceded_by_colons = j >= 2 && is_double_colon(toks, j - 2);
                            if !preceded_by_colons
                                || (j >= 3 && toks.get(j - 3).is_some_and(|b| is_ident(text, *b, "blaze")))
                            {
                                return true;
                            }
                        } else if is_ident(text, tj, "general")
                            && j >= 3
                            && is_double_colon(toks, j - 2)
                            && toks.get(j - 3).is_some_and(|b| is_ident(text, *b, "blaze"))
                        {
                            return true;
                        }
                    }
                    j += 1;
                }
                k = end_paren + 1;
                continue;
            }
        }
        k += 1;
    }
    false
}

/// Computes the inclusive last token index covered by an outer attribute ending at `close_bracket`.
fn annotated_end(text: &str, toks: &[Tok], mut at: usize) -> usize {
    let len = toks.len();
    // 1. Skip chained outer attributes `#[...]`.
    // Bounded: advances `at` past each attribute.
    while at < len && toks.get(at).is_some_and(|t| is_punct(*t, b'#')) {
        if toks.get(at + 1).is_some_and(|t| is_punct(*t, b'[')) {
            if let Some(close) = matching_close(toks, at + 1, b'[', b']') {
                at = close + 1;
                continue;
            }
        }
        break;
    }
    // 2. Skip visibility, qualifiers, and loop labels (`'lbl:`).
    // Bounded: advances `at` monotonically.
    while let Some(&t) = toks.get(at) {
        if t.k == K::Ident {
            match tok_str(text, t) {
                "pub" => {
                    at += 1;
                    if toks.get(at).is_some_and(|n| is_punct(*n, b'(')) {
                        if let Some(c) = matching_close(toks, at, b'(', b')') {
                            at = c + 1;
                        }
                    }
                    continue;
                }
                "default" | "const" | "async" | "unsafe" => {
                    at += 1;
                    continue;
                }
                "extern" => {
                    at += 1;
                    if toks.get(at).is_some_and(|n| n.k == K::Lit) {
                        at += 1;
                    }
                    continue;
                }
                _ => break,
            }
        } else if t.k == K::Life
            && toks.get(at + 1).is_some_and(|n| is_punct(*n, b':'))
            && !is_double_colon(toks, at + 1)
        {
            at += 2;
            continue;
        }
        break;
    }

    let Some(&lead) = toks.get(at) else { return at };
    if is_punct(lead, b'{') {
        return matching_close(toks, at, b'{', b'}').unwrap_or(len.saturating_sub(1));
    }

    let is_block_item = lead.k == K::Ident
        && matches!(tok_str(text, lead), "fn" | "impl" | "trait" | "mod" | "for" | "while" | "loop" | "match" | "if");
    let is_if = is_ident(text, lead, "if");

    if is_block_item {
        let mut p = at + 1;
        let mut group = 0u32;
        // Bounded: advances `p` up to `len`.
        while let Some(&t) = toks.get(p) {
            if is_punct(t, b'(') || is_punct(t, b'[') {
                group = group.saturating_add(1);
            } else if is_punct(t, b')') || is_punct(t, b']') {
                group = group.saturating_sub(1);
            } else if group == 0 && is_punct(t, b';') {
                return p;
            } else if group == 0 && is_punct(t, b'{') {
                let mut end = matching_close(toks, p, b'{', b'}').unwrap_or(len.saturating_sub(1));
                if is_if {
                    // Follow chained `else { .. }` / `else if .. { .. }`.
                    // Bounded: advances `end` strictly forward each turn.
                    while toks.get(end + 1).is_some_and(|n| is_ident(text, *n, "else")) {
                        let mut q = end + 2;
                        let mut g = 0u32;
                        let mut next_end = None;
                        while let Some(&tq) = toks.get(q) {
                            if is_punct(tq, b'(') || is_punct(tq, b'[') {
                                g = g.saturating_add(1);
                            } else if is_punct(tq, b')') || is_punct(tq, b']') {
                                g = g.saturating_sub(1);
                            } else if g == 0 && is_punct(tq, b'{') {
                                next_end = Some(matching_close(toks, q, b'{', b'}').unwrap_or(len.saturating_sub(1)));
                                break;
                            }
                            q += 1;
                        }
                        match next_end {
                            Some(e) if e > end => end = e,
                            _ => break,
                        }
                    }
                }
                return end;
            }
            p += 1;
        }
        return len.saturating_sub(1);
    }

    // Statement or expression: scan to `;`, `,`, or unmatched closing delimiter at depth 0.
    let mut p = at;
    let mut depth = 0u32;
    // Bounded: advances `p` up to `len`.
    while let Some(&t) = toks.get(p) {
        if is_punct(t, b'(') || is_punct(t, b'[') || is_punct(t, b'{') {
            depth = depth.saturating_add(1);
        } else if is_punct(t, b')') || is_punct(t, b']') || is_punct(t, b'}') {
            if depth == 0 {
                return p.saturating_sub(1);
            }
            depth = depth.saturating_sub(1);
        } else if depth == 0 && is_punct(t, b';') {
            return p;
        } else if depth == 0 && is_punct(t, b',') {
            return p.saturating_sub(1);
        }
        p += 1;
    }
    len.saturating_sub(1)
}

impl<'u, 's, 'a> Pass<'u, 's, 'a> {
    /// Rule [`Rule::LinearInLoop`] (`blaze::linear_in_loop`): flags `O(N)` collection shifts and
    /// linear scans executed inside `for`, `while`, or `loop` bodies.
    pub(crate) fn linear_in_loop_pass(&mut self) {
        let len = self.toks.len();
        let mut stack = [BlockFrame::EMPTY; MAX_BLOCK_DEPTH];
        let mut depth = 0usize;
        let mut loop_depth = 0u32;
        let mut allow_block_depth = 0u32;
        let mut allow_until_tok = 0usize;
        let mut has_allow_until = false;

        // Current enclosing `fn` start token index (for local type lookups).
        let mut cur_fn_start = 0usize;
        // Pending item header (`fn`, `impl`, `trait`, `mod`) waiting for its opening `{` or `;`.
        let mut pending_item: Option<usize> = None;
        let mut item_group_depth = 0u32;
        let mut in_impl_header = false;
        let mut impl_group_depth = 0u32;

        // Pending loop header (`for`, `while`, `loop`) waiting for its body `{`.
        let mut pending_loop_brace = false;
        let mut in_while_cond = false;
        let mut loop_group_depth = 0u32;

        let mut i = 0usize;
        // Bounded: `i` advances by at least 1 each iteration up to `len`.
        while i < len {
            let Some(&tok) = self.toks.get(i) else { break };

            // Attributes: `#![allow(blaze::linear_in_loop)]` / `#[allow(blaze::linear_in_loop)]`.
            if is_punct(tok, b'#') {
                let inner = self.toks.get(i + 1).is_some_and(|t| is_punct(*t, b'!'));
                let open_at = if inner { i + 2 } else { i + 1 };
                if self.toks.get(open_at).is_some_and(|t| is_punct(*t, b'[')) {
                    if let Some(close) = matching_close(self.toks, open_at, b'[', b']') {
                        if attr_allows_linear_in_loop(self.text, self.toks, open_at, close) {
                            if inner {
                                if depth == 0 {
                                    // Crate/file/unit-level `#![allow(blaze::linear_in_loop)]`.
                                    return;
                                }
                                if let Some(top) = depth.checked_sub(1).and_then(|idx| stack.get_mut(idx)) {
                                    if !top.allow_inside {
                                        top.allow_inside = true;
                                        allow_block_depth = allow_block_depth.saturating_add(1);
                                    }
                                }
                            } else {
                                let end = annotated_end(self.text, self.toks, close + 1);
                                if !has_allow_until || end > allow_until_tok {
                                    allow_until_tok = end;
                                    has_allow_until = true;
                                }
                            }
                        }
                        i = close + 1;
                        continue;
                    }
                }
            }

            match tok.k {
                K::P(b'(' | b'[') => {
                    if pending_item.is_some() {
                        item_group_depth = item_group_depth.saturating_add(1);
                    }
                    if in_impl_header {
                        impl_group_depth = impl_group_depth.saturating_add(1);
                    }
                    if pending_loop_brace {
                        loop_group_depth = loop_group_depth.saturating_add(1);
                    }
                }
                K::P(b')' | b']') => {
                    if pending_item.is_some() {
                        item_group_depth = item_group_depth.saturating_sub(1);
                    }
                    if in_impl_header {
                        impl_group_depth = impl_group_depth.saturating_sub(1);
                    }
                    if pending_loop_brace {
                        loop_group_depth = loop_group_depth.saturating_sub(1);
                    }
                }
                K::P(b';') => {
                    if pending_item.is_some() && item_group_depth == 0 {
                        pending_item = None;
                    }
                    if in_impl_header && impl_group_depth == 0 {
                        in_impl_header = false;
                    }
                    if pending_loop_brace && loop_group_depth == 0 {
                        pending_loop_brace = false;
                        in_while_cond = false;
                    }
                }
                K::P(b'{') => {
                    let kind = if let Some(fn_at) = pending_item.filter(|_| item_group_depth == 0) {
                        pending_item = None;
                        in_impl_header = false;
                        impl_group_depth = 0;
                        let saved_loops = loop_depth;
                        let saved_fn_start = cur_fn_start;
                        loop_depth = 0;
                        cur_fn_start = fn_at;
                        FrameKind::ItemBoundary { saved_loops, saved_fn_start }
                    } else if pending_loop_brace && loop_group_depth == 0 {
                        pending_loop_brace = false;
                        in_while_cond = false;
                        loop_depth = loop_depth.saturating_add(1);
                        FrameKind::LoopBody
                    } else {
                        if in_impl_header && impl_group_depth == 0 {
                            in_impl_header = false;
                        }
                        FrameKind::Normal
                    };
                    if let Some(slot) = stack.get_mut(depth) {
                        *slot = BlockFrame { kind, allow_inside: false };
                    }
                    depth = depth.saturating_add(1);
                }
                K::P(b'}') => {
                    if depth > 0 {
                        depth -= 1;
                        if let Some(&frame) = stack.get(depth) {
                            if frame.allow_inside {
                                allow_block_depth = allow_block_depth.saturating_sub(1);
                            }
                            match frame.kind {
                                FrameKind::LoopBody => {
                                    loop_depth = loop_depth.saturating_sub(1);
                                }
                                FrameKind::ItemBoundary { saved_loops, saved_fn_start } => {
                                    loop_depth = saved_loops;
                                    cur_fn_start = saved_fn_start;
                                }
                                FrameKind::Normal => {}
                            }
                        }
                    }
                }
                K::Ident => {
                    let w = tok_str(self.text, tok);
                    // Track item headers (`fn`, `impl`, `trait`, `mod`) for `whole == split`
                    // and to distinguish `impl Trait for Type` from `for` loops.
                    if !is_method_at(self.toks, i) {
                        match w {
                            "fn" => {
                                // Only real `fn name` items, not `fn(...)` function pointer types.
                                if self.toks.get(i + 1).is_some_and(|n| matches!(n.k, K::Ident | K::Raw)) {
                                    pending_item = Some(i);
                                    item_group_depth = 0;
                                }
                            }
                            "impl" => {
                                pending_item = Some(i);
                                item_group_depth = 0;
                                in_impl_header = true;
                                impl_group_depth = 0;
                            }
                            "trait" | "mod" => {
                                if self.toks.get(i + 1).is_some_and(|n| matches!(n.k, K::Ident | K::Raw)) {
                                    pending_item = Some(i);
                                    item_group_depth = 0;
                                }
                            }
                            "for" => {
                                let is_hrtb = self.toks.get(i + 1).is_some_and(|n| is_punct(*n, b'<'));
                                let is_comptime = self.toks.get(i + 1).is_some_and(|n| is_ident(self.text, *n, "const"));
                                if !in_impl_header && !is_hrtb && !is_comptime {
                                    pending_loop_brace = true;
                                    in_while_cond = false;
                                    loop_group_depth = 0;
                                }
                            }
                            "while" => {
                                pending_loop_brace = true;
                                in_while_cond = true;
                                loop_group_depth = 0;
                            }
                            "loop" => {
                                if self.toks.get(i + 1).is_some_and(|n| is_punct(*n, b'{')) {
                                    pending_loop_brace = true;
                                    in_while_cond = false;
                                    loop_group_depth = 0;
                                }
                            }
                            _ => {}
                        }
                    } else if (loop_depth > 0 || in_while_cond)
                        && allow_block_depth == 0
                        && !(has_allow_until && i <= allow_until_tok)
                    {
                        if let Some(advance_to) = self.check_linear_method(i, tok, w, cur_fn_start) {
                            i = advance_to;
                            continue;
                        }
                    }
                }
                _ => {}
            }
            i += 1;
        }
    }

    /// Checks a method call token `tok` (`w`, preceded by a single `.`) inside a loop.
    /// Returns `Some(next_i)` when a multi-segment chain was matched so the caller skips past it.
    fn check_linear_method(&mut self, i: usize, tok: Tok, w: &str, cur_fn_start: usize) -> Option<usize> {
        let dot_idx = i.checked_sub(1)?;
        let dot = *self.toks.get(dot_idx)?;
        let next_open = self.toks.get(i + 1).is_some_and(|n| is_punct(*n, b'('));

        match w {
            // Unambiguous O(N) shift methods on contiguous Blaze collections.
            "insert_shift" | "remove_shift" | "insert_slice_shift" | "try_insert_slice_shift" if next_open => {
                self.cost.add(Rule::LinearInLoop);
                self.cands.push(Cand {
                    template: Template::LinearShiftInLoop,
                    range: Span::new(dot.start, tok.end),
                    arg: None,
                    plan: Plan::None,
                });
                None
            }
            // `.insert(0, ..)` on non-Map/Set receivers.
            "insert" if next_open => {
                let arg0 = *self.toks.get(i + 2)?;
                let comma = *self.toks.get(i + 3)?;
                if arg0.k == K::Int && is_punct(comma, b',') && is_zero_int_lit(tok_str(self.text, arg0)) {
                    if self.receiver_is_map_or_set(dot_idx, cur_fn_start) {
                        return None;
                    }
                    self.cost.add(Rule::LinearInLoop);
                    self.cands.push(Cand {
                        template: Template::LinearShiftInLoop,
                        range: Span::new(dot.start, comma.end),
                        arg: None,
                        plan: Plan::None,
                    });
                }
                None
            }
            // `.remove(0)` (literal `0`, never `&0`) on non-Map/Set receivers.
            "remove" if next_open => {
                let arg0 = *self.toks.get(i + 2)?;
                let close = *self.toks.get(i + 3)?;
                if arg0.k == K::Int && is_punct(close, b')') && is_zero_int_lit(tok_str(self.text, arg0)) {
                    if self.receiver_is_map_or_set(dot_idx, cur_fn_start) {
                        return None;
                    }
                    self.cost.add(Rule::LinearInLoop);
                    self.cands.push(Cand {
                        template: Template::LinearShiftInLoop,
                        range: Span::new(dot.start, close.end),
                        arg: None,
                        plan: Plan::None,
                    });
                }
                None
            }
            // `.iter().{any,find,position,rposition}(..)` and `.iter().rev().{find,position,any}(..)`
            // (plus `.iter_mut()` equivalents).
            "iter" | "iter_mut" if next_open => {
                if !self.toks.get(i + 2).is_some_and(|t| is_punct(*t, b')'))
                    || !self.toks.get(i + 3).is_some_and(|t| is_punct(*t, b'.'))
                {
                    return None;
                }
                if receiver_is_array_literal(self.text, self.toks, dot_idx) {
                    return None;
                }
                let m1 = *self.toks.get(i + 4)?;
                if m1.k != K::Ident {
                    return None;
                }
                let m1_name = tok_str(self.text, m1);
                if matches!(m1_name, "any" | "find" | "position" | "rposition")
                    && self.toks.get(i + 5).is_some_and(|t| is_punct(*t, b'('))
                {
                    self.cost.add(Rule::LinearInLoop);
                    self.cands.push(Cand {
                        template: Template::LinearScanInLoop,
                        range: Span::new(dot.start, m1.end),
                        arg: None,
                        plan: Plan::None,
                    });
                    return Some(i + 5);
                }
                if m1_name == "rev"
                    && self.toks.get(i + 5).is_some_and(|t| is_punct(*t, b'('))
                    && self.toks.get(i + 6).is_some_and(|t| is_punct(*t, b')'))
                    && self.toks.get(i + 7).is_some_and(|t| is_punct(*t, b'.'))
                {
                    let m2 = *self.toks.get(i + 8)?;
                    if m2.k == K::Ident
                        && matches!(tok_str(self.text, m2), "find" | "position" | "any")
                        && self.toks.get(i + 9).is_some_and(|t| is_punct(*t, b'('))
                    {
                        self.cost.add(Rule::LinearInLoop);
                        self.cands.push(Cand {
                            template: Template::LinearScanInLoop,
                            range: Span::new(dot.start, m2.end),
                            arg: None,
                            plan: Plan::None,
                        });
                        return Some(i + 9);
                    }
                }
                None
            }
            // Blaze-own's explicit linear scan `.scan_for(..)`.
            "scan_for" if next_open => {
                self.cost.add(Rule::LinearInLoop);
                self.cands.push(Cand {
                    template: Template::LinearScanInLoop,
                    range: Span::new(dot.start, tok.end),
                    arg: None,
                    plan: Plan::None,
                });
                None
            }
            // `.contains(..)` ONLY when the receiver is provably a local Vec/slice (never Map/Set/unknown).
            "contains" if next_open => {
                if self.receiver_is_proven_linear_seq(dot_idx, cur_fn_start) {
                    self.cost.add(Rule::LinearInLoop);
                    self.cands.push(Cand {
                        template: Template::LinearScanInLoop,
                        range: Span::new(dot.start, tok.end),
                        arg: None,
                        plan: Plan::None,
                    });
                }
                None
            }
            _ => None,
        }
    }

    /// True when the receiver immediately before `dot_idx` is a local binding provably typed or
    /// initialized as a `Vec`/`AVec`/`FixedVec`/`VecDeque` or unsized slice `&[T]`.
    fn receiver_is_proven_linear_seq(&self, dot_idx: usize, cur_fn_start: usize) -> bool {
        let Some(recv_idx) = dot_idx.checked_sub(1) else { return false };
        let Some(&recv) = self.toks.get(recv_idx) else { return false };
        if recv.k != K::Ident {
            return false;
        }
        // Only bare locals/params (not field accesses `self.set.contains` or path segments).
        if recv_idx > 0 && self.toks.get(recv_idx - 1).is_some_and(|p| is_punct(*p, b'.')) {
            return false;
        }
        if recv_idx >= 2 && is_double_colon(self.toks, recv_idx - 2) {
            return false;
        }
        let name = tok_str(self.text, recv);
        classify_local(self.text, self.toks, name, cur_fn_start, recv_idx) == Some(LocalKind::LinearSeq)
    }

    /// True when the receiver immediately before `dot_idx` is a known `Map`/`Set` (by local
    /// type/init or obvious map/set identifier name when not proven to be a linear sequence).
    fn receiver_is_map_or_set(&self, dot_idx: usize, cur_fn_start: usize) -> bool {
        let Some(recv_idx) = dot_idx.checked_sub(1) else { return false };
        let Some(&recv) = self.toks.get(recv_idx) else { return false };
        if recv.k != K::Ident {
            return false;
        }
        let name = tok_str(self.text, recv);
        let is_bare_local = !(recv_idx > 0 && self.toks.get(recv_idx - 1).is_some_and(|p| is_punct(*p, b'.')))
            && !(recv_idx >= 2 && is_double_colon(self.toks, recv_idx - 2));
        if is_bare_local {
            match classify_local(self.text, self.toks, name, cur_fn_start, recv_idx) {
                Some(LocalKind::MapOrSet) => return true,
                Some(LocalKind::LinearSeq) => return false,
                _ => {}
            }
        }
        is_map_or_set_name(name)
    }
}
