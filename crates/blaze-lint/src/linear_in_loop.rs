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

use blaze_own::Alloc;

use crate::engine::{Cand, K, NO_MATCH_POS, Pass, Plan, Tok};
use crate::rules::{View, scope_track::is_locally_allowed};
use crate::sequences::{W_FN, W_FOR, W_LET, W_MUT, W_UNIQ};
use crate::{Rule, Span, Template};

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

/// O(1) matching delimiter lookup via precomputed `match_pos`.
#[inline]
fn match_delim(match_pos: &[u32], idx: usize) -> Option<usize> {
    let m = *match_pos.get(idx)?;
    (m != NO_MATCH_POS).then_some(m as usize)
}

/// Walks backwards from `at`, jumping closed `{...}` blocks in O(1) via `match_pos`, to locate
/// the enclosing `fn` keyword token index (or `0` at top level).
fn enclosing_fn_start(toks: &[Tok], match_pos: &[u32], at: usize) -> usize {
    let mut j = at;
    // Bounded: `j` strictly decreases each step.
    while j > 0 {
        j -= 1;
        let tok = toks[j];
        match tok.k {
            K::P(b'}') => {
                if let Some(open) = match_delim(match_pos, j) {
                    j = open;
                }
            }
            K::P(b'{') => {
                let lo = j.saturating_sub(32);
                let mut k = j;
                while k > lo {
                    k -= 1;
                    let t = toks[k];
                    if t.k == K::Ident
                        && t.word() == W_FN
                        && !t.after_dot()
                        && toks.get(k + 1).is_some_and(|n| matches!(n.k, K::Ident | K::Raw))
                    {
                        return k;
                    }
                    if is_punct(t, b';') || is_punct(t, b'{') || is_punct(t, b'}') {
                        break;
                    }
                }
            }
            _ => {}
        }
    }
    0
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
fn receiver_is_array_literal(text: &str, toks: &[Tok], match_pos: &[u32], dot_idx: usize) -> bool {
    let Some(close_bracket) = dot_idx.checked_sub(1) else { return false };
    if !toks.get(close_bracket).is_some_and(|t| is_punct(*t, b']')) {
        return false;
    }
    let Some(open_bracket) = match_delim(match_pos, close_bracket) else {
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
fn classify_type_at(text: &str, toks: &[Tok], match_pos: &[u32], mut at: usize) -> LocalKind {
    // Strip leading `&`, optional lifetime, and `mut`/`uniq`.
    // Bounded: advances `at` monotonically up to `toks.len()`.
    while let Some(&t) = toks.get(at) {
        if is_punct(t, b'&') || t.k == K::Life {
            at += 1;
        } else if t.k == K::Ident && matches!(t.word(), W_MUT | W_UNIQ) {
            at += 1;
        } else {
            break;
        }
    }
    let Some(&first) = toks.get(at) else { return LocalKind::Other };
    // Unsized slice `[T]` (no top-level `;` inside `[..]` — fixed arrays `[T; N]` are O(1) constant size).
    if is_punct(first, b'[') {
        if let Some(close) = match_delim(match_pos, at) {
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
fn classify_local(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    name: &str,
    from: usize,
    to: usize,
) -> Option<LocalKind> {
    let name_len = name.len() as u32;
    let mut agreed: Option<LocalKind> = None;
    let mut k = from;
    // Bounded: advances `k` by 1 each iteration up to `to`.
    while k < to {
        let Some(&tok) = toks.get(k) else { break };
        if tok.k == K::Ident && tok.end - tok.start == name_len && tok_str(text, tok) == name {
            let prev = k.checked_sub(1).and_then(|p| toks.get(p)).copied();
            let prev2 = k.checked_sub(2).and_then(|p| toks.get(p)).copied();
            let next = toks.get(k + 1).copied();
            let typed = next.is_some_and(|c| is_punct(c, b':')) && !is_double_colon(toks, k + 1);
            let after_let = prev.is_some_and(|p| p.word() == W_LET)
                || (prev.is_some_and(|p| p.word() == W_MUT) && prev2.is_some_and(|p| p.word() == W_LET));
            let param_open = |t: Option<Tok>| t.is_some_and(|p| is_punct(p, b'(') || is_punct(p, b','));
            let param = typed && (param_open(prev) || (prev.is_some_and(|p| p.word() == W_MUT) && param_open(prev2)));
            let closure = prev.is_some_and(|p| is_punct(p, b'|')) || next.is_some_and(|c| is_punct(c, b'|'));
            let bound = prev.is_some_and(|p| p.word() == W_FOR)
                || next.is_some_and(|c| is_punct(c, b'@'))
                || (prev.is_some_and(|p| is_punct(p, b'('))
                    && next.is_some_and(|c| is_punct(c, b')'))
                    && prev2.is_some_and(|p| p.k == K::Ident && tok_str(text, p).bytes().next().is_some_and(|b| b.is_ascii_uppercase())));

            let says = if after_let {
                if typed {
                    Some(classify_type_at(text, toks, match_pos, k + 2))
                } else if next.is_some_and(|c| is_punct(c, b'=')) {
                    Some(classify_init_at(text, toks, k + 2))
                } else {
                    Some(LocalKind::Other)
                }
            } else if param {
                Some(classify_type_at(text, toks, match_pos, k + 2))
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

impl<'u, 's, 'a> Pass<'u, 's, 'a> {
    /// Rule [`Rule::LinearInLoop`] (`blaze::linear_in_loop`): flags `O(N)` collection shifts and
    /// linear scans executed inside `for`, `while`, or `loop` bodies.
    ///
    /// Uses lex-time `TF_IN_LOOP` / `TF_AFTER_DOT` / `TF_IN_ATTR` flags + O(1) `match_pos` +
    /// shared `is_locally_allowed` so non-method / non-loop tokens take a single bit test.
    pub(crate) fn linear_in_loop_pass(&mut self) using alloc: Alloc<'_> {
        let len = self.toks.len();
        let mut i = 0usize;
        // Bounded: `i` advances by at least 1 each iteration up to `len`.
        while i < len {
            let tok = self.toks[i];
            if tok.k == K::Ident && tok.in_loop() && tok.after_dot() && !tok.in_attr() {
                let w = tok_str(self.text, tok);
                if let Some(advance_to) = self.check_linear_method(i, tok, w) {
                    i = advance_to;
                    continue;
                }
            }
            i += 1;
        }
    }

    #[inline]
    fn linear_in_loop_allowed(&self, i: usize) -> bool {
        if !self.saw_allow_attr {
            return false;
        }
        let view = View {
            text: self.text,
            toks: self.toks,
            match_pos: self.match_pos,
            saw_allow_attr: self.saw_allow_attr,
            scope: self.scope,
        };
        is_locally_allowed(&view, i, "linear_in_loop")
    }

    /// Checks a method call token `tok` (`w`, preceded by a single `.`) inside a loop.
    /// Returns `Some(next_i)` when a multi-segment chain was matched so the caller skips past it.
    fn check_linear_method(&mut self, i: usize, tok: Tok, w: &str) -> Option<usize> using alloc: Alloc<'_> {
        let dot_idx = i.checked_sub(1)?;
        let dot = *self.toks.get(dot_idx)?;
        let next_open = self.toks.get(i + 1).is_some_and(|n| is_punct(*n, b'('));

        match w {
            // Unambiguous O(N) shift methods on contiguous Blaze collections.
            "insert_shift" | "remove_shift" | "insert_slice_shift" | "try_insert_slice_shift" if next_open => {
                if self.linear_in_loop_allowed(i) {
                    return None;
                }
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
                    let cur_fn_start = enclosing_fn_start(self.toks, self.match_pos, i);
                    if self.receiver_is_map_or_set(dot_idx, cur_fn_start) || self.linear_in_loop_allowed(i) {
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
                    let cur_fn_start = enclosing_fn_start(self.toks, self.match_pos, i);
                    if self.receiver_is_map_or_set(dot_idx, cur_fn_start) || self.linear_in_loop_allowed(i) {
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
                if receiver_is_array_literal(self.text, self.toks, self.match_pos, dot_idx) {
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
                    if self.linear_in_loop_allowed(i) {
                        return Some(i + 5);
                    }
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
                        if self.linear_in_loop_allowed(i) {
                            return Some(i + 9);
                        }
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
                if self.linear_in_loop_allowed(i) {
                    return None;
                }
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
                let cur_fn_start = enclosing_fn_start(self.toks, self.match_pos, i);
                if self.receiver_is_proven_linear_seq(dot_idx, cur_fn_start) && !self.linear_in_loop_allowed(i) {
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
        if recv.after_dot() || recv.after_colons() {
            return false;
        }
        let name = tok_str(self.text, recv);
        classify_local(self.text, self.toks, self.match_pos, name, cur_fn_start, recv_idx) == Some(LocalKind::LinearSeq)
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
        let is_bare_local = !recv.after_dot() && !recv.after_colons();
        if is_bare_local {
            match classify_local(self.text, self.toks, self.match_pos, name, cur_fn_start, recv_idx) {
                Some(LocalKind::MapOrSet) => return true,
                Some(LocalKind::LinearSeq) => return false,
                _ => {}
            }
        }
        is_map_or_set_name(name)
    }
}
