//! Complexity guardrail lint [`Rule::LinearInLoop`] (`blaze::linear_in_loop`): detects known
//! `O(N)` collection operations called inside a `for`, `while`, or `loop` body, preventing
//! accidental `O(N²)` blowups.
//!
//! Flagged high-confidence patterns inside loops:
//! - `O(N)` shifts: `.insert_shift(..)`, `.try_insert_shift(..)`, `.remove_shift(..)`, `.insert_slice_shift(..)`,
//!   `.try_insert_slice_shift(..)`, `.insert(0, ..)` (excluding known `Map`/`Set` receivers),
//!   and `.remove(0)` (literal integer `0`, excluding `&0` map removals and known `Map`/`Set`
//!   receivers).
//! - `O(N)` linear scans: `.iter().{any,all,find,rfind,find_map,position,rposition}(..)`,
//!   `.iter().rev().{find,position,any}(..)`, `.iter_mut()` equivalents, `.scan_for(..)`, and
//!   `.contains(..)` when the receiver is provably a local `Vec`/`FixedVec`/`VecDeque` or
//!   unsized slice (`&[T]`) — never flagging `.contains(..)` on `HashSet`/`BTreeSet`/`Map`/
//!   unknown receivers or small inline array literals `[a, b].iter().any(..)`.
//!
//! Respects `#[allow(blaze::linear_in_loop)]`, `#[expect(blaze::linear_in_loop)]`, and inner
//! `#![allow(blaze::linear_in_loop)]` / `#![expect(blaze::linear_in_loop)]` attributes.

use blaze_own::Alloc;
use blaze_own::cap::{BTreeMap, Vec};

use crate::complexity_lint::ComplexityConfig;
use crate::engine::{Cand, K, Pass, Plan, Tok};
use crate::loop_tokens::{
    is_double_colon, is_linear_seq_type_name, is_map_or_set_type_name, is_pipe, is_punct, match_delim,
    parse_uint_lit, preceding_iter_chain_dot, receiver_is_small_array, tok_str,
};
use crate::rules::{View, find_fn_parts, scope_track::is_locally_allowed};
use crate::sequences::{W_FN, W_FOR, W_LET, W_MUT, W_UNIQ};
use crate::{LintError, Rule, Span, Template};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum LocalKind {
    LinearSeq,
    MapOrSet,
    Other,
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
            // A nested array's semicolon belongs to that array.
            while k < close {
                let Some(tk) = toks.get(k) else { return LocalKind::Other };
                if matches!(tk.k, K::P(b'(' | b'[' | b'{')) {
                    let Some(end) = match_delim(match_pos, k).filter(|&end| end < close) else {
                        return LocalKind::Other;
                    };
                    k = end;
                } else if tk.k == K::P(b';') {
                    return LocalKind::Other;
                }
                k += 1;
            }
            return LocalKind::LinearSeq;
        }
        return LocalKind::Other;
    }
    // Path ending in a known collection type name (e.g. `blaze_own::cap::Vec<T>`, `HashSet<..>`).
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
        Some(_) | None => LocalKind::Other,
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
        at += 1;
        if is_double_colon(toks, at) {
            if (is_linear_seq_type_name(s) || is_map_or_set_type_name(s))
                && toks.get(at + 2).is_some_and(|&next| {
                    is_punct(next, b'<') || (next.k == K::Ident
                        && tok_str(text, next).bytes().next().is_some_and(|b| b.is_ascii_lowercase()))
                })
            {
                type_seg = Some(s);
                break;
            }
            // Lowercase segments before the collection can be modules (e.g. blaze_own::cap).
            at += 2;
        } else {
            return LocalKind::Other;
        }
    }
    match type_seg {
        Some(seg) if is_linear_seq_type_name(seg) => LocalKind::LinearSeq,
        Some(seg) if is_map_or_set_type_name(seg) => LocalKind::MapOrSet,
        Some(_) | None => LocalKind::Other,
    }
}

/// Key facts by the enclosing function's closing brace so nested items cannot
/// supply receiver types to their parent or siblings.
pub(crate) struct LinearMethods<'u> {
    functions: Vec<usize>,
    evidence: BTreeMap<(&'u str, LocalKind, usize), ()>,
}

impl<'u> LinearMethods<'u> {
    pub(crate) const fn new() -> Self {
        Self { functions: Vec::new(), evidence: BTreeMap::new() }
    }

    pub(crate) fn finish(self) using alloc: Alloc<'_> {
        self.functions.free();
        self.evidence.free();
    }

    fn function(&self) -> usize {
        self.functions.last().copied().unwrap_or(0)
    }

    fn classify(&self, name: &'u str) -> Option<LocalKind> {
        let has = |kind| {
            let scope = self.function();
            self.evidence.range((name, kind, scope)..(name, kind, scope + 1)).next().is_some()
        };
        if has(LocalKind::Other) {
            return None;
        }
        match (has(LocalKind::LinearSeq), has(LocalKind::MapOrSet)) {
            (true, false) => Some(LocalKind::LinearSeq),
            (false, true) => Some(LocalKind::MapOrSet),
            (false, false) | (true, true) => None,
        }
    }
}

fn binding_kind(text: &str, toks: &[Tok], match_pos: &[u32], k: usize) -> Option<LocalKind> {
    let prev = k.checked_sub(1).and_then(|p| toks.get(p)).copied();
    let prev2 = k.checked_sub(2).and_then(|p| toks.get(p)).copied();
    let next = toks.get(k + 1).copied();
    let typed = next.is_some_and(|c| is_punct(c, b':')) && !is_double_colon(toks, k + 1);
    let after_let = prev.is_some_and(|p| p.word() == W_LET)
        || (prev.is_some_and(|p| p.word() == W_MUT) && prev2.is_some_and(|p| p.word() == W_LET));
    let param_open = |t: Option<Tok>| t.is_some_and(|p| is_punct(p, b'(') || is_punct(p, b','));
    let param = typed && (param_open(prev) || (prev.is_some_and(|p| p.word() == W_MUT) && param_open(prev2)));
    if (after_let && typed) || param {
        return Some(classify_type_at(text, toks, match_pos, k + 2));
    }
    if after_let {
        return Some(if next.is_some_and(|c| is_punct(c, b'=')) {
            classify_init_at(text, toks, k + 2)
        } else {
            LocalKind::Other
        });
    }
    // The input to `|>` is a use, not a new closure binding shadowing a typed receiver.
    let closure = prev.is_some_and(|p| is_punct(p, b'|'))
        || (next.is_some_and(|c| is_punct(c, b'|')) && !is_pipe(toks, k + 1));
    let bound = prev.is_some_and(|p| p.word() == W_FOR)
        || next.is_some_and(|c| is_punct(c, b'@'))
        || (prev.is_some_and(|p| is_punct(p, b'('))
            && next.is_some_and(|c| is_punct(c, b')'))
            && prev2.is_some_and(|p| p.k == K::Ident && tok_str(text, p).bytes().next().is_some_and(|b| b.is_ascii_uppercase())));
    (closure || bound).then_some(LocalKind::Other)
}

impl<'u, 's, 'a> Pass<'u, 's, 'a> {
    /// Rule [`Rule::LinearInLoop`] (`blaze::linear_in_loop`): flags `O(N)` collection shifts and
    /// linear scans executed inside `for`, `while`, or `loop` bodies.
    ///
    /// Uses lex-time `TF_IN_LOOP` / `TF_AFTER_DOT` / `TF_IN_ATTR` flags + O(1) `match_pos` +
    /// shared `is_locally_allowed` so non-method / non-loop tokens take a single bit test.
    pub(crate) fn linear_method_event(&mut self, i: usize, tok: Tok, state: &mut LinearMethods<'u>)
    -> Result<(), LintError> using alloc: Alloc<'_> {
        match tok.k {
            K::Ident if tok.word() == W_FN && !tok.after_dot() && !tok.in_attr() => {
                let view = View {
                    text: self.text,
                    toks: self.toks,
                    match_pos: self.match_pos,
                    saw_allow_attr: self.saw_allow_attr,
                    local_allows: &self.local_allows[..],
                    scope: self.scope,
                };
                if let Some((_, _, _, close)) = find_fn_parts(&view, i) {
                    state.functions.try_push(close)?;
                }
            }
            K::P(b'}') if state.functions.last() == Some(&i) => {
                let _ = state.functions.pop();
            }
            K::Ident if tok.in_attr() || tok.in_comptime() => {}
            K::Ident => {
                if tok.in_loop() && tok.after_dot() && !tok.in_attr() {
                    self.check_linear_method(i, tok, tok_str(self.text, tok), state)?;
                }
                if let Some(kind) = binding_kind(self.text, self.toks, self.match_pos, i) {
                    let key = (tok_str(self.text, tok), kind, state.function());
                    let _previous = state.evidence.try_insert(key, ())?;
                }
            }
            K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        Ok(())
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
            local_allows: &self.local_allows[..],
            scope: self.scope,
        };
        is_locally_allowed(&view, i, "linear_in_loop")
    }

    /// Checks a method call token `tok` (`w`, preceded by a single `.`) inside a loop.
    fn check_linear_method(&mut self, i: usize, tok: Tok, w: &str, state: &LinearMethods<'u>)
    -> Result<(), LintError> using alloc: Alloc<'_> {
        let Some(dot_idx) = i.checked_sub(1) else { return Ok(()) };
        let dot = self.toks[dot_idx];
        let next_open = self.toks.get(i + 1).is_some_and(|n| is_punct(*n, b'('));

        match w {
            // Unambiguous O(N) shift methods on contiguous Blaze collections.
            "insert_shift" | "try_insert_shift" | "remove_shift" | "insert_slice_shift" | "try_insert_slice_shift" if next_open => {
                if self.linear_in_loop_allowed(i) {
                    return Ok(());
                }
                self.cost.add(Rule::LinearInLoop);
                self.cands.try_push(Cand {
                    template: Template::LinearShiftInLoop,
                    range: Span::new(dot.start, tok.end),
                    arg: None,
                    plan: Plan::None,
                })?;
            }
            // `.insert(0, ..)` on non-Map/Set receivers.
            "insert" if next_open => {
                let Some(&arg0) = self.toks.get(i + 2) else { return Ok(()) };
                let Some(&comma) = self.toks.get(i + 3) else { return Ok(()) };
                if arg0.k == K::Int && is_punct(comma, b',')
                    && match_delim(self.match_pos, i + 1).is_some_and(|close| i + 4 < close)
                    && parse_uint_lit(tok_str(self.text, arg0)) == Some(0)
                {
                    if self.receiver_is_map_or_set(dot_idx, state) || self.linear_in_loop_allowed(i) {
                        return Ok(());
                    }
                    self.cost.add(Rule::LinearInLoop);
                    self.cands.try_push(Cand {
                        template: Template::LinearShiftInLoop,
                        range: Span::new(dot.start, comma.end),
                        arg: None,
                        plan: Plan::None,
                    })?;
                }
            }
            // `.remove(0)` (literal `0`, never `&0`) on non-Map/Set receivers.
            "remove" if next_open => {
                let Some(&arg0) = self.toks.get(i + 2) else { return Ok(()) };
                let Some(&close) = self.toks.get(i + 3) else { return Ok(()) };
                if arg0.k == K::Int && is_punct(close, b')') && parse_uint_lit(tok_str(self.text, arg0)) == Some(0) {
                    if self.receiver_is_map_or_set(dot_idx, state) || self.linear_in_loop_allowed(i) {
                        return Ok(());
                    }
                    self.cost.add(Rule::LinearInLoop);
                    self.cands.try_push(Cand {
                        template: Template::LinearShiftInLoop,
                        range: Span::new(dot.start, close.end),
                        arg: None,
                        plan: Plan::None,
                    })?;
                }
            }
            // find_map and all occur in existing core loops (expand/extent and launch/record).
            // Keep these and rfind advisory. String rfind calls have no iterator root.
            "any" | "all" | "find" | "find_map" | "rfind" | "position" | "rposition" if next_open => {
                let Some(root) = preceding_iter_chain_dot(self.text, self.toks, self.match_pos, dot_idx, false)
                else {
                    return Ok(());
                };
                if match_delim(self.match_pos, i + 1).is_some_and(|close| close > i + 2)
                    && !receiver_is_small_array(
                        self.text, self.toks, self.match_pos, root, ComplexityConfig::DEFAULT.small_const_loop_bound,
                    )
                    && !self.linear_in_loop_allowed(root + 1)
                {
                    self.cost.add(Rule::LinearInLoop);
                    self.cands.try_push(Cand {
                        template: Template::LinearScanInLoop,
                        range: Span::new(self.toks[root].start, tok.end),
                        arg: None,
                        plan: Plan::None,
                    })?;
                }
            }
            // Blaze-own's explicit linear scan `.scan_for(..)`.
            "scan_for" if next_open => {
                if self.linear_in_loop_allowed(i) {
                    return Ok(());
                }
                self.cost.add(Rule::LinearInLoop);
                self.cands.try_push(Cand {
                    template: Template::LinearScanInLoop,
                    range: Span::new(dot.start, tok.end),
                    arg: None,
                    plan: Plan::None,
                })?;
            }
            // `.contains(..)` ONLY when the receiver is provably a local Vec/slice (never Map/Set/unknown).
            "contains" if next_open => {
                if self.receiver_is_proven_linear_seq(dot_idx, state) && !self.linear_in_loop_allowed(i) {
                    self.cost.add(Rule::LinearInLoop);
                    self.cands.try_push(Cand {
                        template: Template::LinearScanInLoop,
                        range: Span::new(dot.start, tok.end),
                        arg: None,
                        plan: Plan::None,
                    })?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// True when the receiver immediately before `dot_idx` is a local binding provably typed or
    /// initialized as a `Vec`/`FixedVec`/`VecDeque` or unsized slice `&[T]`.
    fn receiver_is_proven_linear_seq(&self, dot_idx: usize, state: &LinearMethods<'u>) -> bool {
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
        state.classify(name) == Some(LocalKind::LinearSeq)
    }

    /// True when the receiver immediately before `dot_idx` is a known `Map`/`Set` (by local
    /// type/init or obvious map/set identifier name when not proven to be a linear sequence).
    fn receiver_is_map_or_set(&self, dot_idx: usize, state: &LinearMethods<'u>) -> bool {
        let Some(recv_idx) = dot_idx.checked_sub(1) else { return false };
        let Some(&recv) = self.toks.get(recv_idx) else { return false };
        if recv.k != K::Ident {
            return false;
        }
        let name = tok_str(self.text, recv);
        let is_bare_local = !recv.after_dot() && !recv.after_colons();
        if is_bare_local {
            match state.classify(name) {
                Some(LocalKind::MapOrSet) => return true,
                Some(LocalKind::LinearSeq) => return false,
                Some(LocalKind::Other) | None => {}
            }
        }
        is_map_or_set_name(name)
    }
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found};

    #[test]
    fn pipe_input_does_not_shadow_slice_evidence() {
        let text = "fn f(xs: &[[u8; 4]]) { xs |> inspect; loop {
            comptime { let xs = 0; xs.contains(x); }
            xs.contains(x);
        } }";
        let hits = found(Rule::LinearInLoop, text, FILE);
        assert_eq!(hits.len(), 1);
        assert_eq!(hits.first().map(|(_, span)| *span), Some(".contains"));
    }
}
