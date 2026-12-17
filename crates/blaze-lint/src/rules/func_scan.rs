#![blaze::spelling_table = "keyword and Vec constructor spellings shared by the functional-style lint rules"]
//! Shared zero-allocation token-scan helpers for the functional-style lint pack:
//! `manual_any_all_find`, `manual_map_filter_push`, `manual_fold_reduce`,
//! `temp_vec_between_loops`, `impure_combinator_capture`, and `manual_option_result_combinator`.
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation, zero `as` casts,
//! bounded scans only, `whole == split` safe.

use blaze_own::Alloc;

use super::{
    StreamFindings, impure_combinator_capture as capture, manual_any_all_find as any_all_find,
    manual_fold_reduce as fold, manual_map_filter_push as map_push,
    manual_option_result_combinator as option_result, temp_vec_between_loops as temp_vec,
};
use crate::engine::K;
use crate::rules::scope_track::matching_angle_close;
use crate::rules::{View, find_fn_parts, find_loop_body_open, nested_item_end};
use crate::sequences::{BUCKET_VEC_TYPES, W_FN, W_FOR, W_IMPL, W_LET, W_MOD, W_TRAIT};
use crate::{Rule, RuleMask, RuleSet, Template};

const VEC_CTORS: [&str; 4] = ["new", "new_in", "with_capacity", "with_capacity_in"];

const LOOP_RULES: RuleMask = RuleSet::only(&[
    Rule::ManualAnyAllFind,
    Rule::ManualMapFilterPush,
    Rule::ManualFoldReduce,
    Rule::TempVecBetweenLoops,
]).enabled_bits();
const BINDING_RULES: RuleMask = LOOP_RULES.union(Rule::ImpureCombinatorCapture.bit());
pub(super) const RULES: RuleMask = BINDING_RULES.union(Rule::ManualOptionResultCombinator.bit());
const VEC_RULES: RuleMask = Rule::ManualMapFilterPush.bit().union(Rule::TempVecBetweenLoops.bit());
const MAX_FN_DEPTH: usize = 32;
const MAX_BLOCK_DEPTH: usize = 128;

#[derive(Clone, Copy)]
pub(super) struct Binding<'u, D> {
    pub(super) name: &'u str,
    pub(super) let_idx: usize,
    pub(super) block_depth: usize,
    pub(super) fn_depth: usize,
    pub(super) data: D,
}

struct Bindings<'u, D, const N: usize> {
    rows: [Binding<'u, D>; N],
    len: usize,
}

impl<'u, D: Copy, const N: usize> Bindings<'u, D, N> {
    const fn new(data: D) -> Self {
        Self { rows: [Binding { name: "", let_idx: 0, block_depth: 0, fn_depth: 0, data }; N], len: 0 }
    }

    fn rows(&self) -> &[Binding<'u, D>] {
        &self.rows[..self.len]
    }

    fn bind(&mut self, name: &'u str, let_idx: usize, block_depth: usize, fn_depth: usize, data: Option<D>) {
        let position = self.rows().iter().position(|row| row.fn_depth == fn_depth && row.name == name);
        if let Some(data) = data {
            let row = Binding { name, let_idx, block_depth, fn_depth, data };
            if let Some(at) = position {
                self.rows[at] = row;
            } else if self.len < N {
                self.rows[self.len] = row;
                self.len += 1;
            }
        } else if let Some(at) = position {
            self.remove(at);
        }
    }

    fn close(&mut self, depth: usize) {
        let mut at = 0;
        // Bounded: at most N live bindings.
        while at < self.len {
            if self.rows[at].block_depth >= depth {
                self.remove(at);
            } else {
                at += 1;
            }
        }
    }

    fn remove(&mut self, at: usize) {
        self.len -= 1;
        self.rows[at] = self.rows[self.len];
    }
}

#[derive(Clone, Copy)]
pub(super) struct VecInitializer {
    pub(super) semi: usize,
    pub(super) block_close: usize,
}

/// Shared binding and lexical state for the functional rules. Only candidate statements and
/// expressions go to the rule-specific recognizers.
pub(crate) struct Stream<'u> {
    flags: Bindings<'u, any_all_find::InitKind, 32>,
    vecs: Bindings<'u, VecInitializer, 32>,
    accs: Bindings<'u, (), 32>,
    muts: Bindings<'u, (), 64>,
    float_params: [fold::FloatParam<'u>; fold::MAX_FLOAT_PARAMS],
    float_params_len: usize,
    fn_depths: [usize; MAX_FN_DEPTH],
    fn_depth: usize,
    block_closes: [Option<usize>; MAX_BLOCK_DEPTH],
    block_depth: usize,
    pending_item: bool,
    item_group: u32,
    const_context: option_result::ConstContext,
}

impl<'u> Stream<'u> {
    pub(crate) const fn new() -> Self {
        Self {
            flags: Bindings::new(any_all_find::InitKind::False),
            vecs: Bindings::new(VecInitializer { semi: 0, block_close: 0 }),
            accs: Bindings::new(()),
            muts: Bindings::new(()),
            float_params: [fold::FloatParam::EMPTY; fold::MAX_FLOAT_PARAMS],
            float_params_len: 0,
            fn_depths: [0; MAX_FN_DEPTH],
            fn_depth: 0,
            block_closes: [None; MAX_BLOCK_DEPTH],
            block_depth: 0,
            pending_item: false,
            item_group: 0,
            const_context: option_result::ConstContext::new(),
        }
    }

    pub(crate) fn token(
        &mut self,
        view: &View<'u, '_>,
        i: usize,
        rules: &RuleSet,
        cands: &mut StreamFindings,
        alloc: Alloc<'_>,
    ) {
        if !rules.runs_any(RULES) {
            return;
        }
        let Some(tok) = view.tok(i) else { return };
        if tok.in_attr() {
            return;
        }
        let bare_word = !tok.after_dot() && !tok.after_colons();
        if rules.runs(Rule::ManualOptionResultCombinator) {
            let mut sink = cands.sink::<{ Template::ManualOptionResultCombinator.id() }>(alloc);
            self.const_context.token(view, &mut sink, i, tok, bare_word);
        }
        if !rules.runs_any(BINDING_RULES) {
            return;
        }
        match tok.k {
            K::P(b'(' | b'[') if self.pending_item => self.item_group = self.item_group.saturating_add(1),
            K::P(b')' | b']') if self.pending_item => self.item_group = self.item_group.saturating_sub(1),
            K::P(b';') if self.item_group == 0 => self.pending_item = false,
            K::P(b'{') => {
                self.block_depth += 1;
                if self.pending_item && self.item_group == 0
                    && !(i > 0 && matches!(view.ident(i - 1), Some("const" | "using" | "comptime")))
                {
                    self.pending_item = false;
                    if self.fn_depth < MAX_FN_DEPTH {
                        self.fn_depths[self.fn_depth] = self.block_depth;
                        self.fn_depth += 1;
                    }
                }
                if self.block_depth < MAX_BLOCK_DEPTH {
                    self.block_closes[self.block_depth] = view.closing(i);
                }
            }
            K::P(b'}') => self.close_block(),
            K::Ident if !self.muts.rows().is_empty() && !tok.in_comptime()
                && view.punct(i + 1, b'(') && capture::PURE_COMBINATORS.contains(&view.str_at(i))
                && (tok.after_dot() || super::scope_track::piped_path(view, i)) =>
            {
                if let Some(close) = view.closing(i + 1) {
                    let mut sink = cands.sink::<{ Template::ImpureCombinatorCapture.id() }>(alloc);
                    capture::check_combinator_call(view, &mut sink, self.muts.rows(), self.fn_depth, i, i + 1, close);
                }
            }
            K::Ident if bare_word => match tok.word() {
                W_FN if view.path_ident(i + 1).is_some() => {
                    self.pending_item = true;
                    self.item_group = 0;
                    if rules.runs(Rule::ManualFoldReduce) {
                        if let Some((params_open, params_close, _, _)) = find_fn_parts(view, i) {
                            fold::collect_float_params(
                                view, params_open + 1, params_close, self.fn_depth + 1,
                                &mut self.float_params, &mut self.float_params_len,
                            );
                        }
                    }
                }
                W_IMPL | W_TRAIT | W_MOD => {
                    self.pending_item = true;
                    self.item_group = 0;
                }
                W_LET => self.on_let(view, i, rules),
                W_FOR if rules.runs_any(LOOP_RULES) && is_for_loop_start(view, i) => {
                    self.on_for(view, i, rules, cands, alloc);
                }
                _ => {}
            },
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }

    fn close_block(&mut self) {
        self.flags.close(self.block_depth);
        self.vecs.close(self.block_depth);
        self.accs.close(self.block_depth);
        self.muts.close(self.block_depth);
        if self.fn_depth > 0 && self.fn_depths[self.fn_depth - 1] == self.block_depth {
            let mut at = 0;
            // Bounded: at most MAX_FLOAT_PARAMS live bindings.
            while at < self.float_params_len {
                if self.float_params[at].fn_depth >= self.fn_depth {
                    self.float_params_len -= 1;
                    self.float_params[at] = self.float_params[self.float_params_len];
                } else {
                    at += 1;
                }
            }
            self.fn_depth -= 1;
        }
        self.block_depth = self.block_depth.saturating_sub(1);
    }

    fn on_let(&mut self, view: &View<'u, '_>, i: usize, rules: &RuleSet) {
        let Some(name) = parse_let_binding_name(view, i) else { return };
        let depth = self.block_depth;
        let f = self.fn_depth;
        let mutable = view.is_ident(i + 1, "mut");
        let eq = if mutable && rules.runs_any(LOOP_RULES) { skip_let_type_to_eq(view, i + 3) } else { None };
        if rules.runs(Rule::ManualAnyAllFind) {
            let kind = eq.and_then(|eq| any_all_find::flag_initializer(view, eq + 1));
            self.flags.bind(name, i, depth, f, kind);
        }
        if rules.runs_any(VEC_RULES) {
            let block_close = self.block_closes.get(depth).copied().flatten().unwrap_or(view.len());
            let init = eq.and_then(|eq| {
                // Repeated incomplete bindings can all share one terminator.
                let limit = block_close.min(eq.saturating_add(super::MAX_HEADER_STEPS));
                let semi = find_stmt_semi(view, eq + 1, limit)?;
                is_vec_ctor_expr(view, eq + 1, semi).then_some(VecInitializer { semi, block_close })
            });
            self.vecs.bind(name, i, depth, f, init);
        }
        if rules.runs(Rule::ManualFoldReduce) {
            let acc = eq.is_some_and(|eq| {
                fold::is_non_float_scalar_initializer(view, i + 3, eq, &self.float_params[..self.float_params_len], f)
            });
            self.accs.bind(name, i, depth, f, acc.then_some(()));
        }
        if rules.runs(Rule::ImpureCombinatorCapture) {
            self.muts.bind(name, i, depth, f, mutable.then_some(()));
        }
    }

    fn on_for(&self, view: &View<'u, '_>, i: usize, rules: &RuleSet, cands: &mut StreamFindings, alloc: Alloc<'_>) {
        let flags = self.flags.rows();
        let vecs = self.vecs.rows();
        let accs = self.accs.rows();
        if flags.is_empty() && vecs.is_empty() && accs.is_empty() {
            return;
        }
        let Some(open) = find_loop_body_open(view, i + 1) else { return };
        let Some(close) = view.closing(open) else { return };
        // Bodies overlap for nested loops. Do not infer purity from a prefix.
        if close.saturating_sub(i) > super::MAX_HEADER_STEPS || find_for_in_kw(view, i, open).is_none() {
            return;
        }
        if !vecs.is_empty() && rules.runs(Rule::TempVecBetweenLoops) {
            let mut sink = cands.sink::<{ Template::TempVecBetweenLoops.id() }>(alloc);
            temp_vec::check_first_loop(view, &mut sink, vecs, self.block_depth, self.fn_depth, i, open, close);
        }
        if (flags.is_empty() && accs.is_empty() && !rules.runs(Rule::ManualMapFilterPush))
            || is_indexed_len_loop(view, i, open, close)
        {
            return;
        }
        if !flags.is_empty() {
            let mut sink = cands.sink::<{ Template::ManualAnyAllFind.id() }>(alloc);
            any_all_find::check_for_loop(view, &mut sink, flags, self.fn_depth, i, open, close);
        }
        if !vecs.is_empty() && rules.runs(Rule::ManualMapFilterPush) {
            let mut sink = cands.sink::<{ Template::ManualMapFilterPush.id() }>(alloc);
            map_push::check_for_loop(view, &mut sink, vecs, self.block_depth, self.fn_depth, i, open, close);
        }
        if !accs.is_empty() {
            let mut sink = cands.sink::<{ Template::ManualFoldReduce.id() }>(alloc);
            fold::check_for_loop(view, &mut sink, accs, self.fn_depth, i, open, close);
        }
    }
}

/// True when token `i` starts a runtime `for` loop (`for <pat> in <iter> { ... }`), excluding
/// attributes, `.for`, `::for`, `impl ... for`, `for<'a>`, `for const`, and compile-time field iteration.
#[inline]
pub(crate) fn is_for_loop_start(view: &View<'_, '_>, i: usize) -> bool {
    let Some(tok) = view.tok(i) else { return false };
    !tok.in_attr()
        && !tok.in_comptime()
        && !tok.after_dot()
        && !tok.after_colons()
        && !tok.in_impl_hdr()
        && view.is_ident(i, "for")
        && !view.punct(i + 1, b'<')
        && !view.is_ident(i + 1, "const")
        && !(i > 0 && matches!(view.ident(i - 1), Some("inline" | "comptime")))
}

/// Extracts `<name>` from a simple `let [mut] <name> ...` binding (ignoring `_`).
#[inline]
pub(crate) fn parse_let_binding_name<'u>(view: &View<'u, '_>, let_idx: usize) -> Option<&'u str> {
    let idx = if view.is_ident(let_idx + 1, "mut") { let_idx + 2 } else { let_idx + 1 };
    let name = view.ident(idx)?;
    if name == "_" { None } else { Some(name) }
}

/// Given the token index immediately after `let mut <name>` (`let_idx + 3`), skips an optional
/// `: <ty>` annotation and returns the token index of the single `=` initializer operator.
pub(crate) fn skip_let_type_to_eq(view: &View<'_, '_>, start: usize) -> Option<usize> {
    let mut cur = start;
    if view.punct(cur, b':') && !view.colons(cur) {
        cur += 1;
        let limit = view.len().min(start.saturating_add(super::MAX_HEADER_STEPS));
        while cur < limit {
            if view.punct(cur, b'<') {
                cur = matching_angle_close(view, cur)? + 1;
                continue;
            }
            if view.punct(cur, b'(') || view.punct(cur, b'[') {
                cur = view.closing(cur)? + 1;
                continue;
            }
            if view.punct(cur, b'=') && !view.pair(cur, b'=', b'=') && !view.pair(cur, b'=', b'>') {
                return Some(cur);
            }
            if matches!(view.kind(cur), Some(K::P(b';' | b'{' | b'}' | b')' | b']') | K::Hole))
                || view.is_ident(cur, "let")
            {
                return None;
            }
            cur += 1;
        }
        return None;
    }
    if view.punct(cur, b'=') && !view.pair(cur, b'=', b'=') && !view.pair(cur, b'=', b'>') {
        Some(cur)
    } else {
        None
    }
}

/// Finds the first `;` at delimiter depth 0 in `start..limit`, jumping over balanced `()`/`[]`/`{}`
/// groups in O(1). Returns `None` if an unmatched `}` or `limit` is reached first.
pub(crate) fn find_stmt_semi(view: &View<'_, '_>, start: usize, limit: usize) -> Option<usize> {
    let end = limit.min(view.len());
    let mut cur = start;
    // Bounded: advances `cur` strictly forward up to `end`.
    while cur < end {
        let Some(tok) = view.tok(cur) else { break };
        match tok.k {
            K::P(b'(' | b'[' | b'{') => {
                let close = view.closing(cur)?;
                if close >= end {
                    return None;
                }
                cur = close + 1;
                continue;
            }
            K::P(b';') => return Some(cur),
            K::P(b')' | b']' | b'}') => return None,
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        cur += 1;
    }
    None
}

/// Finds the top-level `in` keyword in a `for <pat> in <iter>` header before `body_open`.
pub(crate) fn find_for_in_kw(view: &View<'_, '_>, for_idx: usize, body_open: usize) -> Option<usize> {
    let mut cur = for_idx + 1;
    // Bounded: advances `cur` strictly forward up to `body_open`.
    while cur < body_open {
        let Some(tok) = view.tok(cur) else { break };
        match tok.k {
            K::P(b'(' | b'[' | b'{') => {
                let close = view.closing(cur)?;
                if close >= body_open {
                    return None;
                }
                cur = close + 1;
                continue;
            }
            K::Ident if !tok.in_attr() && !tok.after_dot() && !tok.after_colons() && view.is_ident(cur, "in") => {
                return Some(cur);
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        cur += 1;
    }
    None
}

/// True when `for_idx` is a manual indexed slice loop (`for <idx> in 0..<s >.len() { ... [<idx>] ... }`)
/// already covered by `blaze::indexed_slice_loop`, ensuring zero duplicate findings.
pub(crate) fn is_indexed_len_loop(
    view: &View<'_, '_>,
    for_idx: usize,
    body_open: usize,
    body_close: usize,
) -> bool {
    let Some(idx_name) = view.ident(for_idx + 1) else { return false };
    if !view.is_ident(for_idx + 2, "in") {
        return false;
    }
    let mut has_dotdot = false;
    let mut has_len = false;
    let mut k = for_idx + 3;
    // Bounded: scans `for` header up to `body_open`.
    while k < body_open {
        if view.pair(k, b'.', b'.') {
            has_dotdot = true;
        } else if view.tok(k).is_some_and(|tok| tok.after_dot())
            && view.is_ident(k, "len")
            && view.punct(k + 1, b'(')
            && view.punct(k + 2, b')')
        {
            has_len = true;
        }
        k += 1;
    }
    if !has_dotdot || !has_len {
        return false;
    }
    // Check if the body indexes with `[<idx_name> ...]`.
    let mut j = body_open + 1;
    // Bounded: scans loop body up to `body_close`.
    while j < body_close {
        if let Some(end) = nested_item_end(view, j) {
            j = (end + 1).min(body_close);
            continue;
        }
        if view.punct(j, b'[') {
            if let Some(close) = view.closing(j).filter(|&close| close < body_close) {
                if range_mentions_ident(view, j + 1, close, idx_name) {
                    return true;
                }
                // Already inspected every nested index in this bracket.
                j = close + 1;
                continue;
            }
        }
        j += 1;
    }
    false
}

/// True when `from..to` is a fresh empty Vec-like constructor:
/// `Vec::new()`, `Vec::with_capacity(..)`, `blaze_own::cap::Vec::<T>::new()`, or `vec![]`
/// (with optional path prefix and turbofish).
pub(crate) fn is_vec_ctor_expr(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    if from >= to {
        return false;
    }
    // Skip leading path segments ending at `<ident>` (`alloc::vec::Vec` or `alloc::vec`).
    let mut cur = from;
    if view.colons(cur) {
        cur += 2;
    }
    // Handle `[path::]vec![]` or `[path::]vec!()`.
    if to - from >= 4 {
        let open_m = to - 2;
        if ((view.punct(open_m, b'[') && view.punct(to - 1, b']'))
            || (view.punct(open_m, b'(') && view.punct(to - 1, b')')))
            && view.punct(open_m - 1, b'!')
            && view.is_ident(open_m - 2, "vec")
            && is_simple_path_prefix(view, cur, open_m - 2)
        {
            return true;
        }
    }

    // Handle `[path::]<VecType>[::<...>]::<ctor>[::<...>](<args>)`.
    // Walk forward over `ident ::` segments until finding a `<VecType>`.
    // Bounded: `cur` strictly increases up to `to`.
    while cur < to {
        let Some(name) = view.ident(cur) else {
            return false;
        };
        let mut next = cur + 1;
        if BUCKET_VEC_TYPES.contains(&name) {
            // Optional turbofish `::<...>` on the Vec type.
            if next + 2 < to && view.colons(next) && view.punct(next + 2, b'<') {
                let Some(gt) = matching_angle_close(view, next + 2) else { return false };
                next = gt + 1;
            }
            if next + 2 >= to || !view.colons(next) {
                return false;
            }
            let ctor_idx = next + 2;
            let Some(ctor) = view.ident(ctor_idx) else { return false };
            if !VEC_CTORS.contains(&ctor) {
                return false;
            }
            let mut arg_open = ctor_idx + 1;
            if arg_open + 2 < to && view.colons(arg_open) && view.punct(arg_open + 2, b'<') {
                let Some(gt) = matching_angle_close(view, arg_open + 2) else { return false };
                arg_open = gt + 1;
            }
            if arg_open >= to || !view.punct(arg_open, b'(') {
                return false;
            }
            let Some(arg_close) = view.closing(arg_open) else { return false };
            return arg_close + 1 == to;
        }
        if next + 1 < to && view.colons(next) {
            cur = next + 2;
            continue;
        }
        return false;
    }
    false
}

fn is_simple_path_prefix(view: &View<'_, '_>, from: usize, end: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `end`.
    while k < end {
        if view.ident(k).is_none() || k + 2 > end || !view.colons(k + 1) {
            return false;
        }
        k += 3;
    }
    k == end
}

/// True when `from..to` (skipping nested items and attributes) contains early control flow:
/// `return`, `break`, `continue`, `yield`, `?`, or `.await`.
pub(crate) fn range_has_early_exit(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    let mut k = from;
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
        if tok.k == K::P(b'?') {
            return true;
        }
        if tok.k == K::Ident {
            if tok.after_dot() {
                if view.is_ident(k, "await") {
                    return true;
                }
            } else if !tok.after_colons()
                && matches!(view.str_at(k), "return" | "break" | "continue" | "yield")
            {
                return true;
            }
        }
        k += 1;
    }
    false
}

/// True when `from..to` (skipping nested items and attributes) contains a diverging panic macro
/// (`panic!`, `unreachable!`, `todo!`, `unimplemented!`).
pub(crate) fn range_has_diverge_macro(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        let Some(tok) = view.tok(k) else { break };
        if !tok.in_attr()
            && !tok.after_dot()
            && tok.k == K::Ident
            && matches!(view.str_at(k), "panic" | "unreachable" | "todo" | "unimplemented")
            && k + 1 < to
            && view.punct(k + 1, b'!')
        {
            return true;
        }
        k += 1;
    }
    false
}

/// True when `from..to` (skipping nested items and attributes) contains any assignment operator
/// (`=`, `+=`, `-=`, `*=`, `/=`, `%=`, `|=`, `&=`, `^=`, `<<=`, `>>=`), excluding `==`, `!=`,
/// `<=`, `>=`, and `=>`.
pub(crate) fn range_has_assignment(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        let Some(tok) = view.tok(k) else { break };
        if !tok.in_attr() && tok.k == K::P(b'=') {
            let is_eq_eq = view.pair(k, b'=', b'=') || (k > from && view.pair(k - 1, b'=', b'='));
            let is_fat_arrow = view.pair(k, b'=', b'>');
            let is_cmp_eq = k > from
                && (view.pair(k - 1, b'!', b'=')
                    || view.pair(k - 1, b'<', b'=')
                    || view.pair(k - 1, b'>', b'='));
            // `<<=` and `>>=` have `<` / `>` right before `=`, distinguish by checking `k >= from + 2` for `<<` / `>>`.
            let is_shift_assign = k >= from + 2
                && ((view.pair(k - 2, b'<', b'<') && view.pair(k - 1, b'<', b'='))
                    || (view.pair(k - 2, b'>', b'>') && view.pair(k - 1, b'>', b'=')));
            if is_shift_assign || (!is_eq_eq && !is_fat_arrow && !is_cmp_eq) {
                return true;
            }
        }
        k += 1;
    }
    false
}

/// True when `from..to` (skipping nested items and attributes) references `name` as a variable
/// (not `.field`, not `::path`, not declaration name).
pub(crate) fn range_mentions_ident(view: &View<'_, '_>, from: usize, to: usize, name: &str) -> bool {
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        if view.tok(k).is_some_and(|tok| !tok.in_attr() && !tok.after_dot() && !tok.after_colons() && !tok.is_decl_name())
            && view.is_ident(k, name)
        {
            return true;
        }
        k += 1;
    }
    false
}

/// Like [`range_mentions_ident`], but stops scanning at top-level shadowing `let [mut] <name> = <rhs>;`
/// (still checking `<rhs>` for reads of `<name>` before the shadow takes effect).
pub(crate) fn range_mentions_ident_before_shadow(
    view: &View<'_, '_>,
    from: usize,
    to: usize,
    name: &str,
) -> bool {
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
                    // Check initializer before the shadow takes effect.
                    let after_name = if view.is_ident(k + 1, "mut") { k + 3 } else { k + 2 };
                    let Some(eq) = skip_let_type_to_eq(view, after_name) else { return false };
                    let Some(semi) = find_stmt_semi(view, eq + 1, to) else { return false };
                    return range_mentions_ident(view, eq + 1, semi, name);
                }
                if view.is_ident(k, name) {
                    return true;
                }
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        k += 1;
    }
    false
}

/// True when `from..to` (the iterator expression of a `for` loop) directly iterates over `buf`:
/// `buf`, `&buf`, `&mut buf`, `&uniq buf`, `buf.iter()`, `buf.iter_mut()`, or `buf.into_iter()`.
pub(crate) fn iter_expr_consumes_buf(view: &View<'_, '_>, from: usize, to: usize, buf: &str) -> bool {
    if from >= to {
        return false;
    }
    // `buf`
    if from + 1 == to && view.is_ident(from, buf) {
        return true;
    }
    // `&buf`
    if from + 2 == to && view.punct(from, b'&') && view.is_ident(from + 1, buf) {
        return true;
    }
    // `&mut buf` / `&uniq buf`
    if from + 3 == to
        && view.punct(from, b'&')
        && matches!(view.ident(from + 1), Some("mut" | "uniq"))
        && view.is_ident(from + 2, buf)
    {
        return true;
    }
    // `buf.iter()` / `buf.iter_mut()` / `buf.into_iter()`
    if from + 5 == to
        && view.is_ident(from, buf)
        && view.punct(from + 1, b'.')
        && matches!(view.ident(from + 2), Some("iter" | "iter_mut" | "into_iter"))
        && view.punct(from + 3, b'(')
        && view.punct(from + 4, b')')
    {
        return true;
    }
    false
}

/// True when `from..to` (loop 1 body) populates `buf` at least once, and EVERY occurrence of
/// `buf` is a `.push(...)`, `.try_push(...)`, or `.extend(...)` call (no `.sort()`, `.len()`,
/// indexing, passing `buf` to a function, or shadowing).
pub(crate) fn is_pure_vec_populate_loop(view: &View<'_, '_>, from: usize, to: usize, buf: &str) -> bool {
    let mut pushes = 0usize;
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        if view.tok(k).is_some_and(|tok| !tok.in_attr() && !tok.after_dot() && !tok.after_colons() && !tok.is_decl_name())
            && view.is_ident(k, buf)
        {
            let shadowed = k > from && (view.is_ident(k - 1, "let") || view.is_ident(k - 1, "mut"));
            if shadowed {
                return false;
            }
            if k + 3 < to
                && view.punct(k + 1, b'.')
                && matches!(view.ident(k + 2), Some("push" | "try_push" | "extend"))
                && view.punct(k + 3, b'(')
            {
                let Some(close) = view.closing(k + 3).filter(|&close| close < to) else { return false };
                // Argument must not itself reference `buf` (e.g. `buf.push(buf.len())`).
                if range_mentions_ident(view, k + 4, close, buf) {
                    return false;
                }
                pushes += 1;
                k = close + 1;
                continue;
            }
            return false;
        }
        k += 1;
    }
    pushes > 0
}

/// Checks whether the statement immediately after `loop1_close` (within `block_close`) is a second
/// `for` loop linearly consuming `buf`, with no reference to `buf` inside loop 2's body and no
/// reference to `buf` anywhere after loop 2 in the enclosing block.
///
/// Shared by `temp_vec_between_loops` (which reports it) and `manual_map_filter_push` (which
/// defers to `temp_vec_between_loops` so users never receive contradictory advice).
pub(crate) fn matches_temp_vec_second_loop(
    view: &View<'_, '_>,
    buf: &str,
    loop1_close: usize,
    block_close: usize,
) -> Option<usize> {
    // Many consecutive producer/consumer pairs share suffixes. A missing
    // later use can only be inferred after reading the entire suffix.
    if block_close.saturating_sub(loop1_close) > super::MAX_HEADER_STEPS {
        return None;
    }
    let mut next = loop1_close + 1;
    if next < block_close && view.punct(next, b';') {
        next += 1;
    }
    if next >= block_close || !is_for_loop_start(view, next) {
        return None;
    }
    let loop2_open = find_loop_body_open(view, next + 1)?;
    let loop2_close = view.closing(loop2_open)?;
    if loop2_close >= block_close {
        return None;
    }
    let in_kw = find_for_in_kw(view, next, loop2_open)?;
    if !iter_expr_consumes_buf(view, in_kw + 1, loop2_open, buf) {
        return None;
    }
    if range_mentions_ident(view, loop2_open + 1, loop2_close, buf) {
        return None;
    }
    if range_mentions_ident_before_shadow(view, loop2_close + 1, block_close, buf) {
        return None;
    }
    Some(next)
}

/// Walks backward from `start`, jumping O(1) over balanced `()`/`[]`/`{}` groups, to find the
/// enclosing `{` block and return its matching `}` index.
pub(crate) fn find_enclosing_block_close(view: &View<'_, '_>, start: usize) -> Option<usize> {
    let mut p = start;
    // Repeated declarations in a flat block otherwise rescan every earlier statement.
    for _ in 0..super::MAX_HEADER_STEPS {
        p = p.checked_sub(1)?;
        let tok = view.tok(p)?;
        match tok.k {
            K::P(b')' | b']' | b'}') => {
                p = view.opening(p)?;
            }
            K::P(b'{') => return view.closing(p),
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
    None
}

/// End of a closure's parameter list. Do not cross a statement or read a
/// pipeline operator as a bar. A failed generic probe ends the scan immediately.
pub(super) fn closure_close(view: &View<'_, '_>, open: usize, limit: usize) -> Option<usize> {
    if !view.punct(open, b'|') || view.pair(open, b'|', b'>') || view.pair(open, b'|', b'=') {
        return None;
    }
    let mut k = open + 1;
    for _ in 0..super::MAX_HEADER_STEPS {
        if k >= limit {
            break;
        }
        match view.kind(k)? {
            K::P(b'(' | b'[' | b'{') => k = view.closing(k)?,
            K::P(b'<') => k = matching_angle_close(view, k)?,
            K::P(b'|') => return (!view.pair(k, b'|', b'>')).then_some(k),
            K::P(b';' | b')' | b']' | b'}') | K::Hole => return None,
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Other => {}
        }
        k += 1;
    }
    None
}

/// True when `target` lies inside the body of a `move |...| ...` closure declared in `from..target`.
pub(crate) fn is_inside_move_closure(view: &View<'_, '_>, from: usize, target: usize) -> bool {
    let len = view.len();
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `target`.
    while k < target {
        let Some(tok) = view.tok(k) else { break };
        if tok.k == K::P(b'{') {
            if let Some(close) = view.closing(k).filter(|&close| close < target) {
                k = close + 1;
                continue;
            }
        }
        if !tok.in_attr()
            && !tok.after_dot()
            && !tok.after_colons()
            && view.is_ident(k, "move")
            && k + 1 < target
        {
            // Find the closure parameter list `||` or `|...|`.
            let body_start = closure_close(view, k + 1, target).map(|end| end + 1);
            if let Some(mut body) = body_start {
                // Skip optional return type `-> Ty` before `{`.
                if body + 1 < len && view.pair(body, b'-', b'>') {
                    body += 2;
                    while body < len && !view.punct(body, b'{') {
                        if view.punct(body, b'(') || view.punct(body, b'[') {
                            match view.closing(body) {
                                Some(close) => body = close + 1,
                                None => break,
                            }
                        } else if view.punct(body, b';') || view.punct(body, b'}') {
                            break;
                        } else {
                            body += 1;
                        }
                    }
                }
                if body < len && view.punct(body, b'{') {
                    if let Some(close) = view.closing(body) {
                        if target > body && target < close {
                            return true;
                        }
                        if close < target {
                            k = close + 1;
                            continue;
                        }
                    }
                } else {
                    // Single-expression closure body: runs to depth-0 `,`, `;`, `)`, `]`, `}`.
                    let mut e = body;
                    while e < len {
                        if view.punct(e, b'(') || view.punct(e, b'[') || view.punct(e, b'{') {
                            match view.closing(e) {
                                Some(close) => {
                                    if target > e && target < close {
                                        return true;
                                    }
                                    e = close + 1;
                                    continue;
                                }
                                None => break,
                            }
                        }
                        if matches!(view.kind(e), Some(K::P(b',' | b';' | b')' | b']' | b'}'))) {
                            break;
                        }
                        if e == target {
                            return true;
                        }
                        e += 1;
                    }
                    if e < target {
                        k = e + 1;
                        continue;
                    }
                }
            }
        }
        k += 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, Rows};
    use crate::{Findings, Rule, RuleSet, Unit, lint};

    fn rules_fired(rules: &[Rule], text: &str) -> Rows<Rule> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope: FILE };
        assert!(lint(&RuleSet::only(rules), &unit, alloc, &mut out).is_ok());
        Rows::from_iter(out.list.iter().map(|f| f.template.rule()))
    }

    #[test]
    fn incomplete_bindings_and_nested_indices_leave_later_loops_visible() {
        use core::fmt::Write;

        let mut src = blaze_own::FixedString::<32768>::new();
        assert!(src.write_str("fn f() {").is_ok());
        for prefix in ["let mut x = ", "let mut x: "] {
            for _ in 0..1024 {
                assert!(src.write_str(prefix).is_ok());
            }
            assert!(src.write_str(";").is_ok());
        }
        assert!(src.write_str("let mut n = 0; for i in 0..xs.len() { n += ").is_ok());
        for _ in 0..512 {
            assert!(src.write_str("a[").is_ok());
        }
        assert!(src.write_str("j").is_ok());
        for _ in 0..512 {
            assert!(src.write_str("]").is_ok());
        }
        assert!(src.write_str("; } }").is_ok());
        assert_eq!(rules_fired(&[Rule::ManualMapFilterPush, Rule::ManualFoldReduce], src.as_str()),
            [Rule::ManualFoldReduce]);
    }

    #[test]
    fn runtime_loop_rewrites_skip_compile_time_loops() {
        let rules = [Rule::ManualFoldReduce];
        for src in [
            "fn f() { comptime { let mut n = 0; for x in xs { n += x; } n } }",
            "comptime fn f() -> type using { a: A } { let mut n = 0; for x in xs { n += x; } T }",
            "fn f() { let mut n = 0; inline for x in xs { n += x; } n }",
        ] {
            assert!(rules_fired(&rules, src).is_empty(), "{src}");
        }
        let src = "fn f(xs: &[u64]) -> u64 using { a: A } { let mut n = 0; for &x in xs { n += x; } n }";
        assert!(rules_fired(&rules, src) == rules);
    }

    #[test]
    fn zero_overlap_across_functional_and_existing_rules() {
        let pack = [
            Rule::SequentialFloatAccum,
            Rule::CollectThenIter,
            Rule::IndexedSliceLoop,
            Rule::ManualAnyAllFind,
            Rule::ManualMapFilterPush,
            Rule::ManualFoldReduce,
            Rule::TempVecBetweenLoops,
            Rule::ImpureCombinatorCapture,
            Rule::ManualOptionResultCombinator,
        ];

        // 1. Float accumulator -> only `SequentialFloatAccum`, never `ManualFoldReduce`.
        assert!(
            rules_fired(&pack, "fn sum(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc += x; } acc }")
                == [Rule::SequentialFloatAccum]
        );
        // 2. Integer accumulator -> only `ManualFoldReduce`, never `SequentialFloatAccum`.
        assert!(
            rules_fired(&pack, "fn sum(xs: &[u64]) -> u64 { let mut acc = 0; for &x in xs { acc += x; } acc }")
                == [Rule::ManualFoldReduce]
        );
        // 3. Temp vec between two loops -> only `TempVecBetweenLoops`, never `ManualMapFilterPush`.
        assert!(
            rules_fired(
                &pack,
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x * 2); } for y in tmp { emit(y); } }",
            ) == [Rule::TempVecBetweenLoops]
        );
        // 4. Returned vec after two loops -> only `ManualMapFilterPush`, never `TempVecBetweenLoops`.
        assert!(
            rules_fired(
                &pack,
                "fn f(xs: &[u32]) -> Vec<u32> { let mut tmp = Vec::new(); for &x in xs { tmp.push(x * 2); } for &y in &tmp { emit(y); } tmp }",
            ) == [Rule::ManualMapFilterPush]
        );
        // 5. Indexed slice loops -> only `IndexedSliceLoop`, never the manual loop rules.
        assert!(
            rules_fired(
                &pack,
                "fn f(xs: &[u32]) -> bool { let mut found = false; for i in 0..xs.len() { if xs[i] == 0 { found = true; break; } } found }",
            ) == [Rule::IndexedSliceLoop]
        );
        assert!(
            rules_fired(
                &pack,
                "fn f(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); for i in 0..xs.len() { out.push(xs[i] * 2); } out }",
            ) == [Rule::IndexedSliceLoop]
        );
        assert!(
            rules_fired(
                &pack,
                "fn f(xs: &[u64]) -> u64 { let mut acc = 0; for i in 0..xs.len() { acc += xs[i]; } acc }",
            ) == [Rule::IndexedSliceLoop]
        );
        // 6. `.collect().into_iter()` and single-use `let tmp: Vec<_> = ...collect(); for x in tmp`
        //    -> only `CollectThenIter`, never `TempVecBetweenLoops` or `AllocInLoop`.
        let pack_with_alloc = [
            Rule::SequentialFloatAccum,
            Rule::CollectThenIter,
            Rule::AllocInLoop,
            Rule::IndexedSliceLoop,
            Rule::ManualAnyAllFind,
            Rule::ManualMapFilterPush,
            Rule::ManualFoldReduce,
            Rule::TempVecBetweenLoops,
            Rule::ImpureCombinatorCapture,
            Rule::ManualOptionResultCombinator,
        ];
        assert!(
            rules_fired(
                &pack_with_alloc,
                "fn f(xs: &[u32]) { for y in xs.iter().map(|x| x + 1).collect::<Vec<_>>().into_iter() { emit(y); } }",
            ) == [Rule::CollectThenIter]
        );
        assert!(
            rules_fired(
                &pack_with_alloc,
                "fn f(xs: &[u32]) { let tmp: Vec<_> = xs.iter().map(|x| x + 1).collect(); for y in tmp { emit(y); } }",
            ) == [Rule::CollectThenIter]
        );
    }
}
