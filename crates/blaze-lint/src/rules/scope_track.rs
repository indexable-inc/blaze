//! Shared, zero-allocation scope, `#[allow]`/`#[expect]`, and loop-body tracking for module
//! rules (`shared_lock`, `alloc_in_loop`, `pointer_chasing_collection`, `clone_in_loop`,
//! `indexed_slice_loop`).
//!
//! No recursion, no heap allocation, `#![no_std]`, `#![forbid(unsafe_code)]`.

use crate::engine::K;
use crate::rules::View;
use crate::sequences::{
    W_ALLOW, W_AS, W_CONST, W_EXPECT, W_FN, W_FOR, W_IMPL, W_LOOP, W_MOD, W_TRAIT, W_WHILE,
};

/// Fast O(1)-skipping check for whether token `target_idx` is suppressed by an active
/// `#![allow/expect(..)]` or `#[allow/expect(..)]` attribute naming `blaze::<lint_name>`,
/// `<lint_name>`, or `blaze::general`.
///
/// Costs 1 branch (`0 ns`) whenever `view.saw_allow_attr` is `false` (98%+ of units). When
/// `true`, jumps past every `{ ... }` block closing before `target_idx` in O(1) via
/// `view.closing`, inspecting only attributes on the direct ancestor chain.
#[inline]
pub(crate) fn is_locally_allowed(view: &View<'_>, target_idx: usize, lint_name: &str) -> bool {
    if !view.saw_allow_attr {
        return false;
    }
    is_locally_allowed_slow(view, target_idx, lint_name)
}

#[cold]
fn is_locally_allowed_slow(view: &View<'_>, target_idx: usize, lint_name: &str) -> bool {
    has_enclosing_attr(view, target_idx, |v, open, close| attr_allows_lint(v, open, close, lint_name))
}

/// Checks whether any enclosing `#![...]` or `#[...]` attribute before `target_idx` satisfies
/// `matches_attr(view, open_bracket, close_bracket)`.
///
/// Jumps past every `{ ... }` block closing before `target_idx` in O(1) via `view.closing`,
/// inspecting only attributes on the direct ancestor chain.
pub(crate) fn has_enclosing_attr(
    view: &View<'_>,
    target_idx: usize,
    mut matches_attr: impl FnMut(&View<'_>, usize, usize) -> bool,
) -> bool {
    let limit = target_idx.min(view.len());
    let mut i = 0usize;
    // Bounded: `i` strictly increases each iteration up to `limit`.
    while i < limit {
        let Some(tok) = view.tok(i) else { break };
        match tok.k {
            K::P(b'#') => {
                let inner = view.punct(i + 1, b'!');
                let open_at = if inner { i + 2 } else { i + 1 };
                if view.punct(open_at, b'[')
                    && let Some(close) = view.closing(open_at)
                {
                    if matches_attr(view, open_at, close) {
                        if inner {
                            // Every `{` that closed before `target_idx` was skipped below, so this
                            // inner attribute is at unit root or inside a block enclosing `target_idx`.
                            return true;
                        }
                        if target_idx <= annotated_end(view, close + 1) {
                            return true;
                        }
                    }
                    i = close + 1;
                    continue;
                }
            }
            K::P(b'{') => {
                if let Some(close) = view.closing(i)
                    && close < target_idx
                {
                    i = close + 1;
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// Maximum tracked `{` brace nesting depth without heap allocation.
const MAX_BLOCK_DEPTH: usize = 128;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameKind {
    Normal,
    LoopBody,
    /// Nested item body (`fn`, `impl`, `trait`, `mod`) resets `loop_depth` so whole-file linting
    /// matches item-by-item linting with holes (`whole == split`).
    ItemBoundary { saved_loops: u32 },
}

#[derive(Clone, Copy)]
struct BlockFrame {
    kind: FrameKind,
    allow_inside: bool,
}

impl BlockFrame {
    const EMPTY: BlockFrame = BlockFrame { kind: FrameKind::Normal, allow_inside: false };
}

/// Result of inspecting a `#` token for `#[allow(...)]` / `#[expect(...)]` / `#![...]`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum AttrStep {
    /// Token `i` does not start a valid attribute bracket.
    NotAttr,
    /// Unit-level `#![allow(blaze::<lint>)]` suppresses the entire unit.
    AllowWholeUnit,
    /// Valid attribute consumed; caller should jump `i` to this next token index.
    SkipTo(usize),
}

/// Iterative, fixed-stack tracker for scoped `#[allow]`/`#[expect]` attributes and `for`/`while`/`loop` bodies.
pub(crate) struct ScopeTrack {
    stack: [BlockFrame; MAX_BLOCK_DEPTH],
    depth: usize,
    loop_depth: u32,
    allow_block_depth: u32,
    allow_until_tok: usize,
    has_allow_until: bool,
    pending_item: bool,
    item_group_depth: u32,
    in_impl_header: bool,
    impl_group_depth: u32,
    pending_loop_brace: bool,
    in_while_cond: bool,
    loop_group_depth: u32,
}

impl ScopeTrack {
    pub(crate) const fn new() -> ScopeTrack {
        ScopeTrack {
            stack: [BlockFrame::EMPTY; MAX_BLOCK_DEPTH],
            depth: 0,
            loop_depth: 0,
            allow_block_depth: 0,
            allow_until_tok: 0,
            has_allow_until: false,
            pending_item: false,
            item_group_depth: 0,
            in_impl_header: false,
            impl_group_depth: 0,
            pending_loop_brace: false,
            in_while_cond: false,
            loop_group_depth: 0,
        }
    }

    /// True while token `i` is suppressed by an active `#![allow]`/`#[allow]`/`#[expect]`.
    #[inline]
    pub(crate) const fn is_allowed(&self, i: usize) -> bool {
        self.allow_block_depth > 0 || (self.has_allow_until && i <= self.allow_until_tok)
    }

    /// True while inside a `for`/`while`/`loop` body or a `while` condition.
    #[inline]
    pub(crate) const fn in_loop(&self) -> bool {
        self.loop_depth > 0 || self.in_while_cond
    }

    /// True while scanning the header of an `impl` block before its `for` / `{`.
    #[inline]
    pub(crate) const fn in_impl_header(&self) -> bool {
        self.in_impl_header && self.impl_group_depth == 0
    }

    /// Processes an attribute starting at `#` (`i`). Always skips past valid `[...]` brackets so
    /// attribute contents never false-trigger code rules.
    pub(crate) fn step_attr(&mut self, view: &View<'_>, i: usize, lint_name: &str) -> AttrStep {
        if !view.punct(i, b'#') {
            return AttrStep::NotAttr;
        }
        let inner = view.punct(i + 1, b'!');
        let open_at = if inner { i + 2 } else { i + 1 };
        if !view.punct(open_at, b'[') {
            return AttrStep::NotAttr;
        }
        let Some(close) = view.closing(open_at) else {
            return AttrStep::NotAttr;
        };
        if attr_allows_lint(view, open_at, close, lint_name) {
            if inner {
                if self.depth == 0 {
                    return AttrStep::AllowWholeUnit;
                }
                if let Some(top) = self.depth.checked_sub(1).and_then(|idx| self.stack.get_mut(idx)) {
                    if !top.allow_inside {
                        top.allow_inside = true;
                        self.allow_block_depth = self.allow_block_depth.saturating_add(1);
                    }
                }
            } else {
                let end = annotated_end(view, close + 1);
                if !self.has_allow_until || end > self.allow_until_tok {
                    self.allow_until_tok = end;
                    self.has_allow_until = true;
                }
            }
        }
        AttrStep::SkipTo(close + 1)
    }

    /// Updates block, item, and loop state for token `i` (call once per non-attribute token).
    pub(crate) fn step_token(&mut self, view: &View<'_>, i: usize) {
        let Some(tok) = view.tok(i) else { return };
        match tok.k {
            K::P(b'(' | b'[') => {
                if self.pending_item {
                    self.item_group_depth = self.item_group_depth.saturating_add(1);
                }
                if self.in_impl_header {
                    self.impl_group_depth = self.impl_group_depth.saturating_add(1);
                }
                if self.pending_loop_brace {
                    self.loop_group_depth = self.loop_group_depth.saturating_add(1);
                }
            }
            K::P(b')' | b']') => {
                if self.pending_item {
                    self.item_group_depth = self.item_group_depth.saturating_sub(1);
                }
                if self.in_impl_header {
                    self.impl_group_depth = self.impl_group_depth.saturating_sub(1);
                }
                if self.pending_loop_brace {
                    self.loop_group_depth = self.loop_group_depth.saturating_sub(1);
                }
            }
            K::P(b';') => {
                if self.pending_item && self.item_group_depth == 0 {
                    self.pending_item = false;
                }
                if self.in_impl_header && self.impl_group_depth == 0 {
                    self.in_impl_header = false;
                }
                if self.pending_loop_brace && self.loop_group_depth == 0 {
                    self.pending_loop_brace = false;
                    self.in_while_cond = false;
                }
            }
            K::P(b'{') => {
                let kind = if self.pending_item && self.item_group_depth == 0 {
                    let saved_loops = self.loop_depth;
                    self.loop_depth = 0;
                    self.pending_item = false;
                    self.in_impl_header = false;
                    self.pending_loop_brace = false;
                    self.in_while_cond = false;
                    FrameKind::ItemBoundary { saved_loops }
                } else if self.pending_loop_brace && self.loop_group_depth == 0 {
                    self.pending_loop_brace = false;
                    self.in_while_cond = false;
                    self.loop_depth = self.loop_depth.saturating_add(1);
                    FrameKind::LoopBody
                } else {
                    FrameKind::Normal
                };
                if let Some(slot) = self.stack.get_mut(self.depth) {
                    *slot = BlockFrame { kind, allow_inside: false };
                }
                self.depth += 1;
            }
            K::P(b'}') => {
                if self.depth > 0 {
                    self.depth -= 1;
                    if let Some(&frame) = self.stack.get(self.depth) {
                        if frame.allow_inside {
                            self.allow_block_depth = self.allow_block_depth.saturating_sub(1);
                        }
                        match frame.kind {
                            FrameKind::LoopBody => {
                                self.loop_depth = self.loop_depth.saturating_sub(1);
                            }
                            FrameKind::ItemBoundary { saved_loops } => {
                                self.loop_depth = saved_loops;
                            }
                            FrameKind::Normal => {}
                        }
                    }
                }
            }
            K::Ident => match tok.word() {
                W_FN => {
                    // Only item `fn name`, never `fn(u32)` function pointer types.
                    if view.ident(i + 1).is_some() {
                        self.pending_item = true;
                        self.item_group_depth = 0;
                    }
                }
                W_IMPL => {
                    self.pending_item = true;
                    self.item_group_depth = 0;
                    self.in_impl_header = true;
                    self.impl_group_depth = 0;
                }
                W_TRAIT | W_MOD => {
                    self.pending_item = true;
                    self.item_group_depth = 0;
                }
                W_FOR => {
                    if self.in_impl_header && self.impl_group_depth == 0 {
                        // `impl Trait for Type` is not a loop.
                        self.in_impl_header = false;
                    } else if view.punct(i + 1, b'<')
                        || view.tok(i + 1).is_some_and(|n| n.word() == W_CONST)
                    {
                        // `for<'a>` HRTB or `for const` comptime unroll is not a runtime loop.
                    } else {
                        self.pending_loop_brace = true;
                        self.in_while_cond = false;
                        self.loop_group_depth = 0;
                    }
                }
                W_WHILE => {
                    self.pending_loop_brace = true;
                    self.in_while_cond = true;
                    self.loop_group_depth = 0;
                }
                W_LOOP => {
                    self.pending_loop_brace = true;
                    self.in_while_cond = false;
                    self.loop_group_depth = 0;
                }
                _ => {}
            },
            _ => {}
        }
    }
}

/// True when `view[open_bracket + 1 .. close_bracket]` contains `allow(..)` or `expect(..)` naming
/// `blaze::<lint_name>`, `<lint_name>`, or `blaze::general` (directly or inside `cfg_attr`).
pub(crate) fn attr_allows_lint(view: &View<'_>, open_bracket: usize, close_bracket: usize, lint_name: &str) -> bool {
    let mut k = open_bracket + 1;
    // Bounded: advances `k` strictly up to `close_bracket`.
    while k < close_bracket {
        if view.tok(k).is_some_and(|t| t.word() == W_ALLOW || t.word() == W_EXPECT) && view.punct(k + 1, b'(') {
            if let Some(end_paren) = view.closing(k + 1) {
                let limit = end_paren.min(close_bracket);
                let mut j = k + 2;
                // Bounded: walks tokens inside `allow(..)` / `expect(..)`.
                while j < limit {
                    if view.is_ident(j, lint_name) {
                        let preceded_by_colons = j >= 2 && view.colons(j - 2);
                        if !preceded_by_colons || (j >= 3 && view.is_ident(j - 3, "blaze")) {
                            return true;
                        }
                    } else if view.is_ident(j, "general")
                        && j >= 3
                        && view.colons(j - 2)
                        && view.is_ident(j - 3, "blaze")
                    {
                        return true;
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

/// Inclusive last token index covered by an outer attribute whose `]` is at `at - 1`.
fn annotated_end(view: &View<'_>, mut at: usize) -> usize {
    let len = view.len();
    // 1. Skip chained outer attributes `#[...]`.
    // Bounded: advances `at` strictly past each attribute.
    while at < len && view.punct(at, b'#') {
        if view.punct(at + 1, b'[') {
            if let Some(close) = view.closing(at + 1) {
                at = close + 1;
                continue;
            }
        }
        break;
    }
    // 2. Skip visibility, qualifiers, and loop labels (`'lbl:`).
    // Bounded: advances `at` monotonically.
    while at < len {
        if let Some(word) = view.ident(at) {
            match word {
                "pub" => {
                    at += 1;
                    if view.punct(at, b'(') {
                        if let Some(c) = view.closing(at) {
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
                    if view.kind(at) == Some(K::Lit) {
                        at += 1;
                    }
                    continue;
                }
                _ => break,
            }
        } else if view.kind(at) == Some(K::Life) && view.punct(at + 1, b':') && !view.colons(at + 1) {
            at += 2;
            continue;
        }
        break;
    }

    if at >= len {
        return len.saturating_sub(1);
    }
    if view.punct(at, b'{') {
        return view.closing(at).unwrap_or(len.saturating_sub(1));
    }

    let lead = view.ident(at);
    let is_block_item = matches!(
        lead,
        Some("fn" | "impl" | "trait" | "mod" | "struct" | "enum" | "union" | "for" | "while" | "loop" | "match" | "if")
    );
    let is_if = lead == Some("if");

    if is_block_item {
        let mut p = at + 1;
        let mut group = 0u32;
        // Bounded: advances `p` up to `len`.
        while p < len {
            if view.punct(p, b'(') || view.punct(p, b'[') {
                group = group.saturating_add(1);
            } else if view.punct(p, b')') || view.punct(p, b']') {
                group = group.saturating_sub(1);
            } else if group == 0 && view.punct(p, b';') {
                return p;
            } else if group == 0 && view.punct(p, b'{') {
                let mut end = view.closing(p).unwrap_or(len.saturating_sub(1));
                if is_if {
                    // Follow chained `else { .. }` / `else if .. { .. }`.
                    // Bounded: advances `end` strictly forward each turn.
                    while view.is_ident(end + 1, "else") {
                        let mut q = end + 2;
                        let mut g = 0u32;
                        let mut next_end = None;
                        while q < len {
                            if view.punct(q, b'(') || view.punct(q, b'[') {
                                g = g.saturating_add(1);
                            } else if view.punct(q, b')') || view.punct(q, b']') {
                                g = g.saturating_sub(1);
                            } else if g == 0 && view.punct(q, b'{') {
                                next_end = Some(view.closing(q).unwrap_or(len.saturating_sub(1)));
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

    // Statement, `use`, `type`, `const`/`static`, or struct field: scan to `;`, top-level `,`
    // (outside `<..>` generic arguments), or unmatched closing delimiter.
    let mut p = at;
    let mut depth = 0u32;
    let mut angles = 0u32;
    let mut saw_eq = false;
    // Bounded: advances `p` up to `len`.
    while p < len {
        if view.punct(p, b'(') || view.punct(p, b'[') || view.punct(p, b'{') {
            depth = depth.saturating_add(1);
        } else if view.punct(p, b')') || view.punct(p, b']') || view.punct(p, b'}') {
            if depth == 0 {
                return p.saturating_sub(1);
            }
            depth = depth.saturating_sub(1);
        } else if depth == 0 {
            if view.punct(p, b';') {
                return p;
            }
            if view.punct(p, b'=') && !view.pair(p, b'=', b'=') && !view.pair(p, b'=', b'>') {
                saw_eq = true;
            }
            if !saw_eq {
                if view.punct(p, b'<') {
                    angles = angles.saturating_add(1);
                } else if view.punct(p, b'>') && !(p > 0 && view.pair(p - 1, b'-', b'>')) && !(p > 0 && view.pair(p - 1, b'=', b'>')) {
                    angles = angles.saturating_sub(1);
                } else if view.punct(p, b',') && angles == 0 {
                    return p;
                }
            }
        }
        p += 1;
    }
    len.saturating_sub(1)
}

/// True when token `i` immediately follows a single `.` (not `..`), read in O(1) from `Tok::flags`.
#[inline]
pub(crate) fn is_method_at(view: &View<'_>, i: usize) -> bool {
    view.tok(i).is_some_and(|t| t.after_dot())
}

/// Walks backward across `ident::` segments ending at `i`, returning the first token index of the path.
pub(crate) fn path_start(view: &View<'_>, mut i: usize) -> usize {
    // Bounded: `i` strictly decreases by 3 each step.
    while i >= 3 && view.colons(i - 2) && view.ident(i - 3).is_some() {
        i -= 3;
    }
    i
}

/// Finds the matching `>` for `<` at `open`, tracking nested angle brackets and delimited groups.
pub(crate) fn matching_angle_close(view: &View<'_>, open: usize) -> Option<usize> {
    if !view.punct(open, b'<') {
        return None;
    }
    let len = view.len();
    let mut angles = 0u32;
    let mut j = open;
    // Bounded: advances `j` strictly forward up to `len`.
    while j < len {
        if view.punct(j, b'(') || view.punct(j, b'[') || view.punct(j, b'{') {
            j = view.closing(j)?;
        } else if view.punct(j, b'<') {
            angles = angles.saturating_add(1);
        } else if view.punct(j, b'>') {
            let arrow = j > 0 && (view.pair(j - 1, b'-', b'>') || view.pair(j - 1, b'=', b'>'));
            if !arrow {
                angles = angles.saturating_sub(1);
                if angles == 0 {
                    return Some(j);
                }
            }
        } else if view.punct(j, b';') {
            return None;
        }
        j += 1;
    }
    None
}

/// True when token `i` is the declared name after `struct`, `enum`, `union`, `trait`, `mod`, `fn`,
/// `type`, or an alias target after `as` (read in O(1) from `Tok::flags`).
#[inline]
pub(crate) fn is_decl_name(view: &View<'_>, i: usize) -> bool {
    let _ = W_AS;
    view.tok(i).is_some_and(|t| t.is_decl_name())
}
