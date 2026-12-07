//! Scope and attribute queries shared by token rules.
//!
//! No recursion, no heap allocation, `#![no_std]`, `#![forbid(unsafe_code)]`.

use crate::engine::K;
use crate::rules::View;
use crate::sequences::{W_ALLOW, W_EXPECT};

/// Fast O(1)-skipping check for whether token `target_idx` is suppressed by an active
/// `#![allow/expect(..)]` or `#[allow/expect(..)]` attribute naming `blaze::<lint_name>`,
/// `<lint_name>`, or `blaze::general`.
///
/// Costs 1 branch (`0 ns`) whenever `view.saw_allow_attr` is `false` (98%+ of units). When
/// `true`, jumps past every `{ ... }` block closing before `target_idx` in O(1) via
/// `view.closing`, inspecting only attributes on the direct ancestor chain.
#[inline]
pub(crate) fn is_locally_allowed(view: &View<'_, '_>, target_idx: usize, lint_name: &str) -> bool {
    if !view.saw_allow_attr {
        return false;
    }
    is_locally_allowed_slow(view, target_idx, lint_name)
}

#[cold]
fn is_locally_allowed_slow(view: &View<'_, '_>, target_idx: usize, lint_name: &str) -> bool {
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
                    if attr_allows_lint(view, open_at, close, lint_name) {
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

/// True when `view[open_bracket + 1 .. close_bracket]` contains `allow(..)` or `expect(..)` naming
/// `blaze::<lint_name>`, `<lint_name>`, or `blaze::general` (directly or inside `cfg_attr`).
fn attr_allows_lint(view: &View<'_, '_>, open_bracket: usize, close_bracket: usize, lint_name: &str) -> bool {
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
pub(crate) fn annotated_end(view: &View<'_, '_>, mut at: usize) -> usize {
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
pub(crate) fn is_method_at(view: &View<'_, '_>, i: usize) -> bool {
    view.tok(i).is_some_and(|t| t.after_dot())
}

/// Walks backward across `ident::` segments ending at `i`, returning the first token index of the path.
pub(crate) fn path_start(view: &View<'_, '_>, mut i: usize) -> usize {
    // Bounded: `i` strictly decreases by 3 each step.
    while i >= 3 && view.colons(i - 2) && view.ident(i - 3).is_some() {
        i -= 3;
    }
    i
}

/// Finds the matching `>` for `<` at `open`, tracking nested angle brackets and delimited groups.
pub(crate) fn matching_angle_close(view: &View<'_, '_>, open: usize) -> Option<usize> {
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
pub(crate) fn is_decl_name(view: &View<'_, '_>, i: usize) -> bool {
    view.tok(i).is_some_and(|t| t.is_decl_name())
}
