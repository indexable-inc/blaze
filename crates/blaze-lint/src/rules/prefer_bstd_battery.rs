//! `prefer-bstd-battery` (`blaze::prefer_bstd_battery`): warns by default on third-party
//! crates.io imports and qualified paths covered by Blaze's audited first-party `bstd::*`
//! batteries (canonical registry in `blaze_lint_defs::batteries::BATTERY_REPLACEMENTS`).
//!
//! Dispatched directly from `Pass::on_word` (`use`, `extern crate`, `mod`) and `Pass::walk`
//! (`::` qualified paths) in the single token pass with zero extra scans and zero heap
//! allocations per token:
//! - `use <ext>::...`, `use ::<ext>::...`, `use <ext>;`, `use <ext> as ...`
//! - `use { <ext>::..., ... };` / `use ::{ ... };` (top-level segments only; nested
//!   `use foo::{tar, hex};` are never flagged)
//! - `extern crate <ext>;` / `extern crate <ext> as ...;`
//! - Bare qualified paths `<ext>::Ident` (deduplicated per `(unit, external_crate)` via a stack
//!   `u128` bitset, suppressed when already flagged by `use`/`extern crate` or shadowed by a
//!   local `mod <name>` or non-battery `use ...::<name>`).
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::prefer_bstd_battery)]` / `#[expect(blaze::prefer_bstd_battery)]` /
//! `#![allow(blaze::prefer_bstd_battery)]`.

use core::iter::Peekable;

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, Tokens, tokenize};
use blaze_lint_defs::batteries::lookup_external_crate_index;
use blaze_surface::{Item, ItemKind};

use crate::engine::{K, cfg_test_end};
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{
    W_AS, W_CONST, W_CRATE, W_ENUM, W_EXTERN, W_FN, W_LET, W_MOD, W_SELF, W_STATIC, W_STRUCT,
    W_TRAIT, W_TYPE, W_UNION, W_USE,
};
use crate::{ChildHoles, Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::PreferBstdBattery,
    template: Template::PreferBstdBattery,
    name: "prefer-bstd-battery",
    lint: "prefer_bstd_battery",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "prefer-bstd-battery",
        message: "third-party crate can be replaced with an audited built-in `bstd` battery",
    }],
    check,
};

const LINT_NAME: &str = "prefer_bstd_battery";

/// Fused single-pass entry point called from `Pass::on_word` on `W_USE` when `!t.in_attr()
/// && !t.after_dot() && !t.after_colons()`.
pub(crate) fn check_use_at(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    use_idx: usize,
    in_test: bool,
    reported: &mut u128,
    bound: &mut u128,
) {
    let semi_end = find_use_end(view, use_idx + 1);
    let mut p = use_idx + 1;
    if view.colons(p) {
        p += 2;
    }
    if p >= semi_end {
        return;
    }

    // Top-level braced import: `use {serde_json::Value, base64::Engine};` / `use ::{ ... };`.
    if view.punct(p, b'{') {
        if let Some(close) = view.closing(p) {
            let limit = close.min(semi_end);
            let mut cur = p + 1;
            // Bounded: `cur` strictly advances to each top-level comma or `limit`.
            while cur < limit {
                let entry_end = next_top_level_comma(view, cur, limit);
                let head = if view.colons(cur) { cur + 2 } else { cur };
                if head < entry_end
                    && let Some(name) = view.ident(head)
                    && is_use_head_continuation(view, head + 1, entry_end)
                {
                    if let Some(idx) = lookup_external_crate_index(name) {
                        if !is_locally_allowed(view, use_idx, LINT_NAME)
                            && !is_locally_allowed(view, head, LINT_NAME)
                        {
                            sink.report_arg(view.span(head, head), idx as u32);
                        }
                        if !in_test {
                            let bit = 1u128 << idx;
                            *reported |= bit;
                            *bound |= bit;
                        }
                    } else if !in_test {
                        record_local_use_leaves(view, head, entry_end, bound);
                    }
                }
                cur = if entry_end < limit { entry_end + 1 } else { limit };
            }
        }
        return;
    }

    // Single-root import: `use <root>::...;`, `use <root>;`, `use <root> as ...;`.
    let Some(name) = view.ident(p) else { return };
    if !is_use_head_continuation(view, p + 1, semi_end) {
        return;
    }
    if let Some(idx) = lookup_external_crate_index(name) {
        if !is_locally_allowed(view, use_idx, LINT_NAME) {
            sink.report_arg(view.span(p, p), idx as u32);
        }
        if !in_test {
            let bit = 1u128 << idx;
            *reported |= bit;
            *bound |= bit;
        }
    } else if !in_test {
        record_local_use_leaves(view, p, semi_end, bound);
    }
}

/// Records battery bindings introduced by `use` at `use_idx` without emitting findings, used
/// during no-rule parent-unit walks (`RuleSet::only(&[])`) so child `Scope::battery_bound`
/// matches full-rule walks identically.
pub(crate) fn record_use_bound_at(view: &View<'_>, use_idx: usize, in_test: bool, bound: &mut u128) {
    if in_test {
        return;
    }
    let semi_end = find_use_end(view, use_idx + 1);
    let mut p = use_idx + 1;
    if view.colons(p) {
        p += 2;
    }
    if p >= semi_end {
        return;
    }
    if view.punct(p, b'{') {
        if let Some(close) = view.closing(p) {
            let limit = close.min(semi_end);
            let mut cur = p + 1;
            // Bounded: `cur` strictly advances to each top-level comma or `limit`.
            while cur < limit {
                let entry_end = next_top_level_comma(view, cur, limit);
                let head = if view.colons(cur) { cur + 2 } else { cur };
                if head < entry_end
                    && let Some(name) = view.ident(head)
                    && is_use_head_continuation(view, head + 1, entry_end)
                {
                    if let Some(idx) = lookup_external_crate_index(name) {
                        *bound |= 1u128 << idx;
                    } else {
                        record_local_use_leaves(view, head, entry_end, bound);
                    }
                }
                cur = if entry_end < limit { entry_end + 1 } else { limit };
            }
        }
        return;
    }
    let Some(name) = view.ident(p) else { return };
    if !is_use_head_continuation(view, p + 1, semi_end) {
        return;
    }
    if let Some(idx) = lookup_external_crate_index(name) {
        *bound |= 1u128 << idx;
    } else {
        record_local_use_leaves(view, p, semi_end, bound);
    }
}

/// Fused single-pass entry point called from `Pass::on_word` on `W_EXTERN` when `!t.in_attr()`.
pub(crate) fn check_extern_crate_at(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    extern_idx: usize,
    in_test: bool,
    reported: &mut u128,
    bound: &mut u128,
) {
    if !view.tok(extern_idx + 1).is_some_and(|t| t.word() == W_CRATE) {
        return;
    }
    let name_idx = extern_idx + 2;
    let Some(name) = view.ident(name_idx) else { return };
    let after = name_idx + 1;
    let is_as = view.tok(after).is_some_and(|t| t.word() == W_AS);
    if !(view.punct(after, b';') || is_as) {
        return;
    }
    if let Some(idx) = lookup_external_crate_index(name) {
        if !is_locally_allowed(view, extern_idx, LINT_NAME) {
            sink.report_arg(view.span(name_idx, name_idx), idx as u32);
        }
        if !in_test {
            let bit = 1u128 << idx;
            *reported |= bit;
            *bound |= bit;
        }
    }
    if is_as
        && !in_test
        && let Some(alias) = view.ident(after + 1)
        && let Some(idx) = lookup_external_crate_index(alias)
    {
        *bound |= 1u128 << idx;
    }
}

/// Records battery bindings introduced by `extern crate` at `extern_idx` without emitting
/// findings (mirrors [`check_extern_crate_at`] for no-rule parent walks).
pub(crate) fn record_extern_crate_bound_at(
    view: &View<'_>,
    extern_idx: usize,
    in_test: bool,
    bound: &mut u128,
) {
    if in_test || !view.tok(extern_idx + 1).is_some_and(|t| t.word() == W_CRATE) {
        return;
    }
    let name_idx = extern_idx + 2;
    let Some(name) = view.ident(name_idx) else { return };
    let after = name_idx + 1;
    let is_as = view.tok(after).is_some_and(|t| t.word() == W_AS);
    if !(view.punct(after, b';') || is_as) {
        return;
    }
    if let Some(idx) = lookup_external_crate_index(name) {
        *bound |= 1u128 << idx;
    }
    if is_as
        && let Some(alias) = view.ident(after + 1)
        && let Some(idx) = lookup_external_crate_index(alias)
    {
        *bound |= 1u128 << idx;
    }
}

/// Records `mod <name>` declarations in `bound` so local modules sharing a battery crate name
/// (e.g. `mod url;`, `mod tar { ... }`) never false-positive on subsequent `url::...` paths.
#[inline]
pub(crate) fn record_mod_at(view: &View<'_>, mod_idx: usize, in_test: bool, bound: &mut u128) {
    if in_test {
        return;
    }
    if let Some(name) = view.ident(mod_idx + 1)
        && let Some(idx) = lookup_external_crate_index(name)
    {
        *bound |= 1u128 << idx;
    }
}

/// Fused single-pass entry point called from `Pass::walk` on `<ident>::<Ident>` when `!in_use`,
/// `!prev.after_colons()`, `!prev.after_dot()`, and `!prev.in_attr()`.
#[inline]
pub(crate) fn check_qualified_at(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    crate_idx: usize,
    in_test: bool,
    reported: &mut u128,
    bound: u128,
) {
    let Some(ident) = view.ident(crate_idx) else { return };
    let Some(idx) = lookup_external_crate_index(ident) else { return };
    let bit = 1u128 << idx;
    if ((*reported | bound) & bit) != 0 {
        return;
    }
    if let Some(prev_idx) = crate_idx.checked_sub(1)
        && let Some(prev) = view.tok(prev_idx)
    {
        if prev.k == K::P(b'$') {
            return;
        }
        if prev.k == K::Ident && is_disallowed_prefix_word(prev.word()) {
            return;
        }
    }
    if is_locally_allowed(view, crate_idx, LINT_NAME) {
        return;
    }
    sink.report_arg(view.span(crate_idx, crate_idx), idx as u32);
    if !in_test {
        *reported |= bit;
    }
}

/// Standalone fallback pass (required by [`Module::check`]); mirrors the fused `Pass::walk`
/// dispatch identically.
pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut reported = 0u128;
    let mut bound = view.scope.battery_bound;
    let mut in_use = false;
    let mut i = 0;
    // Bounded: one turn per token.
    while i < len {
        let Some(tok) = view.tok(i) else { break };
        match tok.k {
            K::P(b';') => in_use = false,
            K::P(b':') if !in_use => {
                if i >= 1
                    && i + 2 < len
                    && view.colons(i)
                    && let Some(prev) = view.tok(i - 1)
                    && let Some(rhs) = view.tok(i + 2)
                    && prev.k == K::Ident
                    && rhs.k == K::Ident
                    && !prev.after_colons()
                    && !prev.after_dot()
                    && !prev.in_attr()
                {
                    check_qualified_at(view, sink, i - 1, false, &mut reported, bound);
                }
            }
            K::Ident if !tok.in_attr() => match tok.word() {
                W_USE if !tok.after_dot() && !tok.after_colons() => {
                    in_use = true;
                    check_use_at(view, sink, i, false, &mut reported, &mut bound);
                }
                W_EXTERN => {
                    check_extern_crate_at(view, sink, i, false, &mut reported, &mut bound);
                }
                W_MOD => {
                    record_mod_at(view, i, false, &mut bound);
                }
                _ => {}
            },
            _ => {}
        }
        i += 1;
    }
}

#[inline]
const fn is_disallowed_prefix_word(word: u16) -> bool {
    matches!(
        word,
        W_FN | W_STRUCT
            | W_ENUM
            | W_UNION
            | W_TRAIT
            | W_TYPE
            | W_MOD
            | W_CONST
            | W_STATIC
            | W_LET
            | W_EXTERN
            | W_CRATE
    )
}

#[inline]
fn is_use_head_continuation(view: &View<'_>, at: usize, limit: usize) -> bool {
    at >= limit
        || view.colons(at)
        || view.punct(at, b';')
        || view.punct(at, b',')
        || view.punct(at, b'}')
        || view.tok(at).is_some_and(|t| t.word() == W_AS)
}

/// Token index of the `;` ending a `use` statement starting after `use` (jumping over `{ ... }`
/// groups in O(1) via `view.closing`).
fn find_use_end(view: &View<'_>, mut i: usize) -> usize {
    let len = view.len();
    // Bounded: `i` strictly advances toward `len`.
    while i < len {
        if view.punct(i, b';') {
            return i;
        }
        if view.punct(i, b'{')
            && let Some(close) = view.closing(i)
        {
            i = close + 1;
            continue;
        }
        i += 1;
    }
    len
}

/// Token index of the next top-level `,` inside `cur..limit` (jumping over nested `{ ... }` in O(1)).
fn next_top_level_comma(view: &View<'_>, mut i: usize, limit: usize) -> usize {
    // Bounded: `i` strictly advances toward `limit`.
    while i < limit {
        if view.punct(i, b',') {
            return i;
        }
        if view.punct(i, b'{')
            && let Some(close) = view.closing(i)
        {
            i = (close + 1).min(limit);
            continue;
        }
        i += 1;
    }
    limit
}

/// Records any leaf identifier imported by a non-battery `use` subtree (`start..end`) whose name
/// matches a battery crate (e.g. `use bstd::url;`, `use bstd::url::{self, Url};`,
/// `use my_crate::{tar, hex};`, `use bstd::digest as blake3;`).
fn record_local_use_leaves(view: &View<'_>, start: usize, end: usize, bound: &mut u128) {
    let mut k = start;
    // Bounded: `k` strictly advances to `end`.
    while k < end {
        if let Some(name) = view.ident(k) {
            let word = view.tok(k).map_or(crate::sequences::NO_WORD, |t| t.word());
            if word == W_AS {
                // `... as alias` binds `alias` if it is an identifier.
                if k + 1 < end
                    && let Some(alias) = view.ident(k + 1)
                    && let Some(idx) = lookup_external_crate_index(alias)
                {
                    *bound |= 1u128 << idx;
                }
                k += 2;
                continue;
            }
            if word != W_SELF && word != W_CRATE && name != "super" {
                let next = k + 1;
                if view.colons(next) {
                    // `foo::{self, ...}` binds `foo` itself.
                    if next + 2 < end
                        && view.punct(next + 2, b'{')
                        && let Some(close) = view.closing(next + 2)
                        && group_has_bare_self(view, next + 3, close.min(end))
                        && let Some(idx) = lookup_external_crate_index(name)
                    {
                        *bound |= 1u128 << idx;
                    }
                } else if !view.tok(next).is_some_and(|t| t.word() == W_AS)
                    && (next >= end
                        || view.punct(next, b';')
                        || view.punct(next, b',')
                        || view.punct(next, b'}'))
                    && let Some(idx) = lookup_external_crate_index(name)
                {
                    *bound |= 1u128 << idx;
                }
            }
        }
        k += 1;
    }
}

/// True when `start..end` (the interior of `{ ... }`) contains a top-level bare `self` entry
/// (not `self as alias`).
fn group_has_bare_self(view: &View<'_>, mut i: usize, end: usize) -> bool {
    // Bounded: `i` strictly advances toward `end`.
    while i < end {
        let entry_end = next_top_level_comma(view, i, end);
        if view.tok(i).is_some_and(|t| t.word() == W_SELF)
            && !view.tok(i + 1).is_some_and(|t| t.word() == W_AS)
        {
            return true;
        }
        i = if entry_end < end { entry_end + 1 } else { end };
    }
    false
}

// ---- zero-alloc scope-fact scanners for item-grain linting ----------------------------------

/// Significant tokens of a slice (whitespace and comments skipped), yielding `(kind, start, text)`.
struct Sig<'t> {
    text: &'t str,
    pos: usize,
    tokens: Tokens<'t>,
}

impl<'t> Sig<'t> {
    fn new(text: &'t str) -> Sig<'t> {
        Sig { text, pos: 0, tokens: tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) }
    }
}

impl<'t> Iterator for Sig<'t> {
    type Item = (TokenKind, usize, &'t str);

    fn next(&mut self) -> Option<Self::Item> {
        // Bounded: advances through `self.tokens`.
        loop {
            let token = self.tokens.next()?;
            let start = self.pos;
            self.pos = start + token.len as usize;
            match token.kind {
                TokenKind::Whitespace
                | TokenKind::LineComment { .. }
                | TokenKind::BlockComment { .. } => continue,
                TokenKind::Eof => return None,
                kind => return Some((kind, start, self.text.get(start..self.pos).unwrap_or(""))),
            }
        }
    }
}

/// Skips one balanced bracketed group (`[...]`, `(...)`, `{...}`) whose opening token was just
/// consumed.
fn skip_balanced(sig: &mut Peekable<Sig<'_>>, open: TokenKind, close: TokenKind) {
    let mut depth = 1usize;
    // Bounded: consumes tokens until depth returns to 0 or EOF.
    while depth > 0 {
        let Some((kind, _, _)) = sig.next() else { break };
        if kind == open {
            depth += 1;
        } else if kind == close {
            depth -= 1;
        }
    }
}

/// Skips optional outer attributes (`#[...]`) and visibility (`pub`, `pub(...)`) at the start of
/// one outlined item slice. Returns `true` if any leading outer attribute is `#[cfg(test)]` /
/// `#[cfg(all(test, ..))]` (in which case the item's bindings must not leak to non-test siblings).
fn skip_item_prefix(text: &str, sig: &mut Peekable<Sig<'_>>) -> bool {
    let mut is_cfg_test = false;
    // Bounded: consumes outer attributes and optional `pub(...)` prefix.
    loop {
        match sig.peek().copied() {
            Some((TokenKind::Pound, start, _)) => {
                if cfg_test_end(&text[start..], false).is_some() {
                    is_cfg_test = true;
                }
                sig.next();
                if matches!(sig.peek(), Some(&(TokenKind::Bang, _, _))) {
                    sig.next();
                }
                if matches!(sig.peek(), Some(&(TokenKind::OpenBracket, _, _))) {
                    sig.next();
                    skip_balanced(sig, TokenKind::OpenBracket, TokenKind::CloseBracket);
                }
            }
            Some((TokenKind::Ident, _, "pub")) => {
                sig.next();
                if matches!(sig.peek(), Some(&(TokenKind::OpenParen, _, _))) {
                    sig.next();
                    skip_balanced(sig, TokenKind::OpenParen, TokenKind::CloseParen);
                }
            }
            _ => break,
        }
    }
    is_cfg_test
}

/// Non-recursive, zero-alloc scanner for the body of one `use ...;` statement starting
/// immediately after the `use` keyword. Consumes tokens up through `;` (or EOF).
fn scan_use_after_keyword(sig: &mut Peekable<Sig<'_>>) -> u128 {
    let mut bound = 0u128;
    // At brace depth `d` (`1..=16`), `group_owner[d - 1]` holds `Some(idx)` when `{` followed
    // `<ident>::` and `ident` is battery entry `idx` (so a bare `self` inside `{ ... }` binds it).
    let mut group_owner: [Option<u8>; 16] = [None; 16];
    let mut depth = 0usize;
    let mut top_braced = false;
    let mut at_root = true;
    let mut skip_to_depth1_sep = false;

    // Bounded: consumes at least one token per turn until `;` or EOF.
    while let Some((kind, _, word)) = sig.next() {
        if kind == TokenKind::Semi {
            break;
        }
        if skip_to_depth1_sep {
            match kind {
                TokenKind::OpenBrace => depth += 1,
                TokenKind::CloseBrace => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        skip_to_depth1_sep = false;
                    }
                }
                TokenKind::Comma if depth == 1 => {
                    skip_to_depth1_sep = false;
                    at_root = true;
                }
                _ => {}
            }
            continue;
        }
        if at_root {
            if kind == TokenKind::Colon {
                continue;
            }
            if kind == TokenKind::OpenBrace && depth == 0 {
                top_braced = true;
                depth = 1;
                group_owner[0] = None;
                continue;
            }
            at_root = false;
            if kind == TokenKind::Ident
                && let Some(idx) = lookup_external_crate_index(word)
                && matches!(
                    sig.peek(),
                    None | Some(&(
                        TokenKind::Colon
                            | TokenKind::Semi
                            | TokenKind::Comma
                            | TokenKind::CloseBrace,
                        _,
                        _,
                    )) | Some(&(TokenKind::Ident, _, "as"))
                )
            {
                bound |= 1u128 << idx;
                if top_braced && depth == 1 {
                    skip_to_depth1_sep = true;
                    continue;
                }
                // Single-root battery `use <ext>::...;`: consume through `;` and finish.
                // Bounded: consumes remaining tokens of this `use` statement.
                while let Some((k, _, _)) = sig.next() {
                    if k == TokenKind::Semi {
                        break;
                    }
                }
                break;
            }
            // Fall through for non-battery roots (e.g. `use bstd::url;`, `use my_crate;`).
        }
        match kind {
            TokenKind::OpenBrace => {
                if depth < group_owner.len() {
                    group_owner[depth] = None;
                }
                depth += 1;
            }
            TokenKind::CloseBrace => {
                depth = depth.saturating_sub(1);
            }
            TokenKind::Comma => {
                if top_braced && depth == 1 {
                    at_root = true;
                }
            }
            TokenKind::Ident => {
                if word == "as" {
                    if let Some(&(TokenKind::Ident, _, alias)) = sig.peek() {
                        sig.next();
                        if let Some(idx) = lookup_external_crate_index(alias) {
                            bound |= 1u128 << idx;
                        }
                    }
                } else if word == "self" {
                    if depth > 0
                        && depth <= group_owner.len()
                        && !matches!(
                            sig.peek(),
                            Some(&(TokenKind::Colon, _, _)) | Some(&(TokenKind::Ident, _, "as"))
                        )
                        && let Some(idx) = group_owner[depth - 1]
                    {
                        bound |= 1u128 << idx;
                    }
                } else if word != "crate" && word != "super" {
                    if matches!(sig.peek(), Some(&(TokenKind::Colon, _, _))) {
                        sig.next();
                        if matches!(sig.peek(), Some(&(TokenKind::Colon, _, _))) {
                            sig.next();
                            if matches!(sig.peek(), Some(&(TokenKind::OpenBrace, _, _))) {
                                sig.next();
                                if depth < group_owner.len() {
                                    group_owner[depth] =
                                        lookup_external_crate_index(word).map(|i| i as u8);
                                }
                                depth += 1;
                            }
                        }
                    } else if matches!(
                        sig.peek(),
                        None | Some(&(
                            TokenKind::Semi | TokenKind::Comma | TokenKind::CloseBrace,
                            _,
                            _,
                        ))
                    ) && let Some(idx) = lookup_external_crate_index(word)
                    {
                        bound |= 1u128 << idx;
                    }
                }
            }
            _ => {}
        }
    }
    bound
}

/// Scans `extern crate <name> [as <alias>];` starting immediately after `extern`.
fn scan_extern_crate_after_keyword(sig: &mut Peekable<Sig<'_>>) -> u128 {
    if !matches!(sig.peek(), Some(&(TokenKind::Ident, _, "crate"))) {
        return 0;
    }
    sig.next();
    let Some((TokenKind::Ident, _, name)) = sig.next() else { return 0 };
    let is_as = matches!(sig.peek(), Some(&(TokenKind::Ident, _, "as")));
    if !(matches!(sig.peek(), Some(&(TokenKind::Semi, _, _))) || is_as) {
        return 0;
    }
    let mut bound = 0u128;
    if let Some(idx) = lookup_external_crate_index(name) {
        bound |= 1u128 << idx;
    }
    if is_as {
        sig.next();
        if let Some((TokenKind::Ident, _, alias)) = sig.next()
            && let Some(idx) = lookup_external_crate_index(alias)
        {
            bound |= 1u128 << idx;
        }
    }
    bound
}

/// Scans one outlined `Use`, `Module` (signature slice only), or `ExternCrate` item slice for
/// non-test battery bindings.
fn scan_single_item_battery_bound(slice: &str, kind: ItemKind) -> u128 {
    let mut sig = Sig::new(slice).peekable();
    if skip_item_prefix(slice, &mut sig) {
        return 0;
    }
    match kind {
        ItemKind::Use => {
            if matches!(sig.next(), Some((TokenKind::Ident, _, "use"))) {
                scan_use_after_keyword(&mut sig)
            } else {
                0
            }
        }
        ItemKind::Module => {
            if matches!(sig.next(), Some((TokenKind::Ident, _, "mod")))
                && let Some((TokenKind::Ident, _, name)) = sig.next()
                && let Some(idx) = lookup_external_crate_index(name)
            {
                1u128 << idx
            } else {
                0
            }
        }
        ItemKind::ExternCrate => {
            if matches!(sig.next(), Some((TokenKind::Ident, _, "extern"))) {
                scan_extern_crate_after_keyword(&mut sig)
            } else {
                0
            }
        }
        _ => 0,
    }
}

/// Computes the `Scope::battery_bound` bitset for one module container (`unit == 0` for the file
/// root, or `unit == entry + 1` for an inline `mod` item) by scanning ONLY its direct child
/// `use`, `mod`, and `extern crate` items (zero body lexing, zero heap allocation).
pub fn module_battery_bound(items: &[Item], unit: usize, text: &str) -> u128 {
    let mut bound = 0u128;
    for (entry, _) in ChildHoles::of(items, unit) {
        let item = &items[entry];
        let kind = item.kind();
        if !matches!(kind, ItemKind::Use | ItemKind::Module | ItemKind::ExternCrate) {
            continue;
        }
        // For `mod foo { ... }`, scan only the signature (outer attrs + `pub mod foo`) without
        // lexing the module body. `item.signature` is item-relative (`checked_in_file`).
        let slice = match kind {
            ItemKind::Module => item.checked_in_file(item.signature).and_then(|r| r.get(text)),
            _ => text.get(item.range.start as usize..item.range.end as usize),
        };
        if let Some(slice) = slice {
            bound |= scan_single_item_battery_bound(slice, kind);
        }
    }
    bound
}

/// Computes the top-level (brace-depth-0) `Scope::battery_bound` bitset directly from file `text`
/// without requiring a prebuilt outline (zero heap allocation). Skips `#[cfg(test)]` items and
/// ignores `use`/`mod` declarations inside function/module/impl bodies.
pub fn top_level_battery_bound(text: &str) -> u128 {
    let mut bound = 0u128;
    let mut sig = Sig::new(text).peekable();
    let mut brace_depth = 0usize;
    let mut item_is_cfg_test = false;

    // Bounded: advances through every token of `text`.
    while let Some((kind, start, word)) = sig.next() {
        if brace_depth > 0 {
            match kind {
                TokenKind::OpenBrace => brace_depth += 1,
                TokenKind::CloseBrace => {
                    brace_depth -= 1;
                    if brace_depth == 0 {
                        item_is_cfg_test = false;
                    }
                }
                _ => {}
            }
            continue;
        }
        match kind {
            TokenKind::Pound => {
                if matches!(sig.peek(), Some(&(TokenKind::Bang, _, _))) {
                    if cfg_test_end(&text[start..], true).is_some() {
                        return 0;
                    }
                    sig.next();
                } else if cfg_test_end(&text[start..], false).is_some() {
                    item_is_cfg_test = true;
                }
                if matches!(sig.peek(), Some(&(TokenKind::OpenBracket, _, _))) {
                    sig.next();
                    skip_balanced(&mut sig, TokenKind::OpenBracket, TokenKind::CloseBracket);
                }
            }
            TokenKind::OpenBrace => {
                brace_depth += 1;
            }
            TokenKind::Semi => {
                item_is_cfg_test = false;
            }
            TokenKind::Ident => match word {
                "use" => {
                    let bits = scan_use_after_keyword(&mut sig);
                    if !item_is_cfg_test {
                        bound |= bits;
                    }
                    item_is_cfg_test = false;
                }
                "mod" => {
                    if let Some(&(TokenKind::Ident, _, name)) = sig.peek() {
                        sig.next();
                        if !item_is_cfg_test
                            && let Some(idx) = lookup_external_crate_index(name)
                        {
                            bound |= 1u128 << idx;
                        }
                    }
                }
                "extern" => {
                    if matches!(sig.peek(), Some(&(TokenKind::Ident, _, "crate"))) {
                        let bits = scan_extern_crate_after_keyword(&mut sig);
                        if !item_is_cfg_test {
                            bound |= bits;
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    bound
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, Rows, found, message, none};
    use crate::{
        Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint,
    };

    const R: Rule = Rule::PreferBstdBattery;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "prefer-bstd-battery");
        assert!(Rule::from_name("prefer-bstd-battery") == Some(R));
        assert!(R.lint() == Some("prefer_bstd_battery"));
        assert!(Rule::from_lint("prefer_bstd_battery") == Some(R));
        assert!(Template::PreferBstdBattery.rule() == R);
        assert!(!R.typed());

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::prefer_bstd_battery)]\nuse serde_json::Value;");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_use_extern_crate_grouped_and_qualified_paths() {
        assert!(
            found(R, "use serde_json::Value;", FILE) == [("prefer-bstd-battery", "serde_json")]
        );
        assert!(
            found(R, "pub use serde_json;", FILE) == [("prefer-bstd-battery", "serde_json")]
        );
        assert!(
            found(R, "use serde_json as sj;", FILE) == [("prefer-bstd-battery", "serde_json")]
        );
        assert!(
            found(R, "use ::flate2::read::GzDecoder;", FILE) == [("prefer-bstd-battery", "flate2")]
        );
        assert!(
            found(R, "extern crate blake3;", FILE) == [("prefer-bstd-battery", "blake3")]
        );
        assert!(
            found(R, "extern crate blake3 as b3;", FILE) == [("prefer-bstd-battery", "blake3")]
        );
        assert!(
            found(R, "use {base64::Engine, semver::Version};", FILE)
                == [("prefer-bstd-battery", "base64"), ("prefer-bstd-battery", "semver")]
        );
        assert!(
            found(R, "use ::{base64::Engine, bstd::json, my_crate::{tar, hex}};", FILE)
                == [("prefer-bstd-battery", "base64")]
        );
        assert!(
            found(R, "fn f(buf: &[u8]) { let _ = memchr::memchr(b'x', buf); }", FILE)
                == [("prefer-bstd-battery", "memchr")]
        );
        assert!(
            found(R, "fn f() -> toml::Table { todo!() }", FILE)
                == [("prefer-bstd-battery", "toml")]
        );
    }

    #[test]
    fn deduplicates_qualified_paths_and_formats_exact_message() {
        // `use` suppresses subsequent bare qualified paths for the same crate in the file.
        let with_use = "use serde_json::Value;\nfn f(s: &str) { let _ = serde_json::from_str::<Value>(s); let _ = serde_json::to_string(&1); }";
        assert!(found(R, with_use, FILE) == [("prefer-bstd-battery", "serde_json")]);

        // Multiple bare qualified paths emit at most once per (file, external_crate).
        let multi_qual = "fn f(b: &[u8]) { let _ = memchr::memchr(b'a', b); let _ = memchr::memrchr(b'b', b); }\nfn g(b: &[u8]) { let _ = memchr::memchr(b'c', b); }";
        assert!(found(R, multi_qual, FILE) == [("prefer-bstd-battery", "memchr")]);

        // Separate `use` sites each emit their own diagnostic.
        let multi_use = "use serde_json::Value;\nuse serde_json::Map;";
        assert!(
            found(R, multi_use, FILE)
                == [("prefer-bstd-battery", "serde_json"), ("prefer-bstd-battery", "serde_json")]
        );

        // Test-only import must NOT suppress production code below it.
        let test_then_prod = "#[cfg(test)]\nmod tests { use serde_json::Value; }\nfn prod(s: &str) { let _ = serde_json::from_str(s); }";
        assert!(found(R, test_then_prod, FILE) == [("prefer-bstd-battery", "serde_json")]);

        // Local `use bstd::url;` inside `fn a` does NOT suppress bare `url::Url` in sibling `fn b`.
        let scoped_local = "fn a() { use bstd::url; let _ = url::Url::parse(\"x\"); }\nfn b() { let _ = url::Url::parse(\"y\"); }";
        assert!(found(R, scoped_local, FILE) == [("prefer-bstd-battery", "url")]);

        // Exact diagnostic message format check.
        let alloc = blaze_own::testing::heap().alloc();
        let src = "use serde_json::Value;";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(
            msg.as_str().starts_with(
                "third-party crate `serde_json` can be replaced with audited built-in `bstd::json` (leaf `blaze_json`): "
            ),
            "msg: {}",
            msg.as_str()
        );
        assert!(
            msg.as_str().ends_with(" — drops crates.io supply-chain risk without leaving `std`"),
            "msg: {}",
            msg.as_str()
        );
    }

    #[test]
    fn false_positive_guards_allows_and_test_exemptions() {
        none(
            R,
            &[
                // First-party `bstd::*` and crate/self/super paths never trigger.
                "use bstd::json;",
                "use bstd::url; fn f() { let _ = url::Url::parse(\"https://example.com\"); }",
                "use bstd::url::{self, Url}; fn f() { let _ = url::Url::parse(\"https://example.com\"); }",
                "use bstd::digest as blake3; fn f() { let _ = blake3::blake3(b\"hi\"); }",
                "use crate::toml::parse;",
                "use self::hex::encode;",
                "use super::tar::Entry;",
                // Nested items inside a non-battery crate group never trigger.
                "use my_crate::{url, hex}; fn f() { let _ = url::parse(); let _ = hex::encode(); }",
                // Non-leading qualified paths never trigger.
                "fn f() { let _ = my_mod::url::parse(); let _ = bstd::tar::Archive::new(); let _ = crate::hex::encode(); let _ = self::toml::parse(); let _ = super::csv::parse(); }",
                // Local variables, functions, modules, method calls, turbofish never trigger.
                "let url = 1; let tar = 2;",
                "fn url() {} fn tar() {}",
                "mod tar {} mod url; fn f() { let _ = url::Url::parse(\"x\"); }",
                "fn f(x: X) { let _ = x.hex(); let _ = x.zip::<u8>(); let _ = zip::<u8, u8>(); }",
                // Macro metavariables never trigger.
                "macro_rules! m { ($url:ident) => { $url::parse() }; }",
                // Comments and string literals never trigger.
                "// use serde_json::Value;\n/* extern crate blake3; */\nfn f() { let _ = \"use serde_json::Value; memchr::memchr\"; }",
                // Test blocks and test functions are exempt.
                "#[cfg(test)]\nmod tests { use serde_json::Value; extern crate blake3; fn t() { let _ = memchr::memchr(b'x', b\"x\"); } }",
                "#[test]\nfn t() { let _ = memchr::memchr(b'x', b\"x\"); }",
                // Scoped allows & expects suppress cleanly.
                "#[allow(blaze::prefer_bstd_battery)]\nuse serde_json::Value;",
                "#[expect(blaze::prefer_bstd_battery, reason = \"wire interop\")]\nextern crate blake3;",
                "#![allow(blaze::prefer_bstd_battery)]\nuse serde_json::Value;\nfn f() { let _ = memchr::memchr(b'x', b\"x\"); }",
                "#[allow(blaze::prefer_bstd_battery)]\nfn f() { let _ = memchr::memchr(b'x', b\"x\"); }",
                // Allowing a `use` suppresses subsequent bare qualified paths for that crate.
                "#[allow(blaze::prefer_bstd_battery)]\nuse serde_json::Value;\nfn f(s: &str) { let _ = serde_json::from_str::<Value>(s); }",
            ],
        );

        // Test-file scope is exempt.
        assert!(
            found(
                R,
                "use serde_json::Value;\nfn f() { let _ = memchr::memchr(b'x', b\"x\"); }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );

        // Local allow on one statement does NOT suppress a later unallowed qualified path.
        let partial = "fn f(b: &[u8]) { #[allow(blaze::prefer_bstd_battery)] let _ = memchr::memchr(b'a', b); let _ = memchr::memrchr(b'b', b); }";
        assert!(found(R, partial, FILE) == [("prefer-bstd-battery", "memchr")]);
    }

    #[test]
    fn zero_false_positives_on_blaze_own_core_files() {
        for (name, src) in [
            ("blaze-lint/src/engine.rs", include_str!("../engine.rs")),
            ("blaze-lint/src/lib.rs", include_str!("../lib.rs")),
            ("blaze-lint/src/rules.rs", include_str!("../rules.rs")),
            ("blaze-lint/src/sequences.rs", include_str!("../sequences.rs")),
        ] {
            let hits = found(R, src, FILE);
            assert!(hits.is_empty(), "unexpected findings on {name}: {hits:?}");
        }
    }

    #[test]
    fn item_grain_scope_preserves_battery_bindings_and_keys() {
        use blaze_file_items::outline;
        use blaze_lint_defs::batteries::lookup_external_crate_index;
        use blaze_own::cap::Vec;
        use blaze_surface::{Edition, ItemKind};

        use crate::{Geometry, Units, lint_own_in, module_battery_bound, real_range, top_level_battery_bound};

        // Helper matching the production item-grain driver (`blaze-cli/src/lints.rs`):
        // parent scopes are propagated via `RuleSet::only(&[])`, module units enrich
        // `battery_bound` from their direct child `use`/`mod`/`extern crate` items, and every
        // item is linted independently via `lint_own_in`.
        fn lint_item_grain(src: &str) -> Rows<&str> {
            let alloc = blaze_own::testing::heap().alloc();
            let lines = outline(src, Edition::E2024, alloc);
            let items = lines.items();
            let units = Units::plan(items, src.len(), alloc).expect("plan");
            let none = RuleSet::only(&[]);
            let only = RuleSet::only(&[R]);
            let mut scopes = with alloc = alloc { Vec::from_elem(FILE, units.list.len()) };
            let mut out = Findings::new_in(alloc);
            let mut hits = Rows::new();
            for at in 0..units.list.len() {
                let mut scope = scopes[at];
                if scope.test == TestBits::NONE
                    && (at == 0
                        || items
                            .get(at - 1)
                            .is_some_and(|item| item.kind() == ItemKind::Module))
                {
                    let extra = module_battery_bound(items, at, src);
                    scope = scope.with_battery_bound(scope.battery_bound | extra);
                }
                let own = units.own(at, src, alloc).expect("own");
                let plan = units.list[at];
                let geom = Geometry {
                    base: plan.base,
                    len: plan.end - plan.base,
                    holes: units.holes_of(at),
                };
                if !units.children_of(at).is_empty() {
                    out.clear();
                    let walked = lint_own_in(&none, &own, scope, geom, None, alloc, &mut out)
                        .expect("parent scope walk");
                    for (&child, &given) in
                        units.children_of(at).iter().zip(walked.children.iter())
                    {
                        scopes[child as usize] = given;
                    }
                }
                out.clear();
                let _ = lint_own_in(&only, &own, scope, geom, None, alloc, &mut out)
                    .expect("item lint");
                for finding in out.list.iter() {
                    let range = real_range(geom.holes, finding.range).expect("finding range in source");
                    hits.push(range.of(&src[plan.base as usize..plan.end as usize]));
                }
            }
            with alloc = alloc { scopes.free() };
            hits
        }

        // 1. Regression for PR #3014 P2: `use bstd::url;` + item body calling `url::Url::parse`
        //    must produce 0 findings under item-grain linting.
        let with_bstd_url =
            "use bstd::url;\nfn f() { let _ = url::Url::parse(\"https://example.com\"); }\n";
        assert!(
            lint_item_grain(with_bstd_url).is_empty(),
            "unexpected findings with `use bstd::url;`: {:?}",
            lint_item_grain(with_bstd_url)
        );
        // `top_level_battery_bound` agrees with `module_battery_bound` at file root.
        let url_bit = 1u128 << lookup_external_crate_index("url").expect("url in registry");
        assert_eq!(top_level_battery_bound(with_bstd_url), url_bit);

        // 2. Without `use bstd::url;`, the exact same item body MUST emit 1 finding (`url`).
        let without_bstd_url =
            "fn f() { let _ = url::Url::parse(\"https://example.com\"); }\n";
        assert_eq!(lint_item_grain(without_bstd_url), ["url"]);
        assert_eq!(top_level_battery_bound(without_bstd_url), 0);

        // 3. Direct item-scope API check: same isolated function item checked with vs without
        //    `battery_bound` on `Scope`.
        let fn_item = "fn f() { let _ = url::Url::parse(\"https://example.com\"); }";
        assert!(found(R, fn_item, FILE.with_battery_bound(url_bit)).is_empty());
        assert_eq!(found(R, fn_item, FILE), [("prefer-bstd-battery", "url")]);

        // 4. Local `mod url;` / `mod url {}`, `use bstd::url::{self, Url};`, `use bstd::digest as blake3;`,
        //    and `#[allow(blaze::prefer_bstd_battery)] use serde_json::Value;` all suppress in sibling fns.
        for clean in [
            "mod url;\nfn f() { let _ = url::Url::parse(\"https://example.com\"); }\n",
            "pub mod url { pub struct Url; }\nfn f() { let _ = url::Url::parse(\"x\"); }\n",
            "use bstd::url::{self, Url};\nfn f() { let _ = url::Url::parse(\"x\"); }\n",
            "use bstd::digest as blake3;\nfn f() { let _ = blake3::blake3(b\"hi\"); }\n",
            "use my_crate::{url, hex};\nfn f() { let _ = url::parse(); let _ = hex::encode(); }\n",
            "#[allow(blaze::prefer_bstd_battery)]\nuse serde_json::Value;\nfn f(s: &str) { let _ = serde_json::from_str::<Value>(s); }\n",
            // Nested fn inside fn inherits local `use bstd::url;` via `hole()` even when parent
            // was walked with `RuleSet::only(&[])`.
            "fn outer() {\n    use bstd::url;\n    fn inner() { let _ = url::Url::parse(\"x\"); }\n}\n",
        ] {
            let hits = lint_item_grain(clean);
            assert!(hits.is_empty(), "expected 0 item-grain findings for:\n{clean}\ngot: {hits:?}");
        }

        // 5. Scoping isolation: inline `mod inner` bindings stay inside `inner`, `#[cfg(test)]`
        //    imports do NOT suppress production fns, and `fn a` local `use` does NOT suppress `fn b`.
        let mod_scoped = "\
            mod inner {\n\
                use bstd::toml;\n\
                fn g() { let _ = toml::parse(\"a = 1\"); }\n\
            }\n\
            fn h() { let _ = toml::parse(\"a = 1\"); }\n";
        assert_eq!(lint_item_grain(mod_scoped), ["toml"]);

        let cfg_test_use = "\
            #[cfg(test)]\n\
            use bstd::url;\n\
            fn prod() { let _ = url::Url::parse(\"x\"); }\n";
        assert_eq!(lint_item_grain(cfg_test_use), ["url"]);
        assert_eq!(top_level_battery_bound(cfg_test_use), 0);

        let fn_local = "\
            fn a() { use bstd::url; let _ = url::Url::parse(\"x\"); }\n\
            fn b() { let _ = url::Url::parse(\"y\"); }\n";
        assert_eq!(lint_item_grain(fn_local), ["url"]);
        assert_eq!(top_level_battery_bound(fn_local), 0);

        // 6. Rule 21 key-coverage check: changing `battery_bound` MUST change `Scope::key()`
        //    for both low bits (< 64) and high bits (>= 64), without perturbing `base_bits()`.
        let base_key = FILE.key();
        let url_scope = FILE.with_battery_bound(url_bit);
        let url_key = url_scope.key();
        assert_ne!(url_key, base_key);
        assert_eq!(url_key.base_bits(), base_key.base_bits());
        assert_eq!(url_key.battery_bound(), url_bit);

        let low_bit = 1u128 << 0;
        let high_bit = 1u128 << 80;
        assert_ne!(FILE.with_battery_bound(low_bit).key(), base_key);
        assert_ne!(FILE.with_battery_bound(high_bit).key(), base_key);
        assert_ne!(
            FILE.with_battery_bound(low_bit).key(),
            FILE.with_battery_bound(high_bit).key()
        );
        assert_eq!(FILE.with_battery_bound(high_bit).key().battery_bound(), high_bit);
    }
}
