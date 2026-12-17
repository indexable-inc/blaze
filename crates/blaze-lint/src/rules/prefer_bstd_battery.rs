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
use blaze_lint_defs::batteries::{BATTERY_REPLACEMENTS, lookup_external_crate_index};
use blaze_surface::{Item, ItemKind};

use crate::engine::K;
use crate::rules::lossy_io_in_digest::digest_name;
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{
    W_AS, W_CONST, W_CRATE, W_ENUM, W_EXTERN, W_FN, W_LET, W_MOD, W_SELF, W_STATIC, W_STRUCT,
    W_TRAIT, W_TYPE, W_UNION,
};
use crate::{ChildHoles, Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::PreferBstdBattery,
    template: Template::PreferBstdBattery,
    name: "prefer-bstd-battery",
    lint: "prefer_bstd_battery",
    version: 5,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "prefer-bstd-battery",
        message: "third-party crate can be replaced with an audited built-in `bstd` battery",
    }],
};

const LINT_NAME: &str = "prefer_bstd_battery";

// A bstd glob imports url, for example, but not serde_json (its replacement is json).
// The registry checks the bstd:: prefix and the 128-entry limit at compile time.
const BSTD_GLOB: u128 = {
    let mut mask = 0u128;
    let mut index = 0;
    while index < BATTERY_REPLACEMENTS.len() {
        let entry = BATTERY_REPLACEMENTS[index];
        let name = entry.external_crate.as_bytes();
        let path = entry.bstd_path.as_bytes();
        let prefix = "bstd::".len();
        if path.len() == prefix + name.len() {
            let mut i = 0;
            while i < name.len() && name[i] == path[prefix + i] {
                i += 1;
            }
            if i == name.len() {
                mask |= 1u128 << index;
            }
        }
        index += 1;
    }
    mask
};

/// Fused single-pass entry point called from `Pass::on_word` on `W_USE` when `!t.in_attr()
/// && !t.after_dot() && !t.after_colons()`.
pub(crate) fn check_use_at(
    view: &View<'_, '_>,
    sink: &mut Sink<'_, '_>,
    use_idx: usize,
    in_test: bool,
    reported: &mut u128,
    bound: &mut u128,
) {
    // Attributes apply to the entire use item. Resolve them once per group.
    let mut allowed = None;
    visit_use(view, use_idx, in_test, bound, |head, idx| {
        if !*allowed.get_or_insert_with(|| is_locally_allowed(view, use_idx, LINT_NAME)) {
            sink.report_arg(view.span(head, head), crate::low_u32(idx));
        }
        if !in_test {
            *reported |= 1u128 << idx;
        }
    });
}

/// No-rule parent walks need exactly the same bindings as emitting walks.
pub(crate) fn record_use_bound_at(view: &View<'_, '_>, use_idx: usize, in_test: bool, bound: &mut u128) {
    if !in_test {
        visit_use(view, use_idx, false, bound, |_, _| {});
    }
}

/// Anonymous groups merely wrap further roots. Once a root is named, its
/// entire subtree belongs to it, including all nested groups.
fn visit_use(
    view: &View<'_, '_>,
    use_idx: usize,
    in_test: bool,
    bound: &mut u128,
    mut report: impl FnMut(usize, usize),
) {
    let mut head = use_idx + 1;
    // A malformed `use local::{use local::{...}}` can hide another import
    // inside a group jumped by next_top_level_comma. Partition at real
    // keywords before walking leaves so no two imports rescan a subtree.
    let limit = (head..view.len())
        .find(|&i| view.punct(i, b';') || view.is_ident(i, "use"))
        .unwrap_or(view.len());
    while head < limit {
        if view.colons(head) {
            head += 2;
            if head >= limit {
                break;
            }
        }
        if view.punct(head, b'{') || view.punct(head, b'}') || view.punct(head, b',') {
            head += 1;
            continue;
        }
        let Some(name) = view.path_ident(head) else { break };
        if !is_use_head_continuation(view, head + 1, limit) {
            break;
        }
        let end = next_top_level_comma(view, head + 1, limit);
        if let Some(idx) = lookup_external_crate_index(name) {
            report(head, idx);
            if !in_test {
                *bound |= 1u128 << idx;
            }
        }
        if !in_test {
            record_local_use_leaves(view, head, end, bound);
        }
        head = end;
    }
}

/// Fused single-pass entry point called from `Pass::on_word` on `W_EXTERN` when `!t.in_attr()`.
pub(crate) fn check_extern_crate_at(
    view: &View<'_, '_>,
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
    let Some(name) = view.path_ident(name_idx) else { return };
    let after = name_idx + 1;
    let is_as = view.tok(after).is_some_and(|t| t.word() == W_AS);
    if !(view.punct(after, b';') || is_as) {
        return;
    }
    if let Some(idx) = lookup_external_crate_index(name) {
        if !is_locally_allowed(view, extern_idx, LINT_NAME) {
            sink.report_arg(view.span(name_idx, name_idx), crate::low_u32(idx));
        }
        if !in_test {
            let bit = 1u128 << idx;
            *reported |= bit;
            *bound |= bit;
        }
    }
    if is_as && !in_test {
        if let Some(idx) = view.path_ident(after + 1).and_then(lookup_external_crate_index) {
            *bound |= 1u128 << idx;
        }
    }
}

/// Records battery bindings introduced by `extern crate` at `extern_idx` without emitting
/// findings (mirrors [`check_extern_crate_at`] for no-rule parent walks).
pub(crate) fn record_extern_crate_bound_at(
    view: &View<'_, '_>,
    extern_idx: usize,
    in_test: bool,
    bound: &mut u128,
) {
    if in_test || !view.tok(extern_idx + 1).is_some_and(|t| t.word() == W_CRATE) {
        return;
    }
    let name_idx = extern_idx + 2;
    let Some(name) = view.path_ident(name_idx) else { return };
    let after = name_idx + 1;
    let is_as = view.tok(after).is_some_and(|t| t.word() == W_AS);
    if !(view.punct(after, b';') || is_as) {
        return;
    }
    if let Some(idx) = lookup_external_crate_index(name) {
        *bound |= 1u128 << idx;
    }
    if is_as {
        if let Some(idx) = view.path_ident(after + 1).and_then(lookup_external_crate_index) {
            *bound |= 1u128 << idx;
        }
    }
}

/// Records `mod <name>` declarations in `bound` so local modules sharing a battery crate name
/// (e.g. `mod url;`, `mod tar { ... }`) never false-positive on subsequent `url::...` paths.
#[inline]
pub(crate) fn record_mod_at(view: &View<'_, '_>, mod_idx: usize, in_test: bool, bound: &mut u128) {
    if in_test {
        return;
    }
    if let Some(idx) = view.path_ident(mod_idx + 1).and_then(lookup_external_crate_index) {
        *bound |= 1u128 << idx;
    }
}

/// Fused single-pass entry point called from `Pass::walk` on `<ident>::<Ident>` when `!in_use`,
/// `!prev.after_colons()`, `!prev.after_dot()`, and `!prev.in_attr()`.
#[inline]
pub(crate) fn check_qualified_at(
    view: &View<'_, '_>,
    sink: &mut Sink<'_, '_>,
    crate_idx: usize,
    in_test: bool,
    reported: &mut u128,
    bound: u128,
) {
    let Some(ident) = view.path_ident(crate_idx) else { return };
    let Some(idx) = lookup_external_crate_index(ident) else { return };
    let bit = 1u128 << idx;
    if ((*reported | bound) & bit) != 0 {
        return;
    }
    if let Some(prev) = crate_idx.checked_sub(1).and_then(|i| view.tok(i)) {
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
    sink.report_arg(view.span(crate_idx, crate_idx), crate::low_u32(idx));
    if !in_test {
        *reported |= bit;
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
fn is_use_head_continuation(view: &View<'_, '_>, at: usize, limit: usize) -> bool {
    at >= limit
        || view.colons(at)
        || view.punct(at, b',')
        || view.punct(at, b'}')
        || view.tok(at).is_some_and(|t| t.word() == W_AS)
}

/// Token index of the next top-level `,` inside `cur..limit` (jumping over nested `{ ... }` in O(1)).
fn next_top_level_comma(view: &View<'_, '_>, mut i: usize, limit: usize) -> usize {
    // Bounded: `i` strictly advances toward `limit`.
    while i < limit {
        if view.punct(i, b',') || view.punct(i, b'}') {
            return i;
        }
        if view.punct(i, b'{') {
            let Some(close) = view.closing(i) else { return i };
            i = (close + 1).min(limit);
        } else {
            i += 1;
        }
    }
    limit
}

/// Records any leaf identifier imported by a `use` subtree (`start..end`) whose name
/// matches a battery crate (e.g. `use bstd::url;`, `use bstd::url::{self, Url};`,
/// `use my_crate::{tar, hex};`, `use bstd::digest as blake3;`).
fn record_local_use_leaves(view: &View<'_, '_>, start: usize, end: usize, bound: &mut u128) {
    if view.path_ident(start) == Some("bstd") && view.colons(start + 1)
        && has_direct_entry(view, start + 3, end, |at| view.punct(at, b'*'))
    {
        *bound |= BSTD_GLOB;
    }
    let mut k = start;
    // Bounded: `k` strictly advances to `end`.
    while k < end {
        if let Some(name) = view.path_ident(k) {
            let word = view.tok(k).map_or(crate::sequences::NO_WORD, |t| t.word());
            if word == W_AS {
                // `... as alias` binds `alias` if it is an identifier.
                if k + 1 < end {
                    if let Some(idx) = view.path_ident(k + 1).and_then(lookup_external_crate_index) {
                        *bound |= 1u128 << idx;
                    }
                }
                k += 2;
                continue;
            }
            if word != W_SELF && word != W_CRATE && name != "super" {
                let Some(idx) = lookup_external_crate_index(name) else {
                    k += 1;
                    continue;
                };
                let next = k + 1;
                if view.colons(next) {
                    // `foo::{self, ...}` binds `foo` itself.
                    if next + 2 < end
                        && view.punct(next + 2, b'{')
                        && view.closing(next + 2).is_some_and(|close| {
                            has_direct_entry(view, next + 3, close.min(end), |at| {
                                view.tok(at).is_some_and(|t| t.word() == W_SELF)
                            })
                        })
                    {
                        *bound |= 1u128 << idx;
                    }
                } else if !view.tok(next).is_some_and(|t| t.word() == W_AS)
                    && (next >= end
                        || view.punct(next, b';')
                        || view.punct(next, b',')
                        || view.punct(next, b'}'))
                {
                    *bound |= 1u128 << idx;
                }
            }
        }
        k += 1;
    }
}

/// Anonymous braces preserve the parent path. Jump over named subtrees so
/// their `self` and glob entries bind only within their own parent.
fn has_direct_entry(view: &View<'_, '_>, mut i: usize, end: usize, matches: impl Fn(usize) -> bool) -> bool {
    while i < end {
        if view.punct(i, b'{') || view.punct(i, b'}') || view.punct(i, b',') {
            i += 1;
            continue;
        }
        let entry_end = next_top_level_comma(view, i, end);
        if entry_end == i + 1 && matches(i) {
            return true;
        }
        i = if entry_end < end { entry_end + 1 } else { end };
    }
    false
}

// ---- zero-alloc scope-fact scanners for item-grain linting ----------------------------------

/// Significant tokens of a slice (whitespace and comments skipped), yielding `(kind, start, text)`.
pub(crate) struct Sig<'t> {
    text: &'t str,
    pos: usize,
    tokens: Tokens<'t>,
}

impl<'t> Sig<'t> {
    pub(crate) fn new(text: &'t str) -> Sig<'t> {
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
            self.pos = start + crate::index(token.len);
            match token.kind {
                TokenKind::Whitespace
                | TokenKind::LineComment { .. }
                | TokenKind::BlockComment { .. } => continue,
                TokenKind::Eof => return None,
                TokenKind::RawIdent | TokenKind::ForcedKeywordIdent => {
                    let raw = self.text.get(start..self.pos)?;
                    // Mirror View::path_ident for both prefixed identifier forms.
                    return Some((TokenKind::RawIdent, start, raw.get(2..)?));
                }
                kind => return Some((kind, start, self.text.get(start..self.pos)?)),
            }
        }
    }
}

/// Skips one balanced bracketed group (`[...]`, `(...)`, `{...}`) whose opening token was just
/// consumed.
pub(crate) fn skip_balanced(sig: &mut Peekable<Sig<'_>>, open: TokenKind, close: TokenKind) {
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

/// Consume an attribute after its `#` or `#!`. As in Pass::test_attribute, only
/// a direct test predicate or a direct conjunct of all(...) requires a test build.
fn skip_test_attribute(sig: &mut Peekable<Sig<'_>>) -> bool {
    if sig.next_if(|t| t.0 == TokenKind::OpenBracket).is_none() {
        return false;
    }
    let mut test = false;
    if sig.next_if(|t| t.2 == "cfg").is_some()
        && sig.next_if(|t| t.0 == TokenKind::OpenParen).is_some()
    {
        if sig.next_if(|t| t.2 == "all").is_some() {
            sig.next_if(|t| t.0 == TokenKind::OpenParen);
        }
        while let Some((_, _, name)) = sig.next_if(|t| t.0 == TokenKind::Ident) {
            if name == "test" && matches!(sig.peek(), Some(&(TokenKind::Comma | TokenKind::CloseParen, _, _))) {
                test = true;
                break;
            }
            if sig.next_if(|t| t.0 == TokenKind::OpenParen).is_some() {
                skip_balanced(sig, TokenKind::OpenParen, TokenKind::CloseParen);
            } else if sig.next_if(|t| t.0 == TokenKind::Eq).is_some() {
                sig.next_if(|t| t.0 != TokenKind::CloseBracket);
            }
            if sig.next_if(|t| t.0 == TokenKind::Comma).is_none() {
                break;
            }
        }
    }
    skip_balanced(sig, TokenKind::OpenBracket, TokenKind::CloseBracket);
    test
}

/// Skips optional outer attributes (`#[...]`) and visibility (`pub`, `pub(...)`) at the start of
/// one outlined item slice. Returns `true` if any leading outer attribute is `#[cfg(test)]` /
/// `#[cfg(all(test, ..))]` (in which case the item's bindings must not leak to non-test siblings).
fn skip_item_prefix(sig: &mut Peekable<Sig<'_>>) -> bool {
    let mut is_cfg_test = false;
    // Bounded: consumes outer attributes and optional `pub(...)` prefix.
    loop {
        if sig.next_if(|t| t.0 == TokenKind::Pound).is_some() {
            sig.next_if(|t| t.0 == TokenKind::Bang);
            is_cfg_test |= skip_test_attribute(sig);
        } else if sig.next_if(|t| t.0 == TokenKind::Ident && t.2 == "pub").is_some() {
            if sig.next_if(|t| t.0 == TokenKind::OpenParen).is_some() {
                skip_balanced(sig, TokenKind::OpenParen, TokenKind::CloseParen);
            }
        } else {
            break;
        }
    }
    is_cfg_test
}

/// Per-module name facts carried to independently linted items, including incremental splits.
#[derive(Clone, Copy, Default)]
pub struct ModuleBindings {
    battery: u128,
    imports: ScopeImports,
}

/// Import facts shared by whole-unit scans and outlined module bindings. A
/// digest path matters even under an alias. Collection exemptions bind only
/// individual names, so an unrelated import from bstd cannot hide a std Vec.
#[derive(Clone, Copy, Default)]
pub(crate) struct ScopeImports {
    has_digest_context: bool,
    cap: u16,
    via_cap: u16,
    via_cap_glob: u16,
    other: u16,
    cap_glob: u16,
    other_glob: u16,
    parent: u16,
}

// The cap module of bstd reexports both families. A glob of just one leaf
// must not exempt constructors from the other family.
const OWN_TYPES: u16 = 0xff;
const HASH_TYPES: u16 = 0x7800;
const OWN_MODULE: u16 = 1 << 8;
const HASH_MODULE: u16 = 1 << 15;

pub(crate) fn cap_exports(bits: u16) -> u16 {
    let mut types = 0;
    if bits & OWN_MODULE != 0 {
        types |= OWN_TYPES;
    }
    if bits & HASH_MODULE != 0 {
        types |= HASH_TYPES;
    }
    types
}

pub(crate) fn parse_collection_bit(name: &str) -> u16 {
    match name {
        "Vec" => 1,
        "String" => 2,
        "Box" => 4,
        "VecDeque" => 8,
        "BTreeMap" => 16,
        "BTreeSet" => 32,
        "Rc" => 64,
        "Arc" => 128,
        "cap" => OWN_MODULE | HASH_MODULE,
        "HashMap" => 512,
        "HashSet" => 1024,
        "Map" => 2048,
        "Set" => 4096,
        "OrderMap" => 8192,
        "OrderSet" => 16384,
        _ => 0,
    }
}

impl ScopeImports {
    fn bind(&mut self, root: &str, module: &str, name: &str) {
        let bits = parse_collection_bit(name);
        match root {
            // Only the capability variants have inherent share(). An explicit
            // allocator-generic pointer import also shadows a cap glob.
            "blaze_own" | "bstd" | "blaze_hash" if module != "cap"
                && (matches!(name, "Rc" | "Arc") || bits & HASH_TYPES != 0) => self.other |= bits,
            "blaze_own" if name == "cap" => self.cap |= OWN_MODULE,
            "blaze_hash" if name == "cap" => self.cap |= HASH_MODULE,
            "blaze_own" | "bstd" => self.cap |= bits,
            "blaze_hash" => self.cap |= bits & (HASH_TYPES | parse_collection_bit("HashMap") | parse_collection_bit("HashSet")),
            "cap" => self.via_cap |= bits,
            "super" => self.parent |= bits,
            _ => self.other |= bits,
        }
    }

    fn parse_glob(&mut self, root: &str, module: &str) {
        let bits = match module {
            "blaze_own" => 0x3f | OWN_MODULE,
            "blaze_hash" => HASH_MODULE | parse_collection_bit("HashMap") | parse_collection_bit("HashSet"),
            "bstd" => parse_collection_bit("cap"),
            "cap" if root == "blaze_own" => OWN_TYPES,
            "cap" if root == "blaze_hash" => HASH_TYPES,
            "cap" => OWN_TYPES | HASH_TYPES,
            "map" if root == "bstd" => parse_collection_bit("BTreeMap") | parse_collection_bit("HashMap"),
            "set" if root == "bstd" => parse_collection_bit("BTreeSet") | parse_collection_bit("HashSet"),
            "blaze_2026_11" => parse_collection_bit("Vec") | parse_collection_bit("String") | parse_collection_bit("Box"),
            "vec" => parse_collection_bit("Vec"),
            "boxed" => parse_collection_bit("Box"),
            "string" => parse_collection_bit("String"),
            "mem" if root == "bstd" => parse_collection_bit("String"),
            "collections" => parse_collection_bit("VecDeque") | parse_collection_bit("BTreeMap")
                | parse_collection_bit("BTreeSet") | parse_collection_bit("HashMap") | parse_collection_bit("HashSet"),
            "sync" if matches!(root, "std" | "alloc") => parse_collection_bit("Arc"),
            "rc" if matches!(root, "std" | "alloc") => parse_collection_bit("Rc"),
            "super" => u16::MAX,
            _ => 0,
        };
        match root {
            "blaze_own" | "bstd" | "blaze_hash" => self.cap_glob |= bits,
            "cap" => self.via_cap_glob |= bits,
            "super" => self.parent |= bits,
            "std" | "alloc" => self.other_glob |= bits,
            _ => {}
        }
    }

    pub(crate) fn digest_context(self, outer: bool, module: bool) -> bool {
        // A named digest import is recorded directly. Only a super glob
        // brings an unnamed parent import across a module boundary.
        self.has_digest_context || (outer && (!module || self.parent == u16::MAX))
    }

    pub(crate) fn resolve(self, outer: u16, module: bool) -> u16 {
        let inherited = if module { outer & self.parent } else { outer };
        // Explicit imports in this scope take precedence over glob imports.
        let direct = (((inherited | self.cap_glob) & !self.other_glob) | self.cap) & !self.other;
        // Resolve `use cap::Vec` after all imports, even if `use bstd::cap` comes later.
        let mut exported = cap_exports(direct);
        // Explicit aliases (`use cap::Map as HashMap`) are not glob exports.
        if direct & HASH_MODULE != 0 {
            exported |= parse_collection_bit("HashMap") | parse_collection_bit("HashSet");
        }
        let via = self.via_cap | (self.via_cap_glob & !self.other_glob);
        (direct & !self.via_cap) | (via & exported & !self.other)
    }

    pub(crate) fn read_use(&mut self, body: &str) {
        scan_use_after_keyword(&mut Sig::new(body).peekable(), self);
    }

    pub(crate) fn read_extern(&mut self, body: &str) {
        scan_extern_crate_after_keyword(&mut Sig::new(body).peekable(), self);
    }
}

impl crate::Scope {
    /// A module sees its parent's collections only through an explicit super import.
    pub fn with_module_bindings(self, names: ModuleBindings, module: bool) -> Self {
        Self {
            battery_bound: self.battery_bound | names.battery,
            cap_types: names.imports.resolve(self.cap_types, module),
            has_digest_context: names.imports.digest_context(self.has_digest_context, module),
            ..self
        }
    }
}

fn scan_use_after_keyword(
    sig: &mut Peekable<Sig<'_>>,
    imports: &mut ScopeImports,
) -> u128 {
    let mut bound = 0u128;
    walk_use_after_keyword(sig, |event| {
        let name = match event {
            UseEvent::Ident(word) => {
                imports.has_digest_context |= digest_name(word);
                return;
            }
            UseEvent::Root(word) => word,
            UseEvent::Binding { root, module, name } => {
                imports.bind(root, module, name);
                name
            }
            UseEvent::Glob { root, module, direct } => {
                imports.parse_glob(root, module);
                if root == "bstd" && module == "bstd" && direct {
                    bound |= BSTD_GLOB;
                }
                return;
            }
        };
        if let Some(idx) = lookup_external_crate_index(name) {
            bound |= 1u128 << idx;
        }
    });
    bound
}

pub(crate) enum UseEvent<'t> {
    Ident(&'t str),
    Root(&'t str),
    Binding { root: &'t str, module: &'t str, name: &'t str },
    Glob { root: &'t str, module: &'t str, direct: bool },
}

/// Non-recursive, zero-alloc scanner for the body of one `use ...;` statement starting
/// immediately after the `use` keyword. Stop before a second import on malformed
/// input so the file scanner can still process its bindings.
pub(crate) fn walk_use_after_keyword<'t>(
    sig: &mut Peekable<Sig<'t>>,
    mut visit: impl FnMut(UseEvent<'t>),
) {
    let mut root = "";
    // The last path segment applies only to the current entry. Anonymous
    // braces inherit their parent without occupying a slot.
    let mut segment = None;
    let mut segments = 0usize;
    let mut parents = [(0usize, 0usize, ""); 64];
    let mut saved = 0;
    let mut overflow = None;
    let mut depth = 0usize;
    let mut root_depth = 0usize;
    let mut at_root = true;

    while let Some((kind, _, word)) = sig.next_if(|t| t.0 != TokenKind::Ident || t.2 != "use") {
        if kind == TokenKind::Semi {
            break;
        }
        if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) {
            visit(UseEvent::Ident(word));
        }
        if at_root {
            if kind == TokenKind::Colon {
                continue;
            }
            if kind == TokenKind::OpenBrace {
                depth += 1;
                root_depth = depth;
                continue;
            }
            at_root = false;
            root = word;
            segment = None;
            segments = 0;
            if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) && matches!(
                    sig.peek(),
                    None | Some(&(
                        TokenKind::Colon
                            | TokenKind::Semi
                            | TokenKind::Comma
                            | TokenKind::CloseBrace,
                        _,
                        _,
                    )) | Some(&(TokenKind::Ident, _, "as"))
                ) {
                visit(UseEvent::Root(word));
            }
        }
        if kind == TokenKind::OpenBrace {
            depth += 1;
            if let Some(name) = segment.take() {
                let total_named = (if saved > 0 { parents[saved - 1].1 } else { 0 }) + segments;
                if saved < parents.len() {
                    parents[saved] = (depth, total_named, name);
                    saved += 1;
                } else if overflow.is_none() {
                    // Never attribute an untracked group's self/glob to an
                    // outer module. Resume at the first untracked close.
                    overflow = Some(depth);
                }
                segments = 0;
            }
            continue;
        }
        if kind == TokenKind::CloseBrace {
            if overflow == Some(depth) {
                overflow = None;
            } else if saved > 0 && parents[saved - 1].0 == depth {
                saved -= 1;
            }
            depth = depth.saturating_sub(1);
            root_depth = root_depth.min(depth);
            segment = None;
            segments = 0;
            continue;
        }
        if kind == TokenKind::Comma {
            at_root = depth <= root_depth;
            segment = None;
            segments = 0;
            continue;
        }
        let parent = if overflow.is_none() && saved > 0 { parents[saved - 1].2 } else { "" };
        let module = segment.unwrap_or(parent);
        if kind == TokenKind::Star {
            let total_named = (if saved > 0 { parents[saved - 1].1 } else { 0 }) + segments;
            visit(UseEvent::Glob { root, module, direct: overflow.is_none() && total_named == 1 });
        } else if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) {
            if matches!(sig.peek(), Some(&(TokenKind::Colon, _, _))) {
                segment = Some(word);
                segments += 1;
            }
            if kind == TokenKind::Ident && word == "as" {
                if matches!(sig.peek(), Some(&(TokenKind::Ident, _, "use"))) {
                    break;
                }
                if let Some(&(TokenKind::Ident | TokenKind::RawIdent, _, alias)) = sig.peek() {
                    sig.next();
                    visit(UseEvent::Ident(alias));
                    visit(UseEvent::Binding { root, module, name: alias });
                }
            } else if word == "self" {
                if depth > 0
                    && !matches!(
                        sig.peek(),
                        Some(&(TokenKind::Colon, _, _)) | Some(&(TokenKind::Ident, _, "as"))
                    )
                {
                    visit(UseEvent::Binding { root, module, name: module });
                }
            } else if word != "crate" && word != "super" {
                if matches!(sig.peek(), Some(&(TokenKind::Colon, _, _))) {
                    sig.next();
                    if matches!(sig.peek(), Some(&(TokenKind::Colon, _, _))) {
                        sig.next();
                    }
                } else if matches!(
                    sig.peek(),
                    None | Some(&(
                        TokenKind::Semi | TokenKind::Comma | TokenKind::CloseBrace,
                        _,
                        _,
                    ))
                ) {
                    visit(UseEvent::Binding { root, module, name: word });
                }
            }
        }
    }
}

/// Scans `extern crate <name> [as <alias>];` starting immediately after `extern`.
fn scan_extern_crate_after_keyword(sig: &mut Peekable<Sig<'_>>, imports: &mut ScopeImports) -> u128 {
    if !matches!(sig.peek(), Some(&(TokenKind::Ident, _, "crate"))) {
        return 0;
    }
    sig.next();
    let Some((TokenKind::Ident | TokenKind::RawIdent, _, name)) = sig.next() else { return 0 };
    let is_as = matches!(sig.peek(), Some(&(TokenKind::Ident, _, "as")));
    if !(matches!(sig.peek(), Some(&(TokenKind::Semi, _, _))) || is_as) {
        return 0;
    }
    imports.has_digest_context |= digest_name(name);
    let mut bound = 0u128;
    if let Some(idx) = lookup_external_crate_index(name) {
        bound |= 1u128 << idx;
    }
    if is_as {
        sig.next();
        if let Some((TokenKind::Ident | TokenKind::RawIdent, _, alias)) = sig.next() {
            imports.has_digest_context |= digest_name(alias);
            if let Some(idx) = lookup_external_crate_index(alias) {
                bound |= 1u128 << idx;
            }
        }
    }
    bound
}

impl ModuleBindings {
    /// Only the prefix of a non-import is read, including for text-only unit plans.
    fn add_item(&mut self, slice: &str) {
        let mut sig = Sig::new(slice).peekable();
        if skip_item_prefix(&mut sig) {
            return;
        }
        let Some((TokenKind::Ident, _, word)) = sig.next() else { return };
        if word == "use" {
            self.battery |= scan_use_after_keyword(&mut sig, &mut self.imports);
        } else if word == "mod" {
            if let Some((TokenKind::Ident | TokenKind::RawIdent, _, name)) = sig.next() {
                if let Some(idx) = lookup_external_crate_index(name) {
                    self.battery |= 1u128 << idx;
                }
            }
        } else if word == "extern" {
            self.battery |= scan_extern_crate_after_keyword(&mut sig, &mut self.imports);
        }
    }

    /// A text plan lacks item kinds, but still supplies the direct children as ranges.
    pub(crate) fn text_scope(unit: crate::Unit<'_>, root: bool) -> Result<crate::Scope, crate::LintError> {
        if !root {
            let mut sig = Sig::new(unit.text).peekable();
            if skip_item_prefix(&mut sig) || !matches!(sig.next(), Some((TokenKind::Ident, _, "mod"))) {
                return Ok(unit.scope);
            }
        }
        let mut names = Self::default();
        for (index, &hole) in unit.holes.iter().enumerate() {
            let slice = unit.text.get(crate::index(hole.start)..crate::index(hole.end))
                .ok_or(crate::LintError::BadHole { index, hole })?;
            names.add_item(slice);
        }
        Ok(unit.scope.with_module_bindings(names, !root))
    }
}

/// Computes import bindings for one module container (`unit == 0` for the file
/// root, or `unit == entry + 1` for an inline `mod` item) by scanning ONLY its direct child
/// `use`, `mod`, and `extern crate` items (zero body lexing, zero heap allocation).
pub fn module_bindings(items: &[Item], unit: usize, text: &str) -> ModuleBindings {
    let mut bound = ModuleBindings::default();
    for (entry, _) in ChildHoles::of(items, unit) {
        let Some(item) = items.get(entry) else { break };
        let kind = item.kind();
        if !matches!(kind, ItemKind::Use | ItemKind::Module | ItemKind::ExternCrate) {
            continue;
        }
        // For `mod foo { ... }`, scan only the signature (outer attrs + `pub mod foo`) without
        // lexing the module body. `item.signature` is item-relative (`checked_in_file`).
        let slice = if kind == ItemKind::Module {
            item.checked_in_file(item.signature).and_then(|r| r.get(text))
        } else {
            text.get(crate::index(item.range.start)..crate::index(item.range.end))
        };
        if let Some(slice) = slice {
            bound.add_item(slice);
        }
    }
    bound
}

/// Names bound by a ZIR module's direct declarations. Unit zero is the file root.
pub fn module_bindings_zir(view: blaze_zir::ZirView<'_>, unit: usize) -> ModuleBindings {
    use blaze_zir::ItemKind as ZirKind;

    let tree = view.item_bp_tree();
    let mut child = match unit.checked_sub(1) {
        None => (!tree.is_empty()).then_some(0),
        Some(item) => u32::try_from(item).ok().and_then(|item| tree.first_child(item)),
    };
    let mut bound = ModuleBindings::default();
    while let Some(item) = child {
        child = tree.next_sibling(item);
        let item = crate::index(item);
        let Some(&kind) = view.item_kind.get(item) else { break };
        let tokens = match ZirKind::from_byte(kind) {
            Some(ZirKind::Use | ZirKind::ExternCrate) => view.item_tokens.get(item),
            Some(ZirKind::Mod) => view.item_sig_tokens.get(item),
            None | Some(
                ZirKind::Fn | ZirKind::Struct | ZirKind::Enum | ZirKind::Union | ZirKind::Trait
                | ZirKind::Impl | ZirKind::Const | ZirKind::Static | ZirKind::Type | ZirKind::MacroDef
                | ZirKind::MacroCall | ZirKind::ExternBlock | ZirKind::Variant | ZirKind::Field
                | ZirKind::MacroRules | ZirKind::TraitAlias | ZirKind::Machine
            ) => continue,
        };
        let Some(tokens) = tokens else { continue };
        let Some(last) = tokens.end.checked_sub(1).and_then(|end| view.token_ranges.get(crate::index(end))) else {
            continue;
        };
        let Some(&start) = view.item_file_starts.get(item) else { break };
        if let Some(text) = view.strings.get(crate::index(start)..crate::index(last.end)).and_then(|bytes| core::str::from_utf8(bytes).ok()) {
            bound.add_item(text);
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

    let mut item_is_cfg_test = false;

    // Bounded: advances through every token of `text`.
    while let Some((kind, _, word)) = sig.next() {
        if kind == TokenKind::Pound {
            if matches!(sig.peek(), Some(&(TokenKind::Bang, _, _))) {
                sig.next();
                if skip_test_attribute(&mut sig) {
                    return 0;
                }
            } else {
                item_is_cfg_test |= skip_test_attribute(&mut sig);
            }
        } else if kind == TokenKind::OpenBrace {
            skip_balanced(&mut sig, kind, TokenKind::CloseBrace);
            item_is_cfg_test = false;
        } else if kind == TokenKind::OpenParen {
            skip_balanced(&mut sig, kind, TokenKind::CloseParen);
        } else if kind == TokenKind::OpenBracket {
            skip_balanced(&mut sig, kind, TokenKind::CloseBracket);
        } else if kind == TokenKind::Semi {
            item_is_cfg_test = false;
        } else if kind == TokenKind::Ident {
            match word {
                "use" if !matches!(sig.peek(), Some(&(TokenKind::Lt, _, _))) => {
                    let bits = scan_use_after_keyword(&mut sig, &mut ScopeImports::default());
                    if !item_is_cfg_test {
                        bound |= bits;
                    }
                    item_is_cfg_test = false;
                }
                "mod" => {
                    if let Some(&(TokenKind::Ident | TokenKind::RawIdent, _, name)) = sig.peek() {
                        sig.next();
                        if !item_is_cfg_test {
                            if let Some(idx) = lookup_external_crate_index(name) {
                                bound |= 1u128 << idx;
                            }
                        }
                    }
                }
                "extern" => {
                    if matches!(sig.peek(), Some(&(TokenKind::Ident, _, "crate"))) {
                        let bits = scan_extern_crate_after_keyword(&mut sig, &mut ScopeImports::default());
                        if !item_is_cfg_test {
                            bound |= bits;
                        }
                    }
                }
                _ => {}
            }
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
    fn malformed_imports_stop_at_the_next_keyword_even_inside_groups() {
        let expected = super::top_level_battery_bound("use serde_json;");
        assert_eq!(super::top_level_battery_bound("use local::Thing use serde_json::Value;"), expected);
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut src = blaze_own::cap::String::new();
            for _ in 0..2048 {
                src.push_str("use local::{");
            }
            src.push_str("use serde_json::Value;");
            for _ in 0..2048 {
                src.push('}');
            }
            assert_eq!(found(R, src.as_str(), FILE), [("prefer-bstd-battery", "serde_json")]);
            assert_eq!(super::top_level_battery_bound(src.as_str()), expected);
            src.free();
        }
    }

    #[test]
    fn absolute_pipe_targets_bypass_shadows_in_reflected_code() {
        let src = "use bstd::url; #[blaze::reflect] struct S; \
            comptime fn f() -> type { x.match { _ => x |> url::parse } |> ::r#url::parse }";
        assert_eq!(found(R, src, FILE.in_blaze_edition()), [("prefer-bstd-battery", "r#url")]);
    }

    #[test]
    fn nested_roots_raw_names_and_aliases_agree_across_walks() {
        let source = "use {{r#serde_json as url}, {base64::Engine}}; fn f() { url::parse(); }";
        assert_eq!(found(R, source, FILE), [
            ("prefer-bstd-battery", "r#serde_json"),
            ("prefer-bstd-battery", "base64"),
        ]);
        assert_eq!(
            super::top_level_battery_bound(source),
            super::top_level_battery_bound("use serde_json; use base64; mod url;"),
        );
        assert_eq!(super::top_level_battery_bound("tokens!(use serde_json;); tokens![mod url;];"), 0);
        assert_eq!(
            super::top_level_battery_bound("use local::{x as r#use, url, k#hex};"),
            super::top_level_battery_bound("mod url; mod hex;"),
        );
        let deep = "use a::{b::{c::{d::{e::{f::{g::{h::{i::{j::{k::{l::{m::{n::{o::{p::{url::{self}}}}}}}}}}}}}}}}};";
        assert_eq!(super::top_level_battery_bound(deep), super::top_level_battery_bound("mod url;"));
        let sibling = "use a::{b::{c::{d::{e::{f::{g::{h::{i::{j::{k::{l::{m::{n::{o::{p::{url::{x::{y}, self}}}}}}}}}}}}}}}}};";
        assert_eq!(super::top_level_battery_bound(sibling), super::top_level_battery_bound("mod url;"));
    }

    #[test]
    fn anonymous_groups_preserve_the_owner_of_self_and_globs() {
        for (source, local) in [
            ("use bstd::url::{{self}, Url}; fn f() { url::parse(); }", true),
            ("use bstd::{{*}}; fn f() { url::parse(); }", true),
            ("use bstd::url::{{self as u}}; fn f() { url::parse(); }", false),
            ("use bstd::{{json::{*}}}; fn f() { url::parse(); }", false),
            ("use bstd::other::bstd::*; fn f() { url::parse(); }", false),
            ("use bstd::other::bstd::{*}; fn f() { url::parse(); }", false),
        ] {
            assert_eq!(found(R, source, FILE).is_empty(), local, "{source}");
            let url = super::top_level_battery_bound("mod url;");
            assert_eq!(super::top_level_battery_bound(source) & url != 0, local, "{source}");
        }
    }

    #[test]
    fn deep_sibling_glob_restores_its_named_parent() {
        let url = super::top_level_battery_bound("mod url;");
        for (source, local) in [
            ("use bstd::{{{{{{{{{{{{{{{{{{json, *}}}}}}}}}}}}}}}}}}; fn f() { url::parse(); }", true),
            ("use bstd::{{{{{{{{{{{{{{{{{{json::{Value}, *}}}}}}}}}}}}}}}}}}; fn f() { url::parse(); }", true),
            ("use bstd::json::{{{{{{{{{{{{{{{{{{a::{b}, *}}}}}}}}}}}}}}}}}}; fn f() { url::parse(); }", false),
        ] {
            assert_eq!(found(R, source, FILE).is_empty(), local, "{source}");
            assert_eq!(super::top_level_battery_bound(source) & url != 0, local, "{source}");
        }
    }

    #[test]
    fn anonymous_wrappers_and_named_siblings_restore_the_same_owner() {
        let source = concat!(
            "use a::{b::{c::{d::{e::{f::{g::{h::{i::{j::{",
            "k::{l::{m::{n::{o::{p::{q::{r::{s::{url::{",
            "{{{{{{{{{{{{{{{{{{{{{{{{",
            "one::{A}, two::{B}, three::{C}, four::{D}, self",
            "}}}}}}}}}}}}}}}}}}}}}}}}",
            "}}}}}}}}}}}}}}}}}}}}; fn f() { url::parse(); }",
        );
        assert!(found(R, source, FILE).is_empty());
        assert_eq!(super::top_level_battery_bound(source), super::top_level_battery_bound("mod url;"));
    }

    #[test]
    fn absolute_paths_bypass_local_shadows() {
        assert_eq!(found(R, "use bstd::url; fn f(){ ::url::Url::parse(s); }", FILE),
            [("prefer-bstd-battery", "url")]);
        assert_eq!(found(R, "fn f(){ return ::r#url::r#Url::parse(s); }", FILE),
            [("prefer-bstd-battery", "r#url")]);
    }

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
        let Some(battery) = blaze_lint_defs::batteries::lookup_external_crate("serde_json") else {
            panic!("serde_json missing from registry");
        };
        assert!(msg.as_str().ends_with(battery.note), "msg: {}", msg.as_str());
    }

    #[test]
    fn false_positive_guards_allows_and_test_exemptions() {
        let glob = "use bstd::*; fn f() { url::Url::parse(s); serde_json::to_string(x); }";
        assert_eq!(found(R, glob, FILE), [("prefer-bstd-battery", "serde_json")]);
        none(
            R,
            &[
                // First-party `bstd::*` and crate/self/super paths never trigger.
                "use bstd::json;",
                "use bstd::{cap::Vec, *}; fn f() { url::Url::parse(s); }",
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
    fn digest_names_survive_battery_and_alias_handling() {
        for source in [
            "use serde_json::{Value, Hasher as H};",
            "use {serde_json::Value, keys::{ContentId as Id}};",
            "use keys::Writer as KeyWriter;",
            "extern crate blake3 as fast;",
            "#[cfg(all(unix, not(test)))] use keys::ContentId;",
            "#[cfg(any(unix, test))] extern crate blake3;",
        ] {
            let mut names = super::ModuleBindings::default();
            names.add_item(source);
            assert!(FILE.with_module_bindings(names, false).has_digest_context, "{source}");
        }
        for source in [
            "use keys::Writer /* Hasher */;",
            "#[cfg(test)] use keys::ContentId;",
            "#[cfg (all(feature = \"local\", /* test-only */ test))] extern crate blake3;",
            "mod digest;",
        ] {
            let mut names = super::ModuleBindings::default();
            names.add_item(source);
            assert!(!FILE.with_module_bindings(names, false).has_digest_context, "{source}");
        }
    }

    #[test]
    fn capability_imports_resolve_per_name_after_grouped_and_glob_imports() {
        none(Rule::AmbientHeap, &[
            "use cap::Vec; use bstd::cap; fn f() { Vec::new(); }",
            "use blaze_own::cap; use cap::*; fn f() { Vec::new(); String::new(); }",
            "use bstd::*; fn f() { cap::Vec::new(); }",
            "use bstd::cap::*; fn f() using alloc: Alloc<'_> { Arc::new(1); Rc::new(2); }",
            "use bstd::cap::{Map as HashMap, Set as HashSet}; fn f() { HashMap::new(); HashSet::new(); }",
        ]);
        for (src, constructor) in [
            ("use bstd::cap; use cap::*; use std::vec::Vec; fn f() { Vec::new(); }", "Vec::new"),
            ("use other::cap; use cap::Vec; fn f() { Vec::new(); }", "Vec::new"),
            ("use bstd::*; fn f() { Vec::new(); }", "Vec::new"),
            ("use bstd::sync::*; fn f() { Arc::new(1); }", "Arc::new"),
            ("use bstd::cap::*; fn f() { HashMap::new(); }", "HashMap::new"),
            ("use bstd::cap::*; fn f() { HashSet::new(); }", "HashSet::new"),
        ] {
            let hits = found(Rule::AmbientHeap, src, FILE);
            assert_eq!(hits.len(), 1, "{src}");
            assert_eq!(hits[0].1, constructor);
        }
        let mut imports = super::ScopeImports::default();
        imports.read_use("bstd::cap::*;");
        imports.read_use("blaze_own::Rc;");
        imports.read_use("bstd::boxed::Arc;");
        assert_eq!(imports.resolve(0, false) & (super::parse_collection_bit("Rc") | super::parse_collection_bit("Arc")), 0);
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
        use blaze_lint_defs::batteries::lookup_external_crate_index;
        use blaze_own::cap::Vec;
        use blaze_zir::ItemKind;

        use crate::{Geometry, Units, lint_own_in, module_bindings_zir, real_range, tests::parsed_zir, top_level_battery_bound};

        // Helper matching the production item-grain driver (`blaze-cli/src/lints.rs`):
        // parent scopes are propagated via `RuleSet::only(&[])`, module units enrich
        // `battery_bound` from their direct child `use`/`mod`/`extern crate` items, and every
        // item is linted independently via `lint_own_in`.
        fn lint_item_grain(src: &str) -> Rows<&str> {
            let alloc = blaze_own::testing::heap().alloc();
            let zir = parsed_zir(src, alloc);
            let view = zir.view();
            let units = match Units::plan_zir(view, alloc) {
                Ok(units) => units,
                Err(err) => panic!("plan: {err:?}"),
            };
            let none = RuleSet::only(&[]);
            let only = RuleSet::only(&[R]);
            let mut scopes = with alloc = alloc { Vec::from_elem(FILE, units.list.len()) };
            let mut out = Findings::new_in(alloc);
            let mut hits = Rows::new();
            for at in 0..units.list.len() {
                let mut scope = scopes[at];
                if scope.test == TestBits::NONE
                    && (at == 0
                        || view.item_kind
                            .get(at - 1)
                            .is_some_and(|&kind| kind == ItemKind::Mod.byte()))
                {
                    let extra = module_bindings_zir(view, at);
                    scope = scope.with_module_bindings(extra, at != 0);
                }
                let own = match units.own(at, src, alloc) {
                    Ok(own) => own,
                    Err(err) => panic!("own unit {at}: {err:?}"),
                };
                let plan = units.list[at];
                let geom = Geometry {
                    base: plan.base,
                    len: plan.end - plan.base,
                    holes: units.holes_of(at),
                };
                if !units.children_of(at).is_empty() {
                    out.clear();
                    let walked = match lint_own_in(&none, &own, scope, geom, None, alloc, &mut out) {
                        Ok(walked) => walked,
                        Err(err) => panic!("parent scope walk at unit {at}: {err:?}"),
                    };
                    for (&child, &given) in
                        units.children_of(at).iter().zip(walked.children.iter())
                    {
                        scopes[crate::index(child)] = given;
                    }
                }
                out.clear();
                if let Err(err) = lint_own_in(&only, &own, scope, geom, None, alloc, &mut out) {
                    panic!("item lint at unit {at}: {err:?}");
                }
                for finding in out.list.iter() {
                    let Some(range) = real_range(geom.holes, finding.range) else {
                        panic!("finding range outside source at unit {at}");
                    };
                    hits.push(range.of(&src[crate::index(plan.base)..crate::index(plan.end)]));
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
        // `top_level_battery_bound` agrees with `module_bindings` at file root.
        let Some(url_index) = lookup_external_crate_index("url") else {
            panic!("url missing from registry");
        };
        let url_bit = 1u128 << url_index;
        assert_eq!(top_level_battery_bound(with_bstd_url), url_bit);

        // 2. Without `use bstd::url;`, the exact same item body MUST emit 1 finding (`url`).
        let without_bstd_url =
            "fn f() { let _ = url::Url::parse(\"https://example.com\"); }\n";
        assert_eq!(lint_item_grain(without_bstd_url), ["url"]);
        assert_eq!(
            lint_item_grain("use bstd::*; fn f() { url::Url::parse(s); serde_json::to_string(x); }"),
            ["serde_json"]
        );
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
