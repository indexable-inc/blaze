//! Autofixable lint [`Rule::RedundantAutoDerive`] (`blaze::redundant_auto_derive`): detects
//! redundant `Debug`, `PartialEq`, `Eq`, `Hash`, `Clone`, and `Copy` entries inside
//! `#[derive(...)]` on all-`pub`-field structs in Blaze editions (`.bl` / `blaze-2026.11` /
//! `blaze-2027`), where `bstd::reflect` synthesizes those traits automatically via comptime
//! `inline for` reflection.
//!
//! - Emits a machine-applicable autofix (`Fix`) that strips only the redundant entries while
//!   preserving any non-auto traits (`Default`, `Ord`, `PartialOrd`, `serde::Serialize`, etc.),
//!   and deletes the entire `#[derive(...)]` attribute cleanly when it becomes empty.
//! - Skips structs with any private / `pub(crate)` / `pub(super)` / `pub(in ...)` field, as well
//!   as private unit/empty structs (matching the compiler's `is_auto_copy_pub_view` rule).
//! - Excludes `Clone` and `Copy` on `#[blaze::linear]`, `#[blaze::must_handle]`, and
//!   `#[blaze::immovable]` structs (still flags redundant `Debug`/`PartialEq`/`Eq`/`Hash`).
//! - Respects `#[no_auto(...)]` and `#[blaze::no_auto(...)]` (both bare / `all` and per-trait
//!   lists; suppressing `Clone` also suppresses `Copy`).
//! - Completely inert on standard Rust editions (`!view.scope.blaze_edition`).

use blaze_own::Alloc;
use blaze_own::cap::Vec;

use crate::engine::{Cand, Plan};
use crate::rules::{
    Kind, Module, View,
    scope_track::{is_locally_allowed, matching_angle_close},
};
use crate::{Arg, Rule, Run, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::RedundantAutoDerive,
    template: Template::RedundantAutoDerive,
    name: "redundant-auto-derive",
    lint: "redundant_auto_derive",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "redundant-auto-derive",
        message: "redundant `#[derive(...)]` on an all-`pub` struct in Blaze edition (`Debug`, `PartialEq`, `Eq`, `Hash`, `Clone`, and `Copy` are auto-synthesized by `bstd::reflect`; `Clone`/`Copy` excluded on `#[blaze::linear]`)",
    }],
};

const T_DEBUG: u8 = 1 << 0;
const T_PARTIAL_EQ: u8 = 1 << 1;
const T_EQ: u8 = 1 << 2;
const T_HASH: u8 = 1 << 3;
const T_CLONE: u8 = 1 << 4;
const T_COPY: u8 = 1 << 5;
const T_ALL: u8 = T_DEBUG | T_PARTIAL_EQ | T_EQ | T_HASH | T_CLONE | T_COPY;

/// Checks a `struct` declaration at token `i` for redundant auto-derived traits in `#[derive(..)]`.
pub(crate) fn check_at(
    view: &View<'_, '_>,
    cands: &mut Vec<Cand>,
    fix_buf: &mut Vec<u8>,
    i: usize,
) using alloc: Alloc<'_> {
    if !view.scope.blaze_edition {
        return;
    }
    let Some(tok) = view.tok(i) else { return };
    if tok.in_attr() || tok.after_dot() || tok.after_colons() {
        return;
    }
    if view.path_ident(i + 1).is_none() {
        return;
    }
    if is_locally_allowed(view, i, "redundant_auto_derive") {
        return;
    }

    // 1. Walk backward past item visibility (`pub` / `pub(...)`) and contiguous outer `#[...]`.
    let (item_start, struct_is_pub) = item_visibility_before(view, i);
    let mut attrs: Vec<(usize, usize, usize)> = Vec::new();
    let mut p = item_start;
    while p > 0 {
        let close = p - 1;
        if !view.punct(close, b']') {
            break;
        }
        let Some(open) = view.opening(close) else { break };
        if open == 0 || !view.punct(open - 1, b'#') {
            break;
        }
        attrs.push((open - 1, open, close));
        p = open - 1;
    }
    if attrs.is_empty() {
        attrs.free();
        return;
    }
    attrs.reverse();

    // 2. Verify every field is bare `pub` (or unit/empty struct is bare `pub`).
    if !struct_is_all_pub(view, i, struct_is_pub) {
        attrs.free();
        return;
    }

    // 3. Collect `#[blaze::linear]` / `#[blaze::must_handle]` / `#[blaze::immovable]` and
    //    `#[no_auto(...)]` / `#[blaze::no_auto(...)]` modifiers across all outer attributes.
    let mut exclude_copy_clone = false;
    let mut no_auto_mask = 0u8;
    for &(hash_idx, open, close) in attrs.iter() {
        let _ = hash_idx;
        if attr_is_linear_or_immovable(view, open, close) {
            exclude_copy_clone = true;
        }
        if let Some(mask) = attr_no_auto_mask(view, open, close) {
            no_auto_mask |= mask;
        }
    }
    if (no_auto_mask & T_CLONE) != 0 {
        no_auto_mask |= T_COPY;
    }
    let mut auto_mask = T_DEBUG | T_PARTIAL_EQ | T_EQ | T_HASH;
    if !exclude_copy_clone {
        auto_mask |= T_CLONE | T_COPY;
    }
    auto_mask &= !no_auto_mask;
    if auto_mask == 0 {
        attrs.free();
        return;
    }

    // 4. Inspect each `#[derive(...)]` outer attribute and emit a mechanical fix.
    let mut kept: Vec<Span> = Vec::new();
    for &(hash_idx, open, close) in attrs.iter() {
        let Some((paren_open, paren_close)) = derive_attr_parens(view, open, close) else {
            continue;
        };
        kept.clear();
        let mut any_redundant = false;
        let mut malformed = false;
        let mut cur = paren_open + 1;
        while cur < paren_close {
            // Skip stray leading commas gracefully.
            if view.punct(cur, b',') {
                cur += 1;
                continue;
            }
            let item_start_tok = cur;
            let mut item_end_tok = cur;
            while cur < paren_close && !view.punct(cur, b',') {
                if view.punct(cur, b'(') || view.punct(cur, b'[') || view.punct(cur, b'{') {
                    malformed = true;
                    break;
                }
                item_end_tok = cur;
                cur += 1;
            }
            if malformed {
                break;
            }
            let trait_bit = classify_derive_item(view, item_start_tok, item_end_tok);
            if (trait_bit & auto_mask) != 0 {
                any_redundant = true;
            } else {
                kept.push(view.span(item_start_tok, item_end_tok));
            }
            if cur < paren_close && view.punct(cur, b',') {
                cur += 1;
            }
        }
        if malformed || !any_redundant {
            continue;
        }
        let attr_span = view.span(hash_idx, close);
        if kept.is_empty() {
            let Some(del_span) = full_attr_delete_span(view.text, attr_span) else { continue };
            cands.push(Cand {
                template: Template::RedundantAutoDerive,
                range: attr_span,
                arg: Some(Arg::Int(0)),
                plan: Plan::ReplaceBuf { range: del_span, text: Run::default() },
            });
        } else {
            let Some(paren_open_tok) = view.tok(paren_open) else { continue };
            let prefix_end = crate::index(paren_open_tok.end);
            let prefix_start = crate::index(attr_span.start);
            let Some(prefix) = view.text.get(prefix_start..prefix_end) else { continue };
            let Ok(from) = u32::try_from(fix_buf.len()) else { continue };
            fix_buf.extend_from_slice(prefix.as_bytes());
            for (idx, &sp) in kept.iter().enumerate() {
                if idx > 0 {
                    fix_buf.extend_from_slice(b", ");
                }
                let s = crate::index(sp.start);
                let e = crate::index(sp.end);
                if let Some(piece) = view.text.get(s..e) {
                    fix_buf.extend_from_slice(piece.as_bytes());
                }
            }
            fix_buf.extend_from_slice(b")]");
            let Ok(to) = u32::try_from(fix_buf.len()) else { continue };
            cands.push(Cand {
                template: Template::RedundantAutoDerive,
                range: attr_span,
                arg: Some(Arg::Int(0)),
                plan: Plan::ReplaceBuf { range: attr_span, text: Run { from, to } },
            });
        }
    }
    kept.free();
    attrs.free();
}

/// Returns `(first_token_of_visibility_or_struct, is_bare_pub)` immediately preceding `struct_idx`.
fn item_visibility_before(view: &View<'_, '_>, struct_idx: usize) -> (usize, bool) {
    if struct_idx == 0 {
        return (struct_idx, false);
    }
    let prev = struct_idx - 1;
    if view.is_ident(prev, "pub") {
        return (prev, true);
    }
    if view.punct(prev, b')') {
        if let Some(open) = view.opening(prev).filter(|&o| o > 0 && view.is_ident(o - 1, "pub")) {
            return (open - 1, false);
        }
    }
    (struct_idx, false)
}

/// True when the `struct` at `struct_idx` has all bare-`pub` fields (or is a bare-`pub` unit/empty
/// struct), matching the compiler's `is_auto_copy_pub_view`.
fn struct_is_all_pub(view: &View<'_, '_>, struct_idx: usize, struct_is_pub: bool) -> bool {
    let len = view.len();
    let mut cur = struct_idx + 2;
    if cur < len && view.punct(cur, b'<') {
        let Some(end) = matching_angle_close(view, cur) else { return false };
        cur = end + 1;
    }
    if cur < len && view.is_ident(cur, "where") {
        cur = skip_where_clause(view, cur + 1);
    }
    if cur >= len {
        return false;
    }
    if view.punct(cur, b';') {
        return struct_is_pub;
    }
    if view.punct(cur, b'{') {
        let Some(close) = view.closing(cur) else { return false };
        return delimited_fields_all_pub(view, cur, close, struct_is_pub);
    }
    if view.punct(cur, b'(') {
        let Some(close) = view.closing(cur) else { return false };
        return delimited_fields_all_pub(view, cur, close, struct_is_pub);
    }
    false
}

/// Advances past a `where ...` clause to the opening `{` or terminating `;` of a struct.
fn skip_where_clause(view: &View<'_, '_>, mut cur: usize) -> usize {
    let len = view.len();
    let mut angle = 0u32;
    while cur < len {
        if view.punct(cur, b'(') || view.punct(cur, b'[') {
            if let Some(close) = view.closing(cur) {
                cur = close + 1;
                continue;
            }
            return len;
        }
        if view.punct(cur, b'{') {
            if cur > 0 && view.is_ident(cur - 1, "const") {
                if let Some(close) = view.closing(cur) {
                    cur = close + 1;
                    continue;
                }
                return len;
            }
            if angle == 0 {
                return cur;
            }
        }
        if view.punct(cur, b';') && angle == 0 {
            return cur;
        }
        if view.punct(cur, b'<') {
            angle = angle.saturating_add(1);
        } else if view.punct(cur, b'>') {
            angle = angle.saturating_sub(1);
        }
        cur += 1;
    }
    len
}

/// Checks every field inside a struct's `{ ... }` or `( ... )` body has bare `pub` visibility
/// (rejecting private, `pub(crate)`, `pub(super)`, `pub(in ...)`, or malformed fields).
fn delimited_fields_all_pub(
    view: &View<'_, '_>,
    open: usize,
    close: usize,
    struct_is_pub: bool,
) -> bool {
    let mut at = open + 1;
    let mut count = 0usize;
    while at < close {
        // Skip field-level outer attributes `#[...]`.
        while at < close && view.punct(at, b'#') {
            if !view.punct(at + 1, b'[') {
                return false;
            }
            let Some(attr_close) = view.closing(at + 1) else { return false };
            at = attr_close + 1;
        }
        if at >= close {
            break;
        }
        count += 1;
        // Must begin with bare `pub` (NOT `pub(...)`).
        if !view.is_ident(at, "pub") || view.punct(at + 1, b'(') {
            return false;
        }
        at += 1;
        // Advance past field declaration (name + type + optional `= default`) to top-level `,` or `close`.
        let mut angle = 0u32;
        while at < close {
            if view.punct(at, b'(') || view.punct(at, b'[') || view.punct(at, b'{') {
                let Some(inner_close) = view.closing(at) else { return false };
                at = inner_close + 1;
                continue;
            }
            if view.punct(at, b'<') {
                angle = angle.saturating_add(1);
            } else if view.punct(at, b'>') {
                angle = angle.saturating_sub(1);
            } else if view.punct(at, b',') && angle == 0 {
                at += 1;
                break;
            }
            at += 1;
        }
    }
    if count == 0 { struct_is_pub } else { true }
}

/// True when `#[...]` is `#[blaze::linear]`, `#[blaze::must_handle]`, or `#[blaze::immovable]`.
fn attr_is_linear_or_immovable(view: &View<'_, '_>, open: usize, close: usize) -> bool {
    let k = open + 1;
    k + 3 < close
        && view.is_ident(k, "blaze")
        && view.colons(k + 1)
        && matches!(view.ident(k + 3), Some("linear" | "must_handle" | "immovable"))
        && (k + 4 == close || view.punct(k + 4, b'('))
}

/// If `#[...]` is `#[no_auto]`, `#[no_auto(...)]`, `#[blaze::no_auto]`, or
/// `#[blaze::no_auto(...)]`, returns the suppressed auto-trait bitmask.
fn attr_no_auto_mask(view: &View<'_, '_>, open: usize, close: usize) -> Option<u8> {
    let mut k = open + 1;
    if k + 2 < close && view.is_ident(k, "blaze") && view.colons(k + 1) {
        k += 3;
    }
    if !view.is_ident(k, "no_auto") {
        return None;
    }
    let after = k + 1;
    if after == close {
        return Some(T_ALL);
    }
    if !view.punct(after, b'(') {
        return None;
    }
    let paren_close = view.closing(after)?;
    if paren_close + 1 != close {
        return None;
    }
    let mut mask = 0u8;
    let mut saw_any = false;
    let mut cur = after + 1;
    while cur < paren_close {
        if view.punct(cur, b',') {
            cur += 1;
            continue;
        }
        let start = cur;
        let mut end = cur;
        while cur < paren_close && !view.punct(cur, b',') {
            end = cur;
            cur += 1;
        }
        saw_any = true;
        if let Some(last) = view.path_ident(end) {
            mask |= match last {
                "Debug" => T_DEBUG,
                "PartialEq" => T_PARTIAL_EQ,
                "Eq" => T_EQ,
                "Hash" => T_HASH,
                "Clone" => T_CLONE,
                "Copy" => T_COPY,
                "all" => T_ALL,
                _ => 0,
            };
        }
        let _ = start;
        if cur < paren_close && view.punct(cur, b',') {
            cur += 1;
        }
    }
    Some(if saw_any { mask } else { T_ALL })
}

/// If `#[...]` is an unconditional `#[derive(...)]` (including `core`/`std`/`alloc` prelude
/// spellings), returns `(paren_open, paren_close)`. Returns `None` for `#[derive_const(...)]`,
/// `#[cfg_attr(...)]`, or any other attribute.
fn derive_attr_parens(view: &View<'_, '_>, open: usize, close: usize) -> Option<(usize, usize)> {
    let mut at = open + 1;
    if view.colons(at) {
        at += 2;
    }
    // Optional `core::prelude::<ver>::` / `std::prelude::<ver>::` / `alloc::prelude::<ver>::`.
    if matches!(view.ident(at), Some("core" | "std" | "alloc"))
        && view.colons(at + 1)
        && view.is_ident(at + 3, "prelude")
        && view.colons(at + 4)
        && view.ident(at + 6).is_some()
        && view.colons(at + 7)
    {
        at += 9;
    }
    if !view.is_ident(at, "derive") {
        return None;
    }
    let paren_open = at + 1;
    if !view.punct(paren_open, b'(') {
        return None;
    }
    let paren_close = view.closing(paren_open)?;
    if paren_close + 1 != close {
        return None;
    }
    Some((paren_open, paren_close))
}

/// Classifies one entry `start..=end` inside `#[derive(...)]`. Only bare standard names or paths
/// rooted at `core::`, `std::`, or `bstd::` match (never custom third-party derives with the same
/// final identifier).
fn classify_derive_item(view: &View<'_, '_>, start: usize, end: usize) -> u8 {
    let mut at = start;
    let leading_colons = view.colons(at);
    if leading_colons {
        at += 2;
    }
    let Some(first) = view.path_ident(at) else { return 0 };
    if at == end {
        return if leading_colons { 0 } else { auto_trait_bit(first) };
    }
    // Qualified path: only recognize standard roots (`core::`, `std::`, `bstd::`).
    if !matches!(first, "core" | "std" | "bstd") {
        return 0;
    }
    let mut cur = at + 1;
    let mut last = first;
    while cur <= end {
        if !view.colons(cur) {
            return 0;
        }
        cur += 2;
        let Some(seg) = view.path_ident(cur) else { return 0 };
        last = seg;
        cur += 1;
    }
    auto_trait_bit(last)
}

#[inline]
fn auto_trait_bit(name: &str) -> u8 {
    match name {
        "Debug" => T_DEBUG,
        "PartialEq" => T_PARTIAL_EQ,
        "Eq" => T_EQ,
        "Hash" => T_HASH,
        "Clone" => T_CLONE,
        "Copy" => T_COPY,
        _ => 0,
    }
}

/// Computes a clean, non-overlapping deletion span when an entire `#[derive(...)]` becomes empty:
/// - If the attribute sits alone on its line and is followed by a newline, deletes the whole line
///   (leading indentation + attribute + trailing horizontal whitespace + `\r?\n`).
/// - Otherwise, if immediately followed by horizontal spaces/tabs (inline attribute before another
///   attribute or `pub struct`), deletes the attribute plus those trailing spaces/tabs.
fn full_attr_delete_span(text: &str, attr_span: Span) -> Option<Span> {
    let bytes = text.as_bytes();
    let start = crate::index(attr_span.start);
    let end = crate::index(attr_span.end);
    text.get(start..end)?;

    // Scan backward to the beginning of the line to check if only horizontal whitespace precedes `#`.
    let mut line_start = start;
    while line_start > 0 && bytes[line_start - 1] != b'\n' {
        line_start -= 1;
    }
    let only_ws_before = bytes[line_start..start].iter().all(|&b| b == b' ' || b == b'\t');

    // Scan forward past trailing horizontal whitespace.
    let mut after = end;
    while after < bytes.len() && (bytes[after] == b' ' || bytes[after] == b'\t') {
        after += 1;
    }

    if only_ws_before {
        if after < bytes.len() && bytes[after] == b'\n' {
            return Some(Span::new(crate::low_u32(line_start), crate::low_u32(after + 1)));
        }
        if after + 1 < bytes.len() && bytes[after] == b'\r' && bytes[after + 1] == b'\n' {
            return Some(Span::new(crate::low_u32(line_start), crate::low_u32(after + 2)));
        }
    }
    Some(Span::new(attr_span.start, crate::low_u32(after)))
}

#[cfg(test)]
mod tests {
    use crate::{Findings, RootMarks, Rule, RuleSet, Scope, TestBits, Unit, apply_all, lint};

    const RUST_SCOPE: Scope = Scope::file(TestBits::NONE, false, false);

    fn blaze_scope() -> Scope {
        RootMarks::read("#![blaze::edition = \"2026.11\"]").scope(RUST_SCOPE)
    }

    fn fix_with(text: &str, scope: Scope) -> (usize, blaze_own::FixedString<4096>) {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope };
        lint(&RuleSet::only(&[Rule::RedundantAutoDerive]), &unit, alloc, &mut out)
            .expect("redundant-auto-derive lint succeeds");
        let count = out.list.len();
        let fixed = apply_all(text, &out, alloc).expect("autofix applies cleanly");
        let owned = crate::tests::fixture_text(format_args!("{}", fixed.as_str()));
        with alloc = alloc {
            fixed.free();
        }
        (count, owned)
    }

    #[test]
    fn deletes_entire_derive_on_all_pub_named_tuple_and_unit_structs() {
        let src = "\
#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
pub struct Point {
    pub x: i32,
    pub y: i32,
}

#[derive(Clone, Copy, Debug)]
pub struct Wrapper(pub u64);

#[derive(Debug, PartialEq, Eq)]
pub struct Unit;
";
        let (count, fixed) = fix_with(src, blaze_scope());
        assert_eq!(count, 3);
        assert_eq!(
            fixed.as_str(),
            "\
pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub struct Wrapper(pub u64);

pub struct Unit;
"
        );
    }

    #[test]
    fn preserves_non_auto_traits_while_stripping_redundant_ones() {
        let src = "\
#[derive(Debug, Default, PartialEq, Ord, PartialOrd, Clone, serde::Serialize)]
pub struct Score {
    pub value: u32,
}
";
        let (count, fixed) = fix_with(src, blaze_scope());
        assert_eq!(count, 1);
        assert_eq!(
            fixed.as_str(),
            "\
#[derive(Default, Ord, PartialOrd, serde::Serialize)]
pub struct Score {
    pub value: u32,
}
"
        );
    }

    #[test]
    fn skips_private_fields_restricted_pub_and_private_unit_structs() {
        let src = "\
#[derive(Debug, Clone, Copy)]
pub struct Secret {
    pub id: u32,
    token: u64,
}

#[derive(Debug, Clone)]
pub struct CrateOnly {
    pub(crate) id: u32,
}

#[derive(Debug, Clone)]
pub struct TuplePriv(u32);

#[derive(Debug, Clone, Copy)]
struct PrivateUnit;
";
        let (count, fixed) = fix_with(src, blaze_scope());
        assert_eq!(count, 0);
        assert_eq!(fixed.as_str(), src);
    }

    #[test]
    fn linear_struct_keeps_clone_copy_while_stripping_borrow_traits() {
        let src = "\
#[blaze::linear]
#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
pub struct Handle {
    pub fd: i32,
}
";
        let (count, fixed) = fix_with(src, blaze_scope());
        assert_eq!(count, 1);
        assert_eq!(
            fixed.as_str(),
            "\
#[blaze::linear]
#[derive(Clone, Copy)]
pub struct Handle {
    pub fd: i32,
}
"
        );
    }

    #[test]
    fn respects_no_auto_and_blaze_no_auto_attributes() {
        let src = "\
#[no_auto(Copy, Hash)]
#[derive(Debug, Hash, Clone, Copy)]
pub struct PartialOptOut {
    pub x: i32,
}

#[blaze::no_auto]
#[derive(Debug, PartialEq, Clone, Copy)]
pub struct FullOptOut {
    pub x: i32,
}
";
        let (count, fixed) = fix_with(src, blaze_scope());
        assert_eq!(count, 1);
        assert_eq!(
            fixed.as_str(),
            "\
#[no_auto(Copy, Hash)]
#[derive(Hash, Copy)]
pub struct PartialOptOut {
    pub x: i32,
}

#[blaze::no_auto]
#[derive(Debug, PartialEq, Clone, Copy)]
pub struct FullOptOut {
    pub x: i32,
}
"
        );
    }

    #[test]
    fn rust_edition_is_completely_unaffected() {
        let src = "\
#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
pub struct Point {
    pub x: i32,
    pub y: i32,
}
";
        let (count, fixed) = fix_with(src, RUST_SCOPE);
        assert_eq!(count, 0);
        assert_eq!(fixed.as_str(), src);
    }
}
