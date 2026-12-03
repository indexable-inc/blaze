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

use blaze_lint_defs::batteries::lookup_external_crate_index;

use crate::engine::K;
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{
    W_AS, W_CONST, W_CRATE, W_ENUM, W_EXTERN, W_FN, W_LET, W_MOD, W_SELF, W_STATIC, W_STRUCT,
    W_TRAIT, W_TYPE, W_UNION, W_USE,
};
use crate::{Rule, Template, TestBits};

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
                            *reported |= 1u128 << idx;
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
            *reported |= 1u128 << idx;
        }
    } else if !in_test {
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
) {
    if !view.tok(extern_idx + 1).is_some_and(|t| t.word() == W_CRATE) {
        return;
    }
    let name_idx = extern_idx + 2;
    let Some(name) = view.ident(name_idx) else { return };
    let after = name_idx + 1;
    if !(view.punct(after, b';') || view.tok(after).is_some_and(|t| t.word() == W_AS)) {
        return;
    }
    if let Some(idx) = lookup_external_crate_index(name) {
        if !is_locally_allowed(view, extern_idx, LINT_NAME) {
            sink.report_arg(view.span(name_idx, name_idx), idx as u32);
        }
        if !in_test {
            *reported |= 1u128 << idx;
        }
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
    let mut bound = 0u128;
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
                    check_extern_crate_at(view, sink, i, false, &mut reported);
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

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{
        Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint,
        show_message,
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
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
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
}
