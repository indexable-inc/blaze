//! `prefer-expect-over-allow` (`blaze::prefer_expect_over_allow`, deny-by-default for first-party
//! code): forbids `#[allow(...)]` / `#![allow(...)]` attributes and `#[expect(...)]` /
//! `#![expect(...)]` attributes that omit a non-empty `reason = "..."`.
//!
//! Using `#[expect(..., reason = "...")]` documents *why* a suppression exists and guarantees the
//! compiler flags stale suppressions the moment the underlying lint stops firing. External
//! crates.io dependencies stay unaffected (`Step::Rust` runs zero rules, Rule 4).
//!
//! Strictly item-local (`whole == split`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero `as` casts.

use crate::engine::K;
use crate::rules::scope_track::annotated_end;
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_ALLOW, W_CFG_ATTR, W_EXPECT};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::PreferExpectOverAllow,
    template: Template::PreferExpectOverAllow,
    name: "prefer-expect-over-allow",
    lint: "prefer_expect_over_allow",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "use-expect-over-allow",
            message: "replace `#[allow(...)]` with `#[expect(..., reason = \"...\")]` so every \
                      suppression documents why it is needed and self-deletes the moment the lint \
                      stops firing",
        },
        Kind {
            name: "expect-without-reason",
            message: "`#[expect(...)]` is missing a non-empty `reason = \"...\"`; document why \
                      this suppression is required so it can be audited and removed when obsolete",
        },
    ],
    check,
};

const USE_EXPECT: u8 = 0;
const EXPECT_WITHOUT_REASON: u8 = 1;

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    if !view.saw_allow_attr {
        return;
    }
    let len = view.len();
    let mut i = 0usize;
    // Bounded: advances `i` strictly forward up to `len`.
    while i < len {
        if view.punct(i, b'#') {
            let bracket = if view.punct(i + 1, b'!') && view.punct(i + 2, b'[') {
                Some(i + 2)
            } else if view.punct(i + 1, b'[') {
                Some(i + 1)
            } else {
                None
            };
            if let Some(open) = bracket
                && let Some(close) = view.closing(open)
            {
                if let Some(kind) = classify_attr(view, open + 1, close)
                    && !is_self_expected_with_reason(view, i)
                {
                    sink.report(view.span(i, close), kind);
                }
                i = close + 1;
                continue;
            }
        }
        i += 1;
    }
}

/// Classifies an attribute body (`open + 1 .. close`) as `USE_EXPECT` (`allow(...)`),
/// `EXPECT_WITHOUT_REASON` (`expect(...)` missing non-empty `reason = "..."`), or `None` (clean).
fn classify_attr(view: &View<'_>, from: usize, to: usize) -> Option<u8> {
    if from >= to {
        return None;
    }
    let tok = view.tok(from)?;
    match tok.word() {
        W_ALLOW if from + 1 < to && view.punct(from + 1, b'(') => Some(USE_EXPECT),
        W_EXPECT if from + 1 < to && view.punct(from + 1, b'(') => {
            let close_paren = view.closing(from + 1)?;
            if close_paren < to && !has_non_empty_reason(view, from + 2, close_paren) {
                Some(EXPECT_WITHOUT_REASON)
            } else {
                None
            }
        }
        W_CFG_ATTR if from + 1 < to && view.punct(from + 1, b'(') => {
            let close_paren = view.closing(from + 1)?;
            if close_paren < to {
                classify_cfg_attr_items(view, from + 2, close_paren)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Inspects the meta items after the first top-level comma inside `cfg_attr(pred, item1, ...)`.
fn classify_cfg_attr_items(view: &View<'_>, from: usize, to: usize) -> Option<u8> {
    // 1. Skip the cfg predicate up to the first depth-0 comma.
    let mut k = from;
    let mut depth = 0u32;
    let mut first_item = None;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            depth = depth.saturating_add(1);
        } else if view.punct(k, b')') || view.punct(k, b']') || view.punct(k, b'}') {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && view.punct(k, b',') {
            first_item = Some(k + 1);
            break;
        }
        k += 1;
    }
    let mut item_start = first_item?;
    let mut worst: Option<u8> = None;
    // 2. Check each top-level meta item after the predicate.
    // Bounded: advances `item_start` strictly forward up to `to`.
    while item_start < to {
        let mut end = item_start;
        let mut d = 0u32;
        while end < to {
            if view.punct(end, b'(') || view.punct(end, b'[') || view.punct(end, b'{') {
                d = d.saturating_add(1);
            } else if view.punct(end, b')') || view.punct(end, b']') || view.punct(end, b'}') {
                d = d.saturating_sub(1);
            } else if d == 0 && view.punct(end, b',') {
                break;
            }
            end += 1;
        }
        if let Some(kind) = classify_attr(view, item_start, end) {
            if kind == USE_EXPECT {
                return Some(USE_EXPECT);
            }
            worst = Some(kind);
        }
        item_start = end + 1;
    }
    worst
}

/// True when `from..to` (inside `expect(...)`) contains a top-level `reason = "<non-empty>"`.
fn has_non_empty_reason(view: &View<'_>, from: usize, to: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            match view.closing(k) {
                Some(close) if close < to => {
                    k = close + 1;
                    continue;
                }
                _ => break,
            }
        }
        if view.is_ident(k, "reason")
            && k + 2 < to
            && view.punct(k + 1, b'=')
            && !view.pair(k + 1, b'=', b'=')
            && view.kind(k + 2) == Some(K::Lit)
            && crate::engine::says_something(view.str_at(k + 2))
        {
            return true;
        }
        k += 1;
    }
    false
}

/// True iff an enclosing/preceding `#[expect(blaze::prefer_expect_over_allow, reason = "...")]`
/// (or `#![expect(...)]` with a non-empty reason) covers `target_idx`. Plain `#[allow(...)]`
/// intentionally NEVER suppresses this lint.
fn is_self_expected_with_reason(view: &View<'_>, target_idx: usize) -> bool {
    let limit = target_idx.min(view.len());
    let mut i = 0usize;
    // Bounded: advances `i` strictly forward up to `limit`.
    while i < limit {
        let Some(tok) = view.tok(i) else { break };
        match tok.k {
            K::P(b'#') => {
                let inner = view.punct(i + 1, b'!');
                let open_at = if inner { i + 2 } else { i + 1 };
                if view.punct(open_at, b'[')
                    && let Some(close) = view.closing(open_at)
                {
                    if attr_expects_self_with_reason(view, open_at + 1, close) {
                        if inner {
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

fn attr_expects_self_with_reason(view: &View<'_>, from: usize, to: usize) -> bool {
    if from + 1 >= to {
        return false;
    }
    if view.tok(from).is_some_and(|t| t.word() == W_EXPECT)
        && view.punct(from + 1, b'(')
        && let Some(close_paren) = view.closing(from + 1)
        && close_paren < to
        && has_non_empty_reason(view, from + 2, close_paren)
    {
        let mut j = from + 2;
        while j < close_paren {
            if view.is_ident(j, "prefer_expect_over_allow") {
                let preceded_by_colons = j >= 2 && view.colons(j - 2);
                if !preceded_by_colons || (j >= 3 && view.is_ident(j - 3, "blaze")) {
                    return true;
                }
            }
            j += 1;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Step, Template, Unit, lint, show_message};

    const R: Rule = Rule::PreferExpectOverAllow;

    #[test]
    fn registration_is_deny_by_default_and_skips_plain_rust_deps() {
        assert!(R.name() == "prefer-expect-over-allow");
        assert!(Rule::from_name("prefer-expect-over-allow") == Some(R));
        assert!(R.lint() == Some("prefer_expect_over_allow"));
        assert!(Rule::from_lint("prefer_expect_over_allow") == Some(R));
        assert!(Template::PreferExpectOverAllow.rule() == R);
        assert!(!R.typed());

        // External crates.io / plain Rust projects stay unaffected (`Step::Rust` runs zero rules).
        assert!(!Step::Rust.rules().runs(R));
        assert!(!Step::Suggest.rules().runs(R));
        for step in [Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Error);
        }
        for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.levels().of(R) == Level::Error);
        }

        let deny = RootMarks::read("#![deny(blaze::prefer_expect_over_allow)]\nfn f() {}");
        assert!(deny.denies(R));
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_allow_and_reasonless_expect_and_accepts_documented_expect() {
        // Outer & inner `allow(...)` (even if a reason is attached).
        assert!(
            found(R, "#[allow(foo)]\nfn f() {}", FILE)
                == [("use-expect-over-allow", "#[allow(foo)]")]
        );
        assert!(
            found(R, "#![allow(dead_code)]\nfn f() {}", FILE)
                == [("use-expect-over-allow", "#![allow(dead_code)]")]
        );
        assert!(
            found(R, "#[allow(blaze::shared_lock, reason = \"init\")]\nfn f() {}", FILE)
                == [("use-expect-over-allow", "#[allow(blaze::shared_lock, reason = \"init\")]")]
        );
        assert!(
            found(R, "#[cfg_attr(feature = \"x\", allow(foo))]\nfn f() {}", FILE)
                == [("use-expect-over-allow", "#[cfg_attr(feature = \"x\", allow(foo))]")]
        );

        // Outer & inner `expect(...)` missing or empty `reason = "..."`.
        assert!(
            found(R, "#[expect(foo)]\nfn f() {}", FILE)
                == [("expect-without-reason", "#[expect(foo)]")]
        );
        assert!(
            found(R, "#![expect(blaze::shared_lock)]\nfn f() {}", FILE)
                == [("expect-without-reason", "#![expect(blaze::shared_lock)]")]
        );
        assert!(
            found(R, "#[expect(foo, reason = \"\")]\nfn f() {}", FILE)
                == [("expect-without-reason", "#[expect(foo, reason = \"\")]")]
        );
        assert!(
            found(R, "#[expect(foo, reason = \"   \")]\nfn f() {}", FILE)
                == [("expect-without-reason", "#[expect(foo, reason = \"   \")]")]
        );
        assert!(
            found(R, "#[cfg_attr(feature = \"x\", expect(foo))]\nfn f() {}", FILE)
                == [("expect-without-reason", "#[cfg_attr(feature = \"x\", expect(foo))]")]
        );

        // `#[allow(blaze::prefer_expect_over_allow)]` cannot self-silence `allow`.
        assert!(
            found(R, "#[allow(blaze::prefer_expect_over_allow)]\nfn f() {}", FILE)
                == [("use-expect-over-allow", "#[allow(blaze::prefer_expect_over_allow)]")]
        );

        // Clean controls: documented `#[expect(..., reason = "...")]`, other attributes, strings, comments.
        none(
            R,
            &[
                "#[expect(foo, reason = \"cold OS seam\")]\nfn f() {}",
                "#[expect(blaze::shared_lock, reason = \"cold OS/init seam\")]\nfn f() {}",
                "#![expect(blaze::shared_lock, reason = \"one-time process init\")]\nfn f() {}",
                "#[expect(foo, bar, reason = r#\"FFI boundary\"#)]\nfn f() {}",
                "#[cfg_attr(feature = \"x\", expect(foo, reason = \"feature-gated\"))]\nfn f() {}",
                // Self-expect with explicit reason silences an intentional `#[allow(..)]` on the same item.
                "#[expect(blaze::prefer_expect_over_allow, reason = \"macro-generated code\")]\n#[allow(dead_code)]\nfn f() {}",
                // Non-allow/expect attributes never fire.
                "#[warn(dead_code)]\n#[deny(unused)]\n#[forbid(unsafe_code)]\n#[derive(Debug)]\nstruct S;",
                // Strings and comments never fire.
                "const S: &str = \"#[allow(foo)] #[expect(bar)]\";",
                "// #[allow(foo)] #[expect(bar)]\nfn f() {}",
            ],
        );

        // Verify diagnostic messages explain why and point to `#[expect(..., reason = "...")]`.
        let alloc = blaze_own::testing::heap().alloc();
        let only = RuleSet::only(&[R]);
        for (src, needle) in [
            ("#[allow(foo)]\nfn f() {}", "#[expect(..., reason = \"...\")]"),
            ("#[expect(foo)]\nfn f() {}", "reason = \"...\""),
        ] {
            let mut out = Findings::new_in(alloc);
            assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
            assert!(out.list.len() == 1);
            let mut msg = OwnString::new_in(alloc);
            show_message(&only, src, &out, &out.list[0], &mut msg);
            let s = msg.as_str();
            assert!(s.contains(needle), "missing `{needle}` in: {s}");
        }
    }
}
