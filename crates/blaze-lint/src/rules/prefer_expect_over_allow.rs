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
use crate::rules::scope_track::{is_locally_allowed, lint_attrs};
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::PreferExpectOverAllow,
    template: Template::PreferExpectOverAllow,
    name: "prefer-expect-over-allow",
    lint: "prefer_expect_over_allow",
    version: 2,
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
};

const USE_EXPECT: u8 = 0;
const EXPECT_WITHOUT_REASON: u8 = 1;

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, skip_until: &mut usize) {
    if i < *skip_until || !view.saw_allow_attr {
        return;
    }
    let open = if view.punct(i + 1, b'!') { i + 2 } else { i + 1 };
    if !view.punct(open, b'[') {
        return;
    }
    let Some(close) = view.closing(open) else { return };
    *skip_until = close + 1;
    let mut worst = None;
    lint_attrs(view, open + 1, close, false, |expect, from, to| {
        if !expect {
            worst = Some(USE_EXPECT);
        } else if worst.is_none() && !has_non_empty_reason(view, from, to) {
            worst = Some(EXPECT_WITHOUT_REASON);
        }
    });
    if let Some(kind) = worst {
        if !is_locally_allowed(view, i, RULE.lint) {
            sink.report(view.span(i, close), kind);
        }
    }
}

/// True when `from..to` (inside `expect(...)`) contains a top-level `reason = "<non-empty>"`.
pub(super) fn has_non_empty_reason(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            match view.closing(k) {
                Some(close) if close < to => {
                    k = close + 1;
                    continue;
                }
                Some(_) | None => break,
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

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Step, Template, Unit, lint};

    const R: Rule = Rule::PreferExpectOverAllow;

    #[test]
    fn nested_cfg_attr_predicates_and_sibling_scopes() {
        let src = "#[cfg_attr(any(a, b), cfg_attr(c, expect(foo)))] fn f() {}";
        assert!(found(R, src, FILE) == [("expect-without-reason", "#[cfg_attr(any(a, b), cfg_attr(c, expect(foo)))]")]);
        let nested = r#"fn f() {
            { #![expect(blaze::prefer_expect_over_allow, reason = "generated")] #[expect(x)] let a = 0; }
            #[expect(y)] let b = 0;
        }"#;
        assert!(found(R, nested, FILE) == [("expect-without-reason", "#[expect(y)]")]);
    }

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
            let msg = message(&only, src, &out, &out.list[0]);
            let s = msg.as_str();
            assert!(s.contains(needle), "missing `{needle}` in: {s}");
        }
    }
}
