//! `blaze::core_assert_eq` (docs/v2/plan/design/identity-not-spelling.md, "Asserts"): core's
//! `assert_eq!` / `assert_ne!` (and the `debug_` forms) where bstd's are wanted. core's need
//! `Debug` on both sides, so a type gets a `#[derive(Debug)]` only for its tests, and print by
//! it; `bstd::test::assert_eq!` / `assert_ne!` (blaze-std `test_asserts.rs`) print both sides
//! by reflection and bound nothing, and `bstd::test::expect_err` / `expect_ok` replace
//! `unwrap_err()` / `unwrap()` on a `Result` whose other side is not `Debug`.
//!
//! The shapes: `assert_eq!(..)` unqualified (`bare`), or `core::` / `std::` qualified
//! (`qualified`). Any other path (`test::assert_eq!`, `bstd::test::assert_eq!`) is not
//! reported: a token rule cannot see what a `use` brought in, so the qualified call is the one
//! form that says which macro it is. Test code IS read (that is where asserts are).
//!
//! Advice by default; a crate on bstd falls by the ratchet (tools/ratchets/core-assert-eq.txt, scripts/src/bin/spelling.rs) and,
//! at zero, denies it.

use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::CoreAssertEq,
    template: Template::CoreAssertEq,
    name: "core-assert-eq",
    lint: "core_assert_eq",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[
        Kind { name: "bare", message: "core's assert needs `Debug` on both sides: write `bstd::test::assert_eq!` / `assert_ne!` (both sides printed by reflection, no bound)" },
        Kind { name: "qualified", message: "core's assert needs `Debug` on both sides: write `bstd::test::assert_eq!` / `assert_ne!` (both sides printed by reflection, no bound)" },
    ],
    check,
};

const BARE: u8 = 0;
const QUALIFIED: u8 = 1;

const MACROS: [&str; 4] = ["assert_eq", "assert_ne", "debug_assert_eq", "debug_assert_ne"];

/// Fused single-pass entry point called from `Pass::on_word` for `WC_MOD_CORE_ASSERT`.
#[inline]
pub(crate) fn check_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) {
    if !view.punct(i + 1, b'!') {
        return;
    }
    if i >= 2 && view.colons(i - 2) {
        if i >= 3 && matches!(view.ident(i - 3), Some("core" | "std")) {
            sink.report(view.span(i - 3, i + 1), QUALIFIED);
        }
        return;
    }
    sink.report(view.span(i, i + 1), BARE);
}

fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    for i in 0..view.len() {
        let Some(word) = view.ident(i) else { continue };
        if !MACROS.contains(&word) {
            continue;
        }
        check_at(view, sink, i);
    }
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, none};
    use crate::{Rule, Scope, TestBits};

    const R: Rule = Rule::CoreAssertEq;

    #[test]
    fn core_asserts_are_reported() {
        assert_eq!(found(R, "fn t() { assert_eq!(a, b); }", FILE), [("bare", "assert_eq!")]);
        assert_eq!(found(R, "fn t() { core::assert_ne!(a, b); }", FILE), [("qualified", "core::assert_ne!")]);
        assert_eq!(found(R, "fn t() { ::std::debug_assert_eq!(a, b); }", FILE), [("qualified", "std::debug_assert_eq!")]);
        // Test code is read: `exempt: TestBits::NONE` (set ANY and this flips).
        assert_eq!(found(R, "fn t() { assert_eq!(a, b); }", Scope::file(TestBits::ATTR, false, false)).len(), 1);
    }

    #[test]
    fn bstd_asserts_are_not() {
        none(R, &[
            "fn t() { test::assert_eq!(a, b); }",
            "fn t() { bstd::test::assert_ne!(a, b); }",
            "fn t() { assert!(a == b); }",
            "macro_rules! assert_eq { () => {} }",
            "fn t() { let assert_eq = 1; }",
        ]);
    }
}
