//! Blaze edition policy for unsafe operations and declarations.

use super::{Kind, Module, View};
use crate::{Rule, Template, TestBits, engine::K};

pub(crate) const RULE: Module = Module {
    rule: Rule::ForbidUnsafeByDefault,
    template: Template::ForbidUnsafeByDefault,
    name: "forbid-unsafe-by-default",
    lint: "forbid_unsafe_by_default",
    version: 13,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "forbid-unsafe-by-default",
        message: "Blaze editions forbid unsafe code by default. Use a safe operation or document a scoped exception with `#[expect(blaze::forbid_unsafe_by_default, reason = \"...\")]`.",
    }],
};

/// A function pointer type such as `unsafe extern "C" fn()` has no declaration name.
pub(super) fn is_site(view: &View<'_, '_>, i: usize) -> bool {
    let mut at = i + 1;
    if view.punct(at, b'(') {
        // A capability list can qualify either a block or a declaration.
        let Some(close) = view.closing(at) else { return false };
        at = close + 1;
    }
    while view.ident(at).is_some_and(|word| word == "auto" || crate::engine::is_fn_modifier(word)) {
        at += 1;
    }
    if view.punct(at, b'{') || matches!(view.ident(at), Some("trait" | "impl" | "static")) {
        return true;
    }
    if view.is_ident(at, "extern") {
        at += 1;
        if view.kind(at) == Some(K::Lit) {
            at += 1;
        }
        if view.punct(at, b'{') {
            return true;
        }
    }
    view.is_ident(at, "fn") && view.path_ident(at + 1).is_some()
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found};

    #[test]
    fn unsafe_qualifier_and_body_have_independent_sites() {
        let rule = Rule::ForbidUnsafeByDefault;
        let scope = FILE.in_blaze_edition();
        let text = "pub comptime unsafe fn f() -> type { unsafe { T } }
            unsafe comptime fn g() -> type { T }";
        assert_eq!(found(rule, text, scope).len(), 3);
        let scoped = "unsafe(ptr) fn f() { unsafe(ptr) {} }
            unsafe(ptr) trait T {} unsafe(ptr) impl T for X {}";
        assert_eq!(found(rule, scoped, scope).len(), 4);
        assert!(found(rule, "type F = unsafe(ptr) fn(u8);", scope).is_empty());
        let local = r#"#[expect(blaze::forbid_unsafe_by_default, reason = "audited")]
            #[blaze::pure] pub comptime unsafe fn f() -> type { unsafe { T } }
            comptime fn g() -> type { unsafe { U } }"#;
        assert_eq!(found(rule, local, scope).len(), 1);
        assert!(found(rule, "comptime fn f() -> type { unsafe fn(u8) }", scope).is_empty());
    }
}
