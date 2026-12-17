//! Blaze edition policy for unsafe operations and declarations.

use super::{Kind, Module, View};
use crate::{Rule, Template, TestBits, engine::K};

pub(crate) const RULE: Module = Module {
    rule: Rule::ForbidUnsafeByDefault,
    template: Template::ForbidUnsafeByDefault,
    name: "forbid-unsafe-by-default",
    lint: "forbid_unsafe_by_default",
    version: 1,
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
        // Blaze scopes unsafe operations to capabilities, e.g. unsafe(raw_ptr) { ... }.
        return view.closing(at).is_some_and(|close| view.punct(close + 1, b'{'));
    }
    while matches!(view.ident(at), Some("auto" | "default" | "const" | "async")) {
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
