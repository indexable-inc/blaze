use super::{Kind, Module, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::LegacyVecInBlazeEdition,
    template: Template::LegacyVecInBlazeEdition,
    name: "legacy-vec-in-blaze-edition",
    lint: "legacy_vec_in_blaze_edition",
    version: 12,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "legacy-vec-in-blaze-edition",
        message: "Use `cap::Vec` or `cap::BrandedVec` with `using alloc: Alloc<'_>` and `DropWith<Alloc<'_>>` for 0-byte allocator storage.",
    }],
};

// A grouped import inherits its prefix from the opening brace. Bound
// sibling lookback in generated imports, skipping whole groups in one step.
pub(super) fn import_entry(view: &View<'_, '_>, mut at: usize, in_use: bool) -> Option<usize> {
    let floor = at.saturating_sub(128);
    // Anonymous subgroups inherit the same prefix, e.g. use local::{{alloc::vec::Vec}}.
    while in_use && at > 0 && (view.punct(at - 1, b',') || view.punct(at - 1, b'{')) {
        let entry = at;
        while at > floor {
            at -= 1;
            if view.punct(at, b'{') {
                break;
            }
            if view.punct(at, b'}') {
                at = view.opening(at)?;
            }
        }
        if at >= entry || !view.punct(at, b'{') || view.closing(at)? <= entry { return None; }
    }
    Some(at)
}

pub(super) fn is_site(view: &View<'_, '_>, i: usize, in_use: bool) -> bool {
    // Bare Vec can be the canonical cap::Vec imported in a different unit.
    // Require an explicit legacy root, including on constructors and imports.
    if view.path_ident(i) == Some("Vec") {
        let parent = |at| import_entry(view, at, in_use)?.checked_sub(3).filter(|&p| view.colons(p + 1));
        let Some(owner) = parent(i) else { return false };
        let root = match view.path_ident(owner) {
            Some("blaze_own") => owner,
            Some("vec") => {
                let Some(root) = parent(owner) else { return false };
                if !matches!(view.path_ident(root), Some("alloc" | "std" | "blaze_own")) { return false; }
                root
            }
            Some(_) | None => return false,
        };
        return import_entry(view, root, in_use).is_some_and(|at| !view.has_path_prefix(at));
    }
    matches!(view.path_ident(i), Some(
        "UnmanagedVec" | "UnmanagedVecIdx" | "FrameVec" | "FrameVecIdx" | "RegionVec" | "AVec" | "BVec"
        | "FrameDeque" | "FrameLists" | "FrameBuckets" | "UnmanagedBuckets" | "UnmanagedBitCol"
        | "FrameBitCol" | "FrameBytes" | "FrameTexts" | "FrameSoa" | "FrameBox"
    ))
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found};

    #[test]
    fn type_synthesis_requires_evidence_for_vec() {
        let rule = Rule::LegacyVecInBlazeEdition;
        let scope = FILE.in_blaze_edition();
        for src in [
            "pub comptime fn ty() -> type { blaze_own::Vec<u8, A> }",
            "comptime fn ty() -> type { ::alloc::vec::Vec<u8> }",
            "use std::vec::Vec as V;",
            "use blaze_own::{Alloc, Vec as V};",
            "use alloc::{boxed::Box, vec::{Vec}};",
            "use alloc::{boxed::Box, {vec::{{Vec}}}};",
            "fn f() { comptime { blaze_own::Vec::new_in(a) } }",
            "comptime fn ty() -> type { x.match { A => AVec<u8>, B => cap::Vec<u8> } }",
        ] {
            assert_eq!(found(rule, src, scope).len(), 1, "{src}");
            assert!(found(rule, src, FILE).is_empty(), "{src}");
        }
        let canonical = "use blaze_own::cap::Vec; #[blaze::reflect] struct S { v: Vec<u8> }
            comptime fn ty() -> type { blaze_own::cap::Vec<u8> }
            type Local = custom::alloc::vec::Vec<u8>;";
        assert!(found(rule, canonical, scope).is_empty());
        assert!(found(rule, "use blaze_own::{Alloc, cap::{Box, Vec}};", scope).is_empty());
        assert!(found(rule, "use local::{alloc::vec::Vec};", scope).is_empty());
        assert!(found(rule, "use local::{{alloc::vec::Vec}};", scope).is_empty());
        let scoped = r#"#[expect(blaze::legacy_vec_in_blaze_edition, reason = "adapter")]
            #[blaze::reflect] struct S { v: blaze_own::Vec<T, A> }
            pub comptime fn ty() -> type { FrameVec<u8> }"#;
        assert_eq!(found(rule, scoped, scope), [(rule.name(), "FrameVec")]);
    }
}
