use crate::{Rule, Template, TestBits, rules::{Kind, Module, Sink, View}};

pub(crate) const RULE: Module = Module {
    rule: Rule::DuplicateContainer,
    template: Template::DuplicateContainer,
    name: "duplicate-container",
    lint: "duplicate_container",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "legacy-container",
            message: "use the canonical `using alloc: Alloc<'_>` container (`Vec`, `String`, `Soa`, `Map`, `Set`, `Box`, `Buckets`, `Lists`, `BitCol`, `SmallTagCol`, `FlatMap`, `FlatSet`) instead of a duplicate `A*`/`B*`/`Frame*`/`Unmanaged*` container family",
        },
        Kind {
            name: "cap-alias",
            message: "drop the transitional `Cap*` alias and use the canonical container name (`Vec`, `String`, `Map`, `Set`, `Box`, `Soa`) directly",
        },
    ],
};

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some(ident) = view.path_ident(i) else {
        return;
    };
    // Match whole family members only. Names like FrameVector must stay valid.
    let kind = if let Some(base) = ident.strip_prefix("Cap") {
        if !matches!(base, "Vec" | "String" | "Map" | "Set" | "Box" | "Soa" | "OrderMap"
            | "OrderSet" | "Deque" | "BTreeMap" | "BTreeSet" | "Buckets" | "Lists"
            | "BitCol" | "SmallTagCol" | "FlatMap" | "FlatSet")
        {
            return;
        }
        1
    } else {
        let duplicate = if let Some(base) = ident.strip_prefix('A') {
            matches!(base, "Vec" | "String" | "Box" | "Deque" | "BTreeMap" | "BTreeSet"
                | "Arc" | "Rc" | "ThinArc" | "ThinArcSlice" | "ThinStr" | "Soa"
                | "Map" | "Set" | "Buckets" | "Lists")
        } else if let Some(base) = ident.strip_prefix('B') {
            matches!(base, "Vec" | "String" | "Box" | "Map" | "Set")
        } else if let Some(base) = ident.strip_prefix("Frame").or_else(|| ident.strip_prefix("Unmanaged")) {
            matches!(base, "Vec" | "VecIdx" | "String" | "StringIdx" | "Box" | "Soa"
                | "Map" | "Set" | "Buckets" | "BucketWriter" | "Lists" | "BitCol" | "SmallTagCol")
                || matches!(ident, "FrameDeque" | "FrameSortedMap" | "FrameSortedSet" | "UnmanagedOpenRow")
        } else {
            matches!(ident, "SmallFrameVec" | "LargeFrameVec" | "SmallFrameString" | "LargeFrameString"
                | "SmallUnmanagedVec" | "LargeUnmanagedVec" | "SmallUnmanagedString" | "LargeUnmanagedString")
        };
        if !duplicate {
            return;
        }
        0
    };
    if let Some(prev) = i.checked_sub(1) {
        if view.punct(prev, b'.')
            || matches!(view.ident(prev), Some("struct" | "enum" | "type" | "trait" | "fn" | "mod"))
        {
            return;
        }
    }
    sink.report(view.span(i, i), kind);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rules::tests::{found, none, FILE};

    #[test]
    fn reports_imports_fields_and_calls() {
        let rule = Rule::DuplicateContainer;
        assert_eq!(
            found(rule, "use bstd::{ABox, UnmanagedMap, CapVec};", FILE),
            [("legacy-container", "ABox"), ("legacy-container", "UnmanagedMap"), ("cap-alias", "CapVec")],
        );
        assert_eq!(
            found(rule, "struct Data { rows: FrameSet<u8>, tags: CapSmallTagCol }", FILE),
            [("legacy-container", "FrameSet"), ("cap-alias", "CapSmallTagCol")],
        );
        assert_eq!(
            found(rule, "fn make() { take::<BBox<u8>>(CapVec::new()); }", FILE),
            [("legacy-container", "BBox"), ("cap-alias", "CapVec")],
        );
        assert_eq!(
            found(rule, "pub type Old = CapVec<u8>;", FILE),
            [("cap-alias", "CapVec")],
        );
        assert_eq!(
            found(rule, "use blaze_own::{r#ABox, FrameVecIdx, UnmanagedStringIdx};", FILE),
            [
                ("legacy-container", "r#ABox"),
                ("legacy-container", "FrameVecIdx"),
                ("legacy-container", "UnmanagedStringIdx"),
            ],
        );
    }

    #[test]
    fn skips_canonical_names_declarations_members_and_trivia() {
        none(Rule::DuplicateContainer, &[
            "use bstd::{Vec, String, Map, Set, Soa, Box, Buckets, Lists, BitCol, SmallTagCol, FlatMap, FlatSet};",
            "pub struct FrameSet;",
            "pub type ABox = Vec<u8>;",
            "pub enum FrameMap {}",
            "pub trait CapVec {}",
            "pub fn BBox() {}",
            "pub mod UnmanagedSet {}",
            "fn f(x: Data) { x.ABox; x.CapVec(); }",
            "fn f() { /* FrameSet */ let s = \"UnmanagedSet\"; } // CapVec",
            "use crate::{Capacity, FrameVector, UnmanagedResource};",
        ]);
    }
}
