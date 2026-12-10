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
    let kind = match ident {
        "AVec" | "BVec" | "AString" | "BString" | "ABox" | "BBox" | "ADeque"
        | "ABTreeMap" | "ABTreeSet" | "AArc" | "ARc" | "AThinArc" | "AThinArcSlice" | "AThinStr"
        | "ASoa" | "AMap" | "ASet" | "BMap" | "BSet" | "ABuckets" | "ALists"
        | "FrameVec" | "FrameVecIdx" | "SmallFrameVec" | "LargeFrameVec" | "FrameString"
        | "FrameStringIdx" | "SmallFrameString" | "LargeFrameString" | "FrameBox" | "FrameDeque"
        | "FrameSoa" | "FrameMap" | "FrameSet" | "FrameBuckets" | "FrameBucketWriter"
        | "FrameLists" | "FrameBitCol" | "FrameSmallTagCol" | "FrameSortedMap"
        | "FrameSortedSet" | "UnmanagedVec" | "UnmanagedVecIdx" | "SmallUnmanagedVec"
        | "LargeUnmanagedVec" | "UnmanagedString" | "UnmanagedStringIdx"
        | "SmallUnmanagedString" | "LargeUnmanagedString" | "UnmanagedBox" | "UnmanagedSoa"
        | "UnmanagedMap" | "UnmanagedSet" | "UnmanagedBuckets" | "UnmanagedBucketWriter"
        | "UnmanagedLists" | "UnmanagedBitCol" | "UnmanagedSmallTagCol" | "UnmanagedOpenRow" => 0,
        "CapVec" | "CapString" | "CapMap" | "CapSet" | "CapBox" | "CapSoa" | "CapOrderMap"
        | "CapOrderSet" | "CapDeque" | "CapBTreeMap" | "CapBTreeSet" | "CapBuckets" | "CapLists"
        | "CapBitCol" | "CapSmallTagCol" | "CapFlatMap" | "CapFlatSet" => 1,
        _ => return,
    };
    if let Some(prev) = i.checked_sub(1)
        && (view.punct(prev, b'.')
            || matches!(view.ident(prev), Some("struct" | "enum" | "type" | "trait" | "fn" | "mod")))
    {
        return;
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
            found(rule, "use bstd::{AVec, UnmanagedMap, CapVec};", FILE),
            [("legacy-container", "AVec"), ("legacy-container", "UnmanagedMap"), ("cap-alias", "CapVec")],
        );
        assert_eq!(
            found(rule, "struct Data { rows: FrameVec<u8>, tags: CapSmallTagCol }", FILE),
            [("legacy-container", "FrameVec"), ("cap-alias", "CapSmallTagCol")],
        );
        assert_eq!(
            found(rule, "fn make() { take::<BVec<u8>>(CapVec::new()); }", FILE),
            [("legacy-container", "BVec"), ("cap-alias", "CapVec")],
        );
        assert_eq!(
            found(rule, "pub type Old = CapVec<u8>;", FILE),
            [("cap-alias", "CapVec")],
        );
        assert_eq!(
            found(rule, "use blaze_own::{r#AVec, FrameVecIdx, UnmanagedStringIdx};", FILE),
            [
                ("legacy-container", "r#AVec"),
                ("legacy-container", "FrameVecIdx"),
                ("legacy-container", "UnmanagedStringIdx"),
            ],
        );
    }

    #[test]
    fn skips_canonical_names_declarations_members_and_trivia() {
        none(Rule::DuplicateContainer, &[
            "use bstd::{Vec, String, Map, Set, Soa, Box, Buckets, Lists, BitCol, SmallTagCol, FlatMap, FlatSet};",
            "pub struct FrameVec;",
            "pub type AVec = Vec<u8>;",
            "pub enum FrameMap {}",
            "pub trait CapVec {}",
            "pub fn BVec() {}",
            "pub mod UnmanagedVec {}",
            "fn f(x: Data) { x.AVec; x.CapVec(); }",
            "fn f() { /* FrameVec */ let s = \"UnmanagedVec\"; } // CapVec",
            "use crate::{Capacity, FrameVector, UnmanagedResource};",
        ]);
    }
}
