use super::{Kind, Module, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::LegacyVecInBlazeEdition,
    template: Template::LegacyVecInBlazeEdition,
    name: "legacy-vec-in-blaze-edition",
    lint: "legacy_vec_in_blaze_edition",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "legacy-vec-in-blaze-edition",
        message: "Use `cap::Vec` or `cap::BrandedVec` with `using alloc: Alloc<'_>` and `DropWith<Alloc<'_>>` for 0-byte allocator storage.",
    }],
};

pub(super) fn is_site(view: &View<'_, '_>, i: usize) -> bool {
    matches!(view.path_ident(i), Some(
        "UnmanagedVec" | "UnmanagedVecIdx" | "FrameVec" | "FrameVecIdx" | "RegionVec" | "AVec" | "BVec"
        | "FrameDeque" | "FrameLists" | "FrameBuckets" | "UnmanagedBuckets" | "UnmanagedBitCol"
        | "FrameBitCol" | "FrameBytes" | "FrameTexts" | "FrameSoa" | "FrameBox"
    ))
}
