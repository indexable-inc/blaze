//! `front2` integration for item/module-level `comptime for T in [...] { <items>* }`.
//!
//! Delegates 100% of extraction, validation, hygienic type-binding substitution, and ZIR slab
//! lowering to [`blaze_zir::comptime_item_for`] (Rule 30: zero duplicate expansion mechanism).
//!
//! Wired live into both [`super::inspect::inspect_source_detailed`] and
//! [`super::inspect_view::inspect_file_view`] so every inspected Blaze source file shares one
//! consistent expanded coordinate space and solves all expanded trait/inherent `impl`s.

use blaze_own::Alloc;
use blaze_zir::{
    ExpandedFileItemFors, ItemComptimeForError, ZirSlab, expand_file_item_comptime_fors,
};
use edition::PackageEdition;

use crate::guarded::Covariant;

/// Owned result of expanding item-level `comptime for` blocks in one source text.
///
/// Compact wrapper over [`ExpandedFileItemFors`] (zero allocations when unchanged; owns the
/// expanded UTF-8 text and validated [`ZirSlab`] when one or more blocks expanded).
pub struct ExpandedSource<'a> {
    inner: Covariant<'a, ExpandedFileItemFors>,
}

impl<'a> ExpandedSource<'a> {
    /// Returns `true` when at least one item-level `comptime for` block was expanded.
    #[inline]
    pub fn is_expanded(&self) -> bool {
        matches!(&*self.inner, ExpandedFileItemFors::Expanded(_))
    }

    /// Borrows the expanded source text when expansion occurred, or `None` when unchanged.
    #[inline]
    pub fn expanded_text(&self) -> Option<&str> {
        match &*self.inner {
            ExpandedFileItemFors::Unchanged => None,
            ExpandedFileItemFors::Expanded(payload) => Some(payload.source.as_str()),
        }
    }

    /// Borrows the validated expanded [`ZirSlab`] when expansion occurred, or `None` when unchanged.
    #[inline]
    pub fn slab(&self) -> Option<&ZirSlab> {
        match &*self.inner {
            ExpandedFileItemFors::Unchanged => None,
            ExpandedFileItemFors::Expanded(payload) => Some(&payload.slab),
        }
    }

    /// Number of item-level `comptime for` blocks expanded (0 when unchanged).
    #[inline]
    pub fn expanded_block_count(&self) -> usize {
        match &*self.inner {
            ExpandedFileItemFors::Unchanged => 0,
            ExpandedFileItemFors::Expanded(payload) => payload.expanded_block_count,
        }
    }

    /// Number of top-level items emitted by the expanded `comptime for` blocks (0 when unchanged).
    #[inline]
    pub fn expanded_item_count(&self) -> usize {
        match &*self.inner {
            ExpandedFileItemFors::Unchanged => 0,
            ExpandedFileItemFors::Expanded(payload) => payload.expanded_item_count,
        }
    }

    /// Deterministic 32-byte item-relative expansion digest when expansion occurred.
    #[inline]
    pub fn digest(&self) -> Option<[u8; 32]> {
        match &*self.inner {
            ExpandedFileItemFors::Unchanged => None,
            ExpandedFileItemFors::Expanded(payload) => Some(payload.digest),
        }
    }
}

/// Expands all item/module-level `comptime for` blocks in `source` for `edition`, using the
/// edition's default syntax extensions combined with any written `#![blaze::...]` attributes in
/// `source`.
pub fn expand_source_item_comptime_fors<'a>(
    source: &str,
    edition: PackageEdition,
    alloc: Alloc<'a>,
) -> Result<ExpandedSource<'a>, ItemComptimeForError> {
    let extensions = edition
        .default_extensions()
        .with(blaze_zir::detect_blaze_extensions(source));
    let expanded = with alloc = alloc {
        expand_file_item_comptime_fors(source, edition.syntax, extensions)
    }?;
    Ok(ExpandedSource {
        inner: Covariant::new(expanded, alloc),
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::TextHead;
    use blaze_zir::{ItemIdx, ItemKind, extract_impl_receiver_name};

    use super::{ItemComptimeForError, ZirSlab, expand_source_item_comptime_fors};
    use crate::front2::inspect::{
        BLAZE_EDITION, InspectError, InspectOpts, RUST_2024, inspect_source,
    };

    const NO_CORE_HEAD: &str = r#"#![feature(no_core, lang_items)]
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}
"#;

    fn collect_impl_receivers<'s>(slab: &'s ZirSlab) -> std::vec::Vec<(&'s str, [u8; 32])> {
        let view = slab.view();
        let mut out = std::vec::Vec::new();
        for i in 0..view.item_kind.len() {
            if view.item_kind[i] != ItemKind::Impl.byte() {
                continue;
            }
            if let Ok(idx_u32) = u32::try_from(i) {
                if let Some(receiver) = extract_impl_receiver_name(view, ItemIdx(idx_u32)) {
                    out.push((receiver, view.item_sig_hash[i]));
                }
            }
        }
        out
    }

    #[test]
    fn front2_expands_inline_type_list_and_solves_all_three_impls() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"#![feature(no_core, lang_items)]
#![no_core]

#[lang = "sized"]
trait Sized {}

trait OwnedMarker {}

comptime for T in [u8, u16, bool] {
    impl OwnedMarker for T {}
}

fn require_owned<T: OwnedMarker>(_v: T) {}

fn check_inline() {
    require_owned(1u8);
    require_owned(2u16);
    require_owned(true);
}
"#;

        let expanded = crate::must_ok(expand_source_item_comptime_fors(src, BLAZE_EDITION, alloc), "expand inline list");
        assert!(expanded.is_expanded());
        assert_eq!(expanded.expanded_block_count(), 1);
        assert_eq!(expanded.expanded_item_count(), 3);
        let slab = crate::must_some(expanded.slab(), "expanded ZirSlab");
        let impls = collect_impl_receivers(slab);
        assert_eq!(impls.len(), 3);
        assert_eq!(impls[0].0, "u8");
        assert_eq!(impls[1].0, "u16");
        assert_eq!(impls[2].0, "bool");
        assert_ne!(impls[0].1, impls[1].1);
        assert_ne!(impls[1].1, impls[2].1);

        // End-to-end through `front2::inspect::inspect_source`: trait solver proves all 3 expanded impls.
        let out = crate::must_ok(
            inspect_source(
                src,
                BLAZE_EDITION,
                Some("check_inline"),
                InspectOpts::default(),
                alloc,
                alloc,
            ),
            "front2 inspect_source must typecheck expanded inline impls",
        );
        assert_eq!(out.items.len(), 1);
        assert_eq!(out.items[0].name.as_str(), "check_inline");
    }

    #[test]
    fn front2_expands_prim_types_to_all_17_impls_and_refuses_unknown_lists() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut src = blaze_own::String::from_str_in(NO_CORE_HEAD, alloc);
        src.push_str(
            r#"
trait OwnedMarker {}

comptime for T in PRIM_TYPES {
    impl OwnedMarker for T {}
}

fn require_owned<T: OwnedMarker>(_v: T) {}

fn check_prims() {
    require_owned(());
    require_owned(true);
    require_owned('a');
    require_owned(1u8);
    require_owned(2i64);
    require_owned(1.0f32);
    require_owned(2.0f64);
}
"#,
        );

        let expanded = crate::must_ok(
            expand_source_item_comptime_fors(src.as_str(), BLAZE_EDITION, alloc),
            "expand PRIM_TYPES",
        );
        assert!(expanded.is_expanded());
        assert_eq!(expanded.expanded_item_count(), 17);
        let slab = crate::must_some(expanded.slab(), "expanded PRIM_TYPES slab");
        let impls = collect_impl_receivers(slab);
        assert_eq!(impls.len(), 17);
        assert_eq!(impls[0].0, "()");
        assert_eq!(impls[1].0, "bool");
        assert_eq!(impls[2].0, "char");
        assert_eq!(impls[16].0, "f64");

        let out = crate::must_ok(
            inspect_source(
                src.as_str(),
                BLAZE_EDITION,
                Some("check_prims"),
                InspectOpts::default(),
                alloc,
                alloc,
            ),
            "front2 inspect_source must typecheck all 17 PRIM_TYPES impls",
        );
        assert_eq!(out.items.len(), 1);
        assert_eq!(out.items[0].name.as_str(), "check_prims");

        // Unknown type list emits clean typed InspectError::ComptimeFor.
        let bad = r#"#![feature(no_core, lang_items)]
#![no_core]
#[lang = "sized"]
trait Sized {}
trait OwnedMarker {}
comptime for T in NO_SUCH_TYPES {
    impl OwnedMarker for T {}
}
fn main() {}
"#;
        let err = crate::must_err(
            inspect_source(bad, BLAZE_EDITION, Some("main"), InspectOpts::default(), alloc, alloc),
            "unknown type list must fail",
        );
        assert!(
            matches!(
                err,
                InspectError::ComptimeFor(ItemComptimeForError::UnknownTypeList { name })
                    if name == TextHead::of("NO_SUCH_TYPES")
            ),
            "unexpected error: {err}"
        );

        // Plain Rust 2024 leaves source untouched (Unchanged).
        let plain = "fn f() -> u8 { 1 }";
        let plain_res = crate::must_ok(expand_source_item_comptime_fors(plain, RUST_2024, alloc), "plain Rust succeeds");
        assert!(!plain_res.is_expanded());
        assert!(plain_res.expanded_text().is_none());
    }

    #[test]
    fn front2_hygienic_substitution_never_clobbers_substrings_or_field_names() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = r#"#![feature(no_core, lang_items)]
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

struct Holder {
    T: u8,
}

trait ToOwned {
    type Owned;
    fn read_field(&self, h: Holder) -> u8;
    fn clone_val(&self) -> Self::Owned;
}

comptime for T in [u8, u16] {
    impl Copy for T {}
    impl ToOwned for T {
        type Owned = T;
        fn read_field(&self, h: Holder) -> u8 {
            let built = Holder { T: h.T };
            built.T
        }
        fn clone_val(&self) -> T {
            *self
        }
    }
}

fn verify_hygiene() -> u16 {
    let h = Holder { T: 7u8 };
    let _a = ToOwned::read_field(&1u8, h);
    ToOwned::clone_val(&42u16)
}
"#;

        let expanded = crate::must_ok(expand_source_item_comptime_fors(src, BLAZE_EDITION, alloc), "expand hygienic file");
        assert_eq!(expanded.expanded_block_count(), 1);
        let text = crate::must_some(expanded.expanded_text(), "expanded text");
        assert!(text.contains("impl ToOwned for u8"), "{text}");
        assert!(text.contains("impl ToOwned for u16"), "{text}");
        assert!(text.contains("Holder { T: h.T }"), "{text}");
        assert!(text.contains("built.T"), "{text}");
        assert!(!text.contains("u8oOwned"), "{text}");

        let out = crate::must_ok(
            inspect_source(
                src,
                BLAZE_EDITION,
                Some("verify_hygiene"),
                InspectOpts::default(),
                alloc,
                alloc,
            ),
            "hygienic expanded impls must typecheck cleanly in front2",
        );
        assert_eq!(out.items.len(), 1);
        assert_eq!(out.items[0].name.as_str(), "verify_hygiene");
    }
}
