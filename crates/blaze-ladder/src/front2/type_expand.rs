//! A signature's type with its type macros expanded: one home for lowering a type's own text
//! with every macro call in it expanded, for [`super::pattern_ty`]'s `macro_ty` (one type macro
//! in a type) and for `heads.rs` `fn_head` (a fn's whole return type when a macro is written
//! anywhere in it).
//!
//! A signature is lowered unexpanded, so a type macro in it is a [`lf::TypeRef::Macro`] node
//! whose type is known only after its expansion. The Reference ("Impl trait", "Abstract return
//! types") says each `impl Trait` in a function's return type is an opaque type of that
//! function, and a type macro's expansion is read as the type it writes ("Macros By Example":
//! "When a macro is invoked ... the macro expander ... transcribes" the matched rule's body "in
//! place of" the call), so `fn f() -> fut!(u8)` with `macro_rules! fut { ($t:ty) => { impl
//! Future<Output = $t> } }` is `fn f() -> impl Future<Output = u8>`, opaque 0 of `f`. The opaques
//! of a return type are therefore numbered over its EXPANSION ([`Expanded::impls`]).
//!
//! The expansion is a separate lowering with its own view: its type ids and ranges are its own
//! and are never compared with the item's ([`blaze_zir::body::ZirBodyView::site`] refuses a range of another
//! view; a type id carries no view, so callers keep each view's ids in their own list).

use std::format;
use std::vec::Vec;

use blaze_id::ItemKey as LibKey;
use blaze_zir::body::{ZirBody, ZirBodyView, form as lf};
use blaze_own::Alloc;
use blaze_surface::Range;

use crate::guarded::Covariant;

use super::body::{NoHost, with_expander};
use super::heads::CrateCfg;
use super::scoped::ScopedBy;
use super::source::NamesSource;
use super::types::{Why, return_impls};

/// A type's own text lowered with every macro call in it expanded, and the type it is.
pub(super) struct Expanded<'a, 't> {
    lowered: ZirBody<'a, 't>,
    /// The expanded type, in [`Expanded::view`].
    pub root: lf::TypeId,
    /// Origin-mark column built over `lowered.view().expanded` when any expansion token carried a
    /// mark (`$crate` / def-site hygiene); `None` (zero allocation) when unmarked.
    marks_bytes: Option<Covariant<'a, blaze_own::cap::Vec<u8>>>,
}

impl<'a, 't> Expanded<'a, 't> {
    /// The expansion's own view: [`Expanded::root`] and every type id from it are ids of this
    /// view alone.
    pub(super) fn view(&self) -> ZirBodyView<'_> {
        self.lowered.view()
    }

    /// Token marks over `self.view().expanded` for constant expressions written inside the
    /// expanded type (`$crate::N`, def-site hygiene). `None` when the expansion wrote no marked
    /// tokens.
    pub(super) fn expansion_marks(&self) -> Option<blaze_scope::crate_roots::TextMarks<'_>> {
        let bytes = self.marks_bytes.as_ref()?.as_slice();
        let text = self.lowered.view().expanded_text().ok()?;
        let (column, _) = blaze_expand::origin_column::OriginsRef::open(bytes).ok()?;
        Some(blaze_scope::crate_roots::TextMarks { text, column })
    }

    /// The expansion's `impl Trait` types in [`return_impls`]' order (preorder, left to right,
    /// an `impl` before those in its bounds' arguments), appended to `out`. An expansion that is
    /// no type, or that leaves a macro call, is refused naming `text` (the written type): a
    /// signature's type is expanded once, never again (bounded, as `macro_ty` was).
    pub(super) fn impls<A: core::alloc::Allocator>(&self, text: &str, r: Range, out: &mut Vec<lf::TypeId, A>) -> Result<(), Why> {
        let v = self.view();
        if let lf::TypeRef::Error = v.ty(self.root)? {
            return Err(Why::TypeMacro(format!("`{text}` (its expansion is no type)").into_boxed_str(), r));
        }
        if return_impls(&v, self.root, out)? {
            return Err(Why::TypeMacro(format!("`{text}` (a macro call its expansion leaves)").into_boxed_str(), r));
        }
        Ok(())
    }
}

/// The type written as `text` (a signature's type, read from its view) in module `module`, with
/// every macro call expanded at the textual position of the library item or member `owner`
/// using its crate's cfg and edition.
/// `r` is the written type's place in the item, for a refusal. The expansion is made in `alloc`.
pub(super) fn expand_type_text<'n, 'a, 't, S: NamesSource<'n>>(
    names: S,
    module: LibKey,
    owner: LibKey,
    text: &'t str,
    marks: Option<blaze_scope::crate_roots::TextMarks<'t>>,
    r: Range,
    alloc: Alloc<'a>,
) -> Result<Expanded<'a, 't>, Why> {
    let krate = names.crate_of(module).ok_or_else(|| Why::TypeMacro(format!("`{text}`: the crate of module {module:x} is not read").into_boxed_str(), r))?;
    let atoms = names.cfg_atoms(krate).ok_or_else(|| Why::TypeMacro(format!("`{text}`: the cfg of the crate of module {module:x} is not read").into_boxed_str(), r))?;
    let edition = names.edition_of(krate).ok_or_else(|| Why::TypeMacro(format!("`{text}`: the edition of the crate of module {module:x} is not read").into_boxed_str(), r))?;
    let scoped = ScopedBy { names, module, prepared: None, blocks: None }.with_owner(owner);
    // Each word of the type keeps the mark the item's text gives it (drive.md, "A token keeps
    // its mark"; blaze-zir `lower_type_text_expanding_marked`): a macro call's path is read
    // where its first word's mark says (pin-project-lite's `pin_project!` writes
    // `$crate::__pin_project_make_proj_field_mut!(..)` in the calling crate, spelled `crate`
    // there), and so is every path of the expansion made of words the call's input passed on
    // (objc2's `define_class!` writes `$crate::__fallback_if_not_set! { (<NSView as
    // $crate::ClassType>::__SubclassingType) (..) }`: the expansion's `crate::ClassType` is
    // objc2's). The expansion's view holds those marks (`ZirBodyView::mark_of_path`), which its reader
    // (pattern_ty.rs `macro_ty`, heads.rs `fn_head`) resolves by.
    let marked = match marks {
        // A type written in a file: no word of it carries a mark.
        None => None,
        Some(marks) => match blaze_zir::body::mark_site::ItemMarks::of(text, marks) {
            Ok(item) => Some(item),
            // The type is a copy out of an expansion its view lowered in place (a body's type
            // a call there wrote), not a slice of the item's text: its words' marks are that
            // view's own column, read by the view's paths (`ZirBodyView::mark_of_path`), and they do
            // not reach this copy. OWED: carry them (`ZirBodyView::marks_in` + `column_of_copy`, as
            // locals.rs does for a local item's copied text). Until then its words are read
            // unmarked, exactly as before this change.
            Err(blaze_scope::crate_roots::MarkMiss::NotInText { .. }) => None,
        },
    };
    let extensions = super::body_host::item_extensions(names, krate, owner);
    let mut cfg = CrateCfg::of(names, krate, atoms).for_parser();
    let lowered = with_expander(&scoped, NoHost(names.blaze_edition(krate)), alloc, |expand| {
        let lowered = match marked {
            Some(item) => blaze_zir::body::lower_type_text_expanding_marked_with_extensions(
                item, edition, extensions, &mut cfg, expand, alloc,
            ),
            None => blaze_zir::body::lower_type_text_expanding_with_extensions(
                text, edition, extensions, &mut cfg, expand, alloc,
            ),
        }
        .map_err(|e| Why::TypeMacro(format!("`{text}`: {e}").into_boxed_str(), r))?;
        // Recovery can still produce a type root after a refused nested call.
        if let Some(finding) = expand.findings().iter().find(|m| super::body::call_error(&m.why)) {
            return Err(Why::TypeMacro(format!("`{text}`: {}", finding.why).into_boxed_str(), r));
        }
        Ok(lowered)
    })?;
    let view = lowered.view();
    if let Some(diag) = view.diags().next() {
        let diag = diag?;
        let word = view.text_at(diag.range)?;
        let message = if diag.kind == lf::DiagKind::CapabilityInEffectRow {
            format!("CapabilityInEffectRow: runtime capability `{word}` belongs in `using (...)`")
        } else {
            format!("`{text}` expanded with {:?} at `{word}`", diag.kind)
        };
        return Err(Why::TypeMacro(message.into_boxed_str(), r));
    }
    let root = view.type_root().ok_or_else(|| Why::TypeMacro(format!("`{text}` expanded to no type").into_boxed_str(), r))?;
    let marks_bytes = with alloc = alloc {
        lowered.view().expanded_marks().ok().flatten()
            .and_then(|(exp_str, marked)| blaze_zir::body::mark_site::column_of_copy(exp_str, &marked).ok())
            .map(|bytes| Covariant::new(bytes, alloc))
    };
    Ok(Expanded { lowered, root, marks_bytes })
}

#[cfg(test)]
mod tests {
    use super::{NamesSource, Range, expand_type_text};
    use crate::front2::tables::head_tests::{a, world_of};
    use crate::resolve::{Ns, Paths};

    #[test]
    fn signatures_and_members_expand_before_later_shadowing() {
        let (names, _, _) = world_of(r#"
            #![no_std]
            macro_rules! ty { () => { u8 } }
            pub fn early() -> ty!() { 0 }
            macro_rules! ty { () => { u16 } }
            pub trait T { fn member(&self) -> ty!(); }
            macro_rules! ty { () => { u32 } }
            pub fn late() -> ty!() { 0 }
        "#);
        let module = crate::must_some(names.root_module(0), "app module");
        let paths = Paths { names };
        let early = crate::must_ok(paths.path(module, false, &["early"], Ns::Value), "early").key;
        let late = crate::must_ok(paths.path(module, false, &["late"], Ns::Value), "late").key;
        let trait_key = crate::must_ok(paths.path(module, false, &["T"], Ns::Type), "trait").key;
        let mut member = None;
        assert!(names.each_member(trait_key, &mut |m| {
            if m.name == Some("member") {
                member = Some(m.key);
            }
        }));
        for (owner, expected) in [(early, "u8"), (crate::must_some(member, "member"), "u16"), (late, "u32")] {
            let x = crate::must_ok(expand_type_text(names, module, owner, "ty!()", None, Range::new(0, 5), a()), "type expansion");
            let v = x.view();
            let range = crate::must_ok(v.type_range(x.root), "root type range");
            assert_eq!(crate::must_ok(v.text_at(range), "expanded type").trim(), expected);
        }
    }
}
