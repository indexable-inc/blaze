//! What the path walk ([`super::path`]) reads of a module's scope and of a crate's root: two
//! small traits at the one seam where the working forms and the records meet (rule 78, a
//! strategy is a type parameter at one seam). A fresh solve's `Names` hands out its builders
//! (`&ScopeBuilder`, `&CrateRootBuilder`); a names record hands out views of its own bytes
//! (`ScopeView`, `CrateRootView`), made in O(1) with no allocation and searched in place (D114
//! rule 1). One walk reads both; the test in tests/names_inplace.rs holds their answers equal.
//!
//! NEVER COMPILED (lane d114a-inplace, 2026-11-16): inert until `mod seam;` is added to
//! names.rs by the wiring.

use blaze_id::ItemKey;
use blaze_own::blaze_int::idx;
use blaze_surface::{
    Binding, CrateRootBuilder, CrateRootHead, CrateRootView, DefKind, Globs, MacroShapes, Namespace, RefusedWhy, ScopeBuilder,
    ScopeError, ScopeView, Visibility,
};

use crate::facts::Name;
use crate::task::Variant;

/// A direct type binding's effect on trait lookup. An anonymous import has no
/// spelling to shadow, while even a private non-trait blocks a glob of its name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TraitEntry<'w> {
    Trait { name: Option<&'w str>, key: ItemKey, vis: Visibility },
    Shadow(&'w str),
}

impl<'w> TraitEntry<'w> {
    fn named(name: &'w str, binding: Binding) -> Self {
        if binding.def.kind == DefKind::Trait {
            Self::Trait { name: Some(name), key: binding.def.key, vis: binding.vis }
        } else {
            Self::Shadow(name)
        }
    }
}

/// A module's finished scope, as the walk reads it. `Copy`: a reference or a view.
pub trait ScopeRead<'w, N>: Copy {
    /// The module's own binding of `name` in `ns`.
    fn get(self, ns: Namespace, name: N) -> Result<Option<Binding>, super::Why>;
    /// Its glob edges, for a lookup through them.
    fn globs(self) -> Globs<'w>;
    /// Its first refused macro call and why.
    fn refused(self) -> Option<(ItemKey, RefusedWhy)>;
    /// The latest `macro_rules!` named `name` visible at the end of its textual scope (`None`)
    /// or at the `mod` line of `child`: the definition and its call shapes.
    fn textual(self, child: Option<ItemKey>, name: N) -> Option<(ItemKey, MacroShapes)>;
    /// The latest matching definition in the first `len` entries. Outer `None`
    /// means the sequence cannot supply that many definitions.
    fn textual_prefix(self, len: u32, name: N) -> Option<Option<(ItemKey, MacroShapes)>>;
    /// Whether it marks a place for a child module or body block.
    fn marked(self, child: ItemKey) -> bool;
    /// Direct type bindings and anonymous trait imports, in scope order.
    fn each_trait(self, each: &mut dyn FnMut(TraitEntry<'w>));
}

/// A crate's root record, as the walk reads it. `Copy`: a reference or a view.
pub trait RootRead<N>: Copy {
    fn head(self) -> CrateRootHead;
    /// The root module the extern prelude names `name`.
    fn extern_crate(self, name: N) -> Option<ItemKey>;
    /// Number of entries in the `#[macro_use]` prelude.
    fn macro_use_len(self) -> usize;
    /// The `i`th entry of the `#[macro_use]` prelude: its crate root and whether its allowlist
    /// admits `name`.
    fn macro_use(self, i: usize, name: N) -> Option<(ItemKey, bool)>;
    /// The `#[macro_export]` macro written in source named `name`.
    fn macro_export(self, name: N) -> Option<(ItemKey, MacroShapes)>;
}

/// A variant found by name: its key, and whether it is a record variant (a type only).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VariantHit {
    pub key: ItemKey,
    pub record: bool,
}

/// `name` among a working form's variants.
pub fn variant_in<N: Name>(variants: &[Variant<N>], name: N) -> Option<VariantHit> {
    variants.iter().find(|v| v.name.as_ref() == name.as_ref()).map(|v| VariantHit { key: v.key, record: v.record })
}

impl<'w, N: Name> ScopeRead<'w, N> for &'w ScopeBuilder<'_, N> {
    fn get(self, ns: Namespace, name: N) -> Result<Option<Binding>, super::Why> {
        Ok(ScopeBuilder::get(self, ns, name).copied())
    }

    fn globs(self) -> Globs<'w> {
        Globs::of(&self.globs)
    }

    fn refused(self) -> Option<(ItemKey, RefusedWhy)> {
        self.errors.iter().find_map(|e| match e {
            ScopeError::Refused { call, why, .. } => Some((*call, *why)),
            ScopeError::Import { .. } | ScopeError::Macro { .. } | ScopeError::ExternCrate { .. }
            | ScopeError::RestrictedNotAncestor { .. } | ScopeError::Duplicate { .. }
            | ScopeError::WiderReexport { .. } | ScopeError::Ambiguous { .. }
            | ScopeError::Inconsistent { .. } | ScopeError::RecursionLimit { .. } => None,
        })
    }

    fn textual(self, child: Option<ItemKey>, name: N) -> Option<(ItemKey, MacroShapes)> {
        let end = match child {
            None => self.textual.len(),
            Some(c) => self.mark(c).map_or(0, idx),
        };
        self.textual[..end.min(self.textual.len())].iter().rev().find(|d| d.name == name).map(|d| (d.def, d.shapes))
    }

    fn marked(self, child: ItemKey) -> bool {
        ScopeBuilder::mark(self, child).is_some()
    }

    fn textual_prefix(self, len: u32, name: N) -> Option<Option<(ItemKey, MacroShapes)>> {
        let prefix = self.textual.get(..idx(len))?;
        Some(prefix.iter().rev().find(|d| d.name == name).map(|d| (d.def, d.shapes)))
    }

    fn each_trait(self, each: &mut dyn FnMut(TraitEntry<'w>)) {
        for entry in self.bindings.iter() {
            if entry.ns == Namespace::Types {
                each(TraitEntry::named(entry.name.as_ref(), entry.binding));
            }
        }
        for anon in self.traits.iter() {
            each(TraitEntry::Trait { name: None, key: anon.def.key, vis: anon.vis });
        }
    }
}

impl<'w, N: Name> ScopeRead<'w, N> for ScopeView<'w> {
    fn get(self, ns: Namespace, name: N) -> Result<Option<Binding>, super::Why> {
        Ok(ScopeView::get(&self, ns, name.as_ref()))
    }

    fn globs(self) -> Globs<'w> {
        self.edges()
    }

    fn refused(self) -> Option<(ItemKey, RefusedWhy)> {
        ScopeView::refused(&self)
    }

    fn textual(self, child: Option<ItemKey>, name: N) -> Option<(ItemKey, MacroShapes)> {
        self.textual_before(child, name.as_ref()).map(|d| (d.def, d.shapes))
    }

    fn marked(self, child: ItemKey) -> bool {
        ScopeView::mark(&self, child).is_some()
    }

    fn textual_prefix(self, len: u32, name: N) -> Option<Option<(ItemKey, MacroShapes)>> {
        let defs = ScopeView::textual(&self);
        if idx(len) > defs.len() {
            return None;
        }
        Some(defs.take(idx(len)).filter(|d| d.name == name.as_ref()).last().map(|d| (d.def, d.shapes)))
    }

    fn each_trait(self, each: &mut dyn FnMut(TraitEntry<'w>)) {
        for entry in self.bindings() {
            if entry.ns == Namespace::Types {
                each(TraitEntry::named(entry.name, entry.binding));
            }
        }
        for anon in self.traits() {
            each(TraitEntry::Trait { name: None, key: anon.def.key, vis: anon.vis });
        }
    }
}

impl<'w, N: Name> RootRead<N> for &'w CrateRootBuilder<'_, N> {
    fn head(self) -> CrateRootHead {
        self.head
    }

    fn extern_crate(self, name: N) -> Option<ItemKey> {
        let at = self.extern_prelude.binary_search_by(|(n, _)| n.as_ref().cmp(name.as_ref())).ok()?;
        Some(self.extern_prelude[at].1)
    }

    fn macro_use_len(self) -> usize {
        self.macro_use.len()
    }

    fn macro_use(self, i: usize, name: N) -> Option<(ItemKey, bool)> {
        let entry = self.macro_use.get(i)?;
        Some((entry.root, entry.allows(name.as_ref())))
    }

    fn macro_export(self, name: N) -> Option<(ItemKey, MacroShapes)> {
        let at = self.macro_exports.binary_search_by(|(n, _, _)| n.as_ref().cmp(name.as_ref())).ok()?;
        let (_, key, shapes) = self.macro_exports[at];
        Some((key, shapes))
    }
}

impl<'w, N: Name> RootRead<N> for CrateRootView<'w> {
    fn head(self) -> CrateRootHead {
        CrateRootView::head(&self)
    }

    fn extern_crate(self, name: N) -> Option<ItemKey> {
        CrateRootView::extern_crate(&self, name.as_ref())
    }

    fn macro_use_len(self) -> usize {
        CrateRootView::macro_use_len(&self)
    }

    fn macro_use(self, i: usize, name: N) -> Option<(ItemKey, bool)> {
        self.macro_use_at(i, name.as_ref())
    }

    fn macro_export(self, name: N) -> Option<(ItemKey, MacroShapes)> {
        CrateRootView::macro_export(&self, name.as_ref())
    }
}
