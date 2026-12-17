//! One body's blocks read as names (D189 step 4): [`BodyWorld`] is the crate's finished names
//! with the body's `BodyScope` on top, one [`World`] every path walk reads (crate::names). A
//! block's module is answered from the body's record (its scope, its chain, its place); every
//! other module of the crate from the crate's finished scopes; a module of another crate is not
//! held, so a walk into one stops with `Why::NotRead`, as [`OwnNames`] does (never another
//! layer's answer). Under `BlockScopes::Modules` the same modules are the crate's own and
//! [`OwnNames`] alone answers them: the two worlds answer one question about one block, so a
//! differential compares them (super::impl_table).

#![blaze::sans_io]

use blaze_id::{CrateItemKey, ItemKey};
use blaze_own::blaze_int::idx;
use blaze_own::Alloc;
use blaze_surface::{CrateRootBuilder, ItemKind, ModuleInfo, Namespace, ScopeBuilder};

use super::BodyScope;
use crate::items_record::ItemsRecordError;
use crate::items_record::buckets::{HeadNames, OwnNames};
use crate::names::{self, PathError, Resolved, TraitEntry, VariantHit, World, Written, variant_in};
use crate::resolve::{At, CrateNames};

/// The crate `krate`'s finished names with one body's blocks (`body`) on top.
#[derive(Clone, Copy)]
pub struct BodyWorld<'r, 'a> {
    pub krate: &'r CrateNames<'a>,
    pub body: &'r BodyScope<'a>,
}

impl<'r, 'a> BodyWorld<'r, 'a> {
    /// A module's place: the body's record's for a module its blocks made, else the crate's.
    fn info(&self, module: ItemKey) -> Option<ModuleInfo<&'a str>> {
        match self.body.solved.made.get(&module) {
            Some(m) => Some(m.info),
            None => self.krate.info(module),
        }
    }

    fn own(&self, key: ItemKey) -> bool {
        key.crate_prefix() == self.krate.key.prefix()
    }
}

impl<'r, 'a> World<&'a str> for BodyWorld<'r, 'a> {
    type Scope<'w>
        = &'w ScopeBuilder<'a, &'a str>
    where
        Self: 'w;
    type Root<'w>
        = &'w CrateRootBuilder<'a, &'a str>
    where
        Self: 'w;

    fn scope(&self, module: ItemKey) -> Option<&ScopeBuilder<'a, &'a str>> {
        match self.body.scope(module) {
            Some(s) => Some(s),
            None => self.krate.done.get(&module).map(|r| &r.scope.0),
        }
    }

    fn chain(&self, module: ItemKey) -> Option<&[ItemKey]> {
        match self.body.solved.chains.get(&module) {
            Some(chain) => Some(chain.as_slice()),
            None => self.krate.chains.get(&module).map(|c| c.as_slice()),
        }
    }

    fn root_of(&self, key: ItemKey) -> Option<&CrateRootBuilder<'a, &'a str>> {
        self.own(key).then_some(&self.krate.crate_root.0)
    }

    fn root(&self, krate: CrateItemKey) -> Option<&CrateRootBuilder<'a, &'a str>> {
        (krate == self.krate.key).then_some(&self.krate.crate_root.0)
    }

    fn variant(&self, owner: ItemKey, name: &'a str) -> Option<Option<VariantHit>> {
        let variants = match self.body.solved.tables.enums.get(&owner) {
            Some(v) => v,
            None => self.krate.tables.enums.get(&owner)?,
        };
        Some(variant_in(variants.as_slice(), name))
    }

    fn no_implicit_prelude(&self, module: ItemKey) -> bool {
        let Some(chain) = self.chain(module) else { return false };
        chain.iter().any(|m| self.info(*m).map_or(false, |info| info.no_implicit_prelude))
    }

    fn body_cut(&self, child: ItemKey) -> Option<u32> {
        self.body.cut.filter(|_| self.body.outermost.binary_search(&child).is_ok())
    }

    fn anonymous(&self, module: ItemKey) -> bool {
        match self.body.solved.made.get(&module) {
            Some(made) => made.origin.is_block(),
            None => self.krate.anonymous(module),
        }
    }
}

impl HeadNames for BodyWorld<'_, '_> {
    fn type_path(&self, module: ItemKey, written: Written<'_, &str>, alloc: Alloc<'_>) -> Result<Resolved, PathError> {
        // The records are read as of the segments' shorter borrow (as `OwnNames` reads its).
        fn walk<'s>(world: BodyWorld<'s, 's>, module: ItemKey, written: Written<'_, &'s str>, alloc: Alloc<'_>) -> Result<Resolved, PathError> {
            names::path(&world, module, Namespace::Types, written, alloc)
        }
        walk(*self, module, written, alloc)
    }

    fn item_kind(&self, key: ItemKey) -> Result<Option<ItemKind>, ItemsRecordError> {
        // An item the body's blocks declare: its kind is in the outline of the text it is in
        // (the crate's file, or an expansion the body's solve made).
        if let Some((it, at)) = self.body.solved.tables.texts.get(&key) {
            let outline = match *at {
                At::Expansion(call) => match self.body.solved.expansions.get(&call).and_then(|e| e.made) {
                    Some(made) => Some(&made.outline),
                    None => self.krate.outline_at(*at).map(|(_, outline)| outline),
                },
                At::File(_) => self.krate.outline_at(*at).map(|(_, outline)| outline),
            };
            return Ok(outline.and_then(|o| o.items().get(it.item.at())).map(|item| item.detail.kind()));
        }
        OwnNames(self.krate).item_kind(key)
    }
}

/// A scope read answered either from a body's freshly solved `ScopeBuilder` or from a persisted
/// `NamesRecord`'s `ScopeView` (D189 Step 2).
#[derive(Clone, Copy)]
pub enum RecordBodyScopeRead<'w, 'a> {
    Built(&'w ScopeBuilder<'a, &'a str>),
    View(blaze_surface::ScopeView<'a>),
}

impl<'w, 'a: 'w, 's> crate::names::ScopeRead<'w, &'s str> for RecordBodyScopeRead<'w, 'a> {
    fn get(self, ns: Namespace, name: &'s str) -> Result<Option<blaze_surface::Binding>, crate::names::Why> {
        Ok(match self {
            RecordBodyScopeRead::Built(s) => s
                .bindings
                .binary_search_by(|e| e.ns.cmp(&ns).then_with(|| e.name.cmp(name)))
                .ok()
                .and_then(|at| s.bindings.get(at).map(|e| e.binding)),
            RecordBodyScopeRead::View(v) => blaze_surface::ScopeView::get(&v, ns, name),
        })
    }

    fn globs(self) -> blaze_surface::Globs<'w> {
        match self {
            RecordBodyScopeRead::Built(s) => blaze_surface::Globs::of(&s.globs),
            RecordBodyScopeRead::View(v) => v.edges(),
        }
    }

    fn refused(self) -> Option<(ItemKey, blaze_surface::RefusedWhy)> {
        match self {
            RecordBodyScopeRead::Built(s) => <&ScopeBuilder<'a, &'a str> as crate::names::ScopeRead<'w, &'a str>>::refused(s),
            RecordBodyScopeRead::View(v) => blaze_surface::ScopeView::refused(&v),
        }
    }

    fn textual(self, child: Option<ItemKey>, name: &'s str) -> Option<(ItemKey, blaze_surface::MacroShapes)> {
        match self {
            RecordBodyScopeRead::Built(s) => {
                let end = match child {
                    None => s.textual.len(),
                    Some(c) => s.mark(c).map_or(0, |len| usize::try_from(len).unwrap_or(usize::MAX)),
                };
                s.textual.get(..end.min(s.textual.len())).unwrap_or(&[]).iter().rev().find(|d| d.name == name).map(|d| (d.def, d.shapes))
            }
            RecordBodyScopeRead::View(v) => <blaze_surface::ScopeView<'a> as crate::names::ScopeRead<'a, &'s str>>::textual(v, child, name),
        }
    }

    fn textual_prefix(self, len: u32, name: &'s str) -> Option<Option<(ItemKey, blaze_surface::MacroShapes)>> {
        match self {
            RecordBodyScopeRead::Built(s) => {
                let prefix = s.textual.get(..idx(len))?;
                Some(prefix.iter().rev().find(|d| d.name == name).map(|d| (d.def, d.shapes)))
            }
            RecordBodyScopeRead::View(v) => <blaze_surface::ScopeView<'a> as crate::names::ScopeRead<'a, &'s str>>::textual_prefix(v, len, name),
        }
    }

    fn marked(self, child: ItemKey) -> bool {
        match self {
            RecordBodyScopeRead::Built(s) => s.mark(child).is_some(),
            RecordBodyScopeRead::View(v) => blaze_surface::ScopeView::mark(&v, child).is_some(),
        }
    }

    fn each_trait(self, each: &mut dyn FnMut(TraitEntry<'w>)) {
        match self {
            RecordBodyScopeRead::Built(s) => <&ScopeBuilder<'a, &'a str> as crate::names::ScopeRead<'w, &'a str>>::each_trait(s, each),
            RecordBodyScopeRead::View(v) => <blaze_surface::ScopeView<'w> as crate::names::ScopeRead<'w, &'s str>>::each_trait(v, each),
        }
    }
}

/// Persisted-record analogue of [`BodyWorld`]: answers every module/item query from
/// `body`'s solved blocks on top of `host`'s `NamesRecord` + `ItemsRecord` (D189 Step 2).
#[derive(Clone, Copy)]
pub struct RecordBodyWorld<'r, 'a> {
    pub host: &'r crate::resolve::RecordHost<'a>,
    pub body: &'r BodyScope<'a>,
}

impl<'r, 'a> RecordBodyWorld<'r, 'a> {
    fn own(&self, key: ItemKey) -> bool {
        key.crate_prefix() == self.host.names.key().prefix()
    }
}

impl<'r, 'a, 's> World<&'s str> for RecordBodyWorld<'r, 'a> {
    type Scope<'w>
        = RecordBodyScopeRead<'w, 'a>
    where
        Self: 'w;
    type Root<'w>
        = blaze_surface::CrateRootView<'a>
    where
        Self: 'w;

    fn scope(&self, module: ItemKey) -> Option<Self::Scope<'_>> {
        match self.body.scope(module) {
            Some(s) => Some(RecordBodyScopeRead::Built(s)),
            None => self.host.names.scope(module).map(RecordBodyScopeRead::View),
        }
    }

    fn chain(&self, module: ItemKey) -> Option<&[ItemKey]> {
        match self.body.solved.chains.get(&module) {
            Some(chain) => Some(chain.as_slice()),
            None => self.host.names.chain(module),
        }
    }

    fn root_of(&self, key: ItemKey) -> Option<Self::Root<'_>> {
        self.own(key).then(|| self.host.names.crate_root())
    }

    fn root(&self, krate: CrateItemKey) -> Option<Self::Root<'_>> {
        (krate == self.host.names.key()).then(|| self.host.names.crate_root())
    }

    fn variant(&self, owner: ItemKey, name: &'s str) -> Option<Option<VariantHit>> {
        if let Some(v) = self.body.solved.tables.enums.get(&owner) {
            return Some(
                v.as_slice()
                    .iter()
                    .find(|v| v.name == name)
                    .map(|v| VariantHit { key: v.key, record: v.record }),
            );
        }
        Some(self.host.names.variants(owner)?.find(name))
    }

    fn no_implicit_prelude(&self, module: ItemKey) -> bool {
        let Some(chain) = self.chain(module) else { return false };
        chain.iter().any(|&m| match self.body.solved.made.get(&m) {
            Some(made) => made.info.no_implicit_prelude,
            None => self.host.names.no_implicit_prelude_here(m),
        })
    }

    fn body_cut(&self, child: ItemKey) -> Option<u32> {
        self.body.cut.filter(|_| self.body.outermost.binary_search(&child).is_ok())
    }

    fn anonymous(&self, module: ItemKey) -> bool {
        match self.body.solved.made.get(&module) {
            Some(made) => made.origin.is_block(),
            None => self.host.names.anonymous(module),
        }
    }
}

impl HeadNames for RecordBodyWorld<'_, '_> {
    fn type_path(&self, module: ItemKey, written: Written<'_, &str>, alloc: Alloc<'_>) -> Result<Resolved, PathError> {
        names::path(self, module, Namespace::Types, written, alloc)
    }

    fn item_kind(&self, key: ItemKey) -> Result<Option<ItemKind>, ItemsRecordError> {
        if let Some((it, at)) = self.body.solved.tables.texts.get(&key) {
            let outline = match *at {
                At::Expansion(call) => self.body.solved.expansions.get(&call).and_then(|e| e.made).map(|made| &made.outline),
                At::File(file) => self.host.files.get(idx(file)).map(|file| &file.outline),
            };
            if let Some(outline) = outline {
                return Ok(outline.items().get(it.item.at()).map(|item| item.detail.kind()));
            }
        }
        // The persisted item row already carries the kind for items in crate expansions.
        if let Some(row) = self.host.items.item(key)? {
            return Ok(Some(row.kind));
        }
        Ok(self.host.items.module(key)?.map(|_| ItemKind::Module))
    }
}
