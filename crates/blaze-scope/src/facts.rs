//! What the machine reads of the module it resolves: [`ScopeFacts`], and [`RecordFacts`], its
//! implementation over the item layer's records read through [`Items`].
//!
//! The values it hands back are blaze-surface's working forms ([`DeclsBuilder`],
//! [`CrateRootBuilder`], [`ModuleInfo`]), the one home of each: a record decodes losslessly
//! into its working form, and the machine reads only that.
//!
//! Reads of another module's scope are not here: the machine yields them as asks
//! ([`crate::Read`]) and takes their answers, so it never computes another module's scope.

use core::fmt;
use core::hash::Hash;

use blaze_id::{CrateItemKey, ItemKey};
use blaze_own::Alloc;
use blaze_surface::{
    CrateRootBuilder, DeclsBuilder, ExpandedDecls, Items, ModuleInfo, NotBuilt, SurfaceError,
};

use crate::guarded::{GuardedVec, guard};

/// What a name is to the machine: a small value that compares, orders and hashes. Its order
/// must be the order of the names' text, since a scope is sorted by it: `&str` (what
/// [`RecordFacts`] gives) orders by its text, and so do the tests' `&'static str`. Its text is
/// read where a rule names words of the language (the builtin types).
pub trait Name: Copy + Ord + Hash + fmt::Debug + AsRef<str> {}

impl<T: Copy + Ord + Hash + fmt::Debug + AsRef<str>> Name for T {}

/// Everything the machine reads of the module it resolves and of its crate, each a record
/// decoded into its working form in the facts' own allocator (which outlives the borrow of the
/// facts the working form is read under). A missing record is the [`SurfaceError`] naming it,
/// which the machine stops on. [`ScopeFacts::with_expansion`] passes `None` for a call that
/// has not been expanded yet.
pub trait ScopeFacts {
    type Name: Name;

    /// The module's place in its crate: the head of its own `ModuleDecls` record.
    fn module(&self, module: ItemKey) -> Result<ModuleInfo<Self::Name>, SurfaceError>;

    /// Walked declarations are named. Block renderers additionally supply the origin
    /// of their made modules, independently of the identifiers in the rendered text.
    fn module_with_origin(&self, module: ItemKey) -> Result<(ModuleInfo<Self::Name>, crate::blocks::ModuleOrigin), SurfaceError> {
        self.module(module).map(|info| (info, crate::blocks::ModuleOrigin::Named))
    }

    /// Borrow the module's own declarations from its `ModuleDecls` record.
    fn with_decls<R>(&self, module: ItemKey, f: impl FnOnce(&DeclsBuilder<'_, Self::Name>) -> R) -> Result<R, SurfaceError>;

    /// Depth of a call in a detached block whose creating expansion is outside
    /// this solve. Ordinary source text starts at depth zero.
    fn detached_call_depth(&self, _call: ItemKey) -> u32 {
        0
    }

    /// Borrow the crate's `CrateRoot` record.
    fn with_crate_root<R>(&self, krate: CrateItemKey, f: impl FnOnce(&CrateRootBuilder<'_, Self::Name>) -> R) -> Result<R, SurfaceError>;

    /// What the call's expansion adds to its module, or `None` while it is not expanded.
    fn with_expansion<R>(&self, call: ItemKey, f: impl FnOnce(Option<&ExpandedDecls<'_, Self::Name>>) -> R) -> Result<R, SurfaceError>;

    /// The helper attributes derive `derive` declares (`#[proc_macro_derive(D, attributes(h))]`),
    /// pushed to `out` in any order. The cells ask it only of a derive call that a one-segment
    /// attribute on its item follows (their helper scope). Facts that do not hold a derive's
    /// helpers refuse it by name, never answer "none".
    fn derive_helpers(&self, derive: ItemKey, out: &mut GuardedVec<'_, Self::Name>) -> Result<(), SurfaceError> {
        let _ = out;
        Err(NotBuilt { method: "derive_helpers", item: derive }.into())
    }

    /// The module's `mod` lines (each child, and whether it is `#[macro_use]`) pushed to `out`
    /// when the facts hold them without its text: a one-group solve's module tree record
    /// ([`crate::tree_record`]). Otherwise read `mods` through [`ScopeFacts::with_decls`].
    fn mod_lines(&self, module: ItemKey, out: &mut GuardedVec<'_, (ItemKey, bool)>) -> bool {
        let _ = (module, out);
        false
    }

    /// Whether `call` resolved to `def` provably cannot emit `Slot::Rules` (`macro_rules!`),
    /// `Slot::Mod(_, true)` (`#[macro_use] mod`), or any non-transparent item-position macro
    /// call into the calling fragment's textual scope. Default `false` (conservative).
    fn call_textual_transparent(&self, _call: ItemKey, _def: ItemKey) -> bool {
        false
    }
}

/// [`ScopeFacts`] over the records an [`Items`] reads: names are the records' string-table
/// text, borrowed for `'a`, and each record is decoded into `alloc`.
///
/// Where each fact comes from: [`ScopeFacts::module`] is the head of the module's own
/// `ModuleDecls` record (its crate, parent, name in the parent and `#[no_implicit_prelude]`,
/// written by the parent's `mod` line's task), [`ScopeFacts::with_decls`] that record's lists, and
/// [`ScopeFacts::with_crate_root`] the crate's `CrateRoot` record. An expansion has no record yet,
/// so [`ScopeFacts::with_expansion`] is [`NotBuilt`]: a module whose macro call resolves stops there
/// with that error, never on a guess that the call adds nothing.
pub struct RecordFacts<'a, 'b, I: Items> {
    pub items: &'a I,
    pub alloc: Alloc<'b>,
}

impl<'a, 'b, I: Items> RecordFacts<'a, 'b, I> {
    pub fn new_in(items: &'a I, alloc: Alloc<'b>) -> RecordFacts<'a, 'b, I> {
        RecordFacts { items, alloc }
    }
}

impl<'a, I: Items> ScopeFacts for RecordFacts<'a, '_, I> {
    type Name = &'a str;

    fn module(&self, module: ItemKey) -> Result<ModuleInfo<&'a str>, SurfaceError> {
        Ok(self.items.decls(module)?.info())
    }

    fn with_decls<R>(&self, module: ItemKey, f: impl FnOnce(&DeclsBuilder<'_, Self::Name>) -> R) -> Result<R, SurfaceError> {
        let view = self.items.decls(module)?;
        let decls = with alloc = self.alloc { guard(DeclsBuilder::from(&view), self.alloc) };
        Ok(f(&decls.0))
    }

    fn with_crate_root<R>(&self, krate: CrateItemKey, f: impl FnOnce(&CrateRootBuilder<'_, Self::Name>) -> R) -> Result<R, SurfaceError> {
        let view = self.items.crate_root(krate)?;
        let root = with alloc = self.alloc { guard(CrateRootBuilder::from(&view), self.alloc) };
        Ok(f(&root.0))
    }

    fn with_expansion<R>(&self, call: ItemKey, _f: impl FnOnce(Option<&ExpandedDecls<'_, Self::Name>>) -> R) -> Result<R, SurfaceError> {
        Err(NotBuilt { method: "expansion", item: call }.into())
    }
}
