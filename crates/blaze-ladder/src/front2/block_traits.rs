//! The traits in scope at each block of a body: the module's ([`super::body::Body::traits`])
//! and the traits the body's blocks bring in by `use` (named, `as _`, a glob) or declare
//! (`trait SpecWriteFmt { .. }` in core's `Write::write_fmt`: `Reader::declared`), each
//! block's inherited by the blocks inside it and by the bodies of items declared there.
//!
//! The Reference, "Use declarations" [items.use.intro]: "These declarations may appear in
//! modules and blocks, usually at the top." [items.use.as-underscore.intro]: "Items can be
//! imported without binding to a name by using an underscore with the form use path as _.
//! This is particularly useful to import a trait so that its methods may be used without
//! importing the trait's symbol". "Method call expressions": "Any of the methods provided by
//! a visible trait implemented by T. [..] Then all remaining methods in scope are looked up."
//!
//! tracing's `trace!`/`info!`/`debug!` write `use $crate::__macro_support::Callsite as _;` in
//! the block they expand to and then call `__CALLSITE.metadata()`; tempo_alloy writes `use
//! std::os::unix::fs::OpenOptionsExt;` inside a fn and calls `options.mode(0o600)`. Both are
//! method calls through a trait only a block imports.
//!
//! How each `use` row of a block ([`super::locals`]) is read: its path, at the body's module
//! (as [`super::world_paths`] reads a block's named import), after its first segment is taken
//! through the block imports around it (a named import's path stands for it; a block's
//! struct, enum, union or alias has only variants under it, never a trait). Then:
//! - a named or `as _` import: the trait its path names in the type namespace; a path that
//!   names no trait (a module, a type, a fn, a macro: asked in the value and macro namespaces
//!   too) brings none;
//! - a glob: the traits the names library's `traits_in_scope` gives at the glob's module (its
//!   own, its imports', its globs', its prelude's: the library reads a module's glob the same
//!   way, visibility aside); an enum's glob brings none.
//!
//! Refused by name, lazily, at the first method call in a block where the answer depends on
//! it ([`InScope::Refused`], the body's [`super::world_items::Gap::Local`]): a `use` whose path
//! does not resolve or resolves only in part ([`UNRESOLVED`], [`PARTIAL`]), a trait alias
//! imported ([`TRAIT_ALIAS`]) or declared ([`LOCAL_TRAIT_ALIAS`]), a trait declared in a
//! block whose block module the names library did not make or does not read it in
//! ([`LocalKind::unplaced`], [`LOCAL_TRAIT`]), a glob of something that is no module or enum ([`GLOB_NOT_MODULE`]), a glob
//! of a module whose prelude is larger than the body's ([`GLOB_LATER_EDITION`]: its prelude's
//! traits would be in scope here though the body's prelude has not them), a path through
//! another block's item that is no type or import ([`THROUGH_LOCAL`]), and import chains or
//! nesting past their bounds ([`CHAIN`], [`NESTING`]). Known difference, not refused: a glob
//! read at a body whose module is `#![no_implicit_prelude]` brings the glob module's prelude.

use blaze_id::ItemKey as LibKey;
use blaze_own::{Alloc, cap::Vec};
use blaze_scope::names::{Why as PathWhy, Written};
use blaze_scope::task::to_path_head;
use blaze_surface::{DefKind, Namespace, PathKind};
use blaze_typeck::ItemKey;

use super::glob_uses::GLOB;
use super::keys::checker_of;
use super::locals::{BodyLocals, LocalGap, LocalKind, LocalNs, Locals, Row};
use super::source::NamesSource;
use crate::guarded::{Covariant, dedup_sorted, guard};
use crate::resolve::{Kind, Paths};

/// The name a `use path as _;` row of a block is kept under: no identifier is it (it holds a
/// space), so [`Locals::find`] never answers it for a written name.
pub const UNDERSCORE: &str = "as _";

/// The most items a body is nested in (a fn in a block of a fn in a block ..) whose blocks'
/// imports are read for it (rule 18).
pub const MOST_NESTING: u32 = 64;

/// The most block imports one `use` path is taken through before its module reads it.
pub const MOST_CHAIN: u32 = 64;

pub const UNRESOLVED: &str = "a use declaration in a block whose path the names library does not resolve (the traits it brings into scope are not known)";
pub const PARTIAL: &str = "a use declaration in a block whose path the names library resolves only in part";
pub const TRAIT_ALIAS: &str = "a trait alias imported in a block (its traits' methods would be in scope there)";
pub const LOCAL_TRAIT: &str = "a trait declared in a block whose block's module does not read its name as a trait";
pub const LOCAL_TRAIT_ALIAS: &str = "a trait alias declared in a block (its traits' methods would be in scope there)";
pub const GLOB_NOT_MODULE: &str = "a glob use in a block of an item that is no module or enum";
pub const GLOB_LATER_EDITION: &str = "a glob use in a block of a module whose crate's edition has a larger prelude than the body's";
pub const THROUGH_LOCAL: &str = "a use declaration in a block whose path starts at a block's item that is no type or import";
pub const CHAIN: &str = "a use declaration in a block whose path goes through more block imports than the bound";
pub const NESTING: &str = "a body nested in more items than the bound, whose outer blocks' imports are not read";

/// One block's answer, as kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum At {
    /// `keys[start..end]`, sorted.
    Traits { start: usize, end: usize },
    Refused(LocalGap),
}

/// What [`BlockTraits::at`] answers for a block.
#[derive(Clone, Copy, Debug)]
pub enum InScope<'a> {
    /// The module's traits: the body's `traits`.
    Module,
    /// The block's own list (the module's and its imports'), sorted.
    Traits(&'a [ItemKey]),
    /// The block's traits are not known: the body's gap.
    Refused(LocalGap),
}

/// The traits in scope at each block of one body that differ from its module's.
pub struct BlockTraits {
    /// A block with no entry of its own; `None`: the module's.
    default: Option<At>,
    /// Sorted by block (`ScopeId`).
    scopes: Covariant<'static, Vec<(u32, At)>>,
    keys: Covariant<'static, Vec<ItemKey>>,
}

impl BlockTraits {
    /// Every block answers the module's traits.
    pub fn module(alloc: Alloc<'static>) -> BlockTraits {
        BlockTraits {
            default: None,
            scopes: Covariant::new(Vec::new(), alloc),
            keys: Covariant::new(Vec::new(), alloc),
        }
    }

    /// The traits in scope at block `scope` of the body.
    pub fn at(&self, scope: u32) -> InScope<'_> {
        let at = match self.scopes.binary_search_by_key(&scope, |e| e.0) {
            Ok(i) => self.scopes.as_slice().get(i).map(|row| row.1),
            Err(_) => self.default,
        };
        match at {
            None => InScope::Module,
            Some(At::Traits { start, end }) => InScope::Traits(self.keys.as_slice().get(start..end).unwrap_or_default()),
            Some(At::Refused(gap)) => InScope::Refused(gap),
        }
    }

    /// `own` is in scope in every block too (a member's own trait, [`super::own_trait`]): each
    /// kept list gets it, still sorted; lists shared by blocks stay shared.
    pub fn add(&mut self, own: ItemKey, alloc: Alloc<'static>) {
        with alloc = alloc {
            let mut keys = Covariant::new(Vec::new(), alloc);
            let mut scopes = Covariant::new(Vec::with_capacity(self.scopes.len()), alloc);
            // Old range to new, for each distinct range met.
            let mut moved = guard(Vec::<(usize, usize, usize, usize)>::new(), alloc);
            let mut redo = |at: At, keys: &mut Vec<ItemKey>| -> At {
                let At::Traits { start, end } = at else { return at };
                if let Some(&(_, _, s, e)) = moved.0.iter().find(|m| m.0 == start && m.1 == end) {
                    return At::Traits { start: s, end: e };
                }
                let s = keys.len();
                let old = self.keys.as_slice().get(start..end).unwrap_or_default();
                keys.extend_from_slice(old);
                if old.binary_search(&own).is_err() {
                    keys.push(own);
                    if let Some(added) = keys.as_mut_slice().get_mut(s..) {
                        added.sort_unstable();
                    }
                }
                let e = keys.len();
                moved.0.push((start, end, s, e));
                At::Traits { start: s, end: e }
            };
            let default = self.default.map(|d| redo(d, &mut keys));
            for &(s, at) in self.scopes.iter() {
                scopes.push((s, redo(at, &mut keys)));
            }
            self.default = default;
            self.scopes = scopes;
            self.keys = keys;
        }
    }
}

/// Whether `segment` is a path head the names library reads itself.
fn is_head(segment: &str) -> bool {
    matches!(segment, "self" | "super" | "crate" | "$crate")
}

/// Where a body is, for reading its blocks' imports.
struct Reader<'l, 'n, S> {
    names: S,
    locals: &'l Locals<'n>,
    module: LibKey,
}

impl<'l, 'n, S: NamesSource<'n>> Reader<'l, 'n, S> {
    fn gap(row: &Row<'_>, form: &'static str) -> LocalGap {
        LocalGap { item: row.key, form, range: row.range }
    }

    /// The traits `row`, an item of a block of the body `owner`, brings into scope there,
    /// appended to `out` (checker keys, unsorted).
    fn row(&self, owner: ItemKey, row: &Row<'n>, out: &mut Vec<ItemKey>) -> Result<(), LocalGap> using alloc: Alloc<'_> {
        match row.kind {
            LocalKind::Trait => return self.declared(row, out),
            LocalKind::Use => {}
            LocalKind::Fn | LocalKind::Const | LocalKind::Static | LocalKind::Struct | LocalKind::Enum | LocalKind::Union
            | LocalKind::TypeAlias | LocalKind::Impl | LocalKind::Mod | LocalKind::ExternBlock | LocalKind::ExternCrate
            | LocalKind::MacroRules | LocalKind::MacroDef | LocalKind::Other => return Ok(()),
        }
        // The path, its first segment taken through the block imports around the row.
        let mut abs = row.abs;
        // The mark of the path's first segment: the row's, or, once that segment is taken
        // through a block import, that import's (its path's first segment is first then).
        let mut first_mark = row.first_mark;
        let mut path = Covariant::new(Vec::new(), alloc);
        path.extend_from_slice(row.path);
        // Where the path is walked: the body's module, or the block module of the block `mod`
        // or `extern crate` its first segment names (the scope table's, `Row::module`).
        let mut at = self.module;
        let mut steps = 0u32;
        loop {
            let first = match path.first() {
                Some(&f) if !abs && !is_head(f) => f,
                Some(_) | None => break,
            };
            let Some(local) = self.locals.find(owner, Some(row.scope), first, LocalNs::Type) else { break };
            // The row's own statement binds the name (`use log::log;`): read at the module.
            if local.kind == LocalKind::Use && local.scope == row.scope && local.range == row.range {
                break;
            }
            match local.kind {
                LocalKind::Use if local.name != GLOB && local.name != UNDERSCORE => {
                    steps += 1;
                    if steps > MOST_CHAIN {
                        return Err(Self::gap(row, CHAIN));
                    }
                    let mut through = Covariant::new(Vec::new(), alloc);
                    through.extend_from_slice(local.path);
                    through.extend_from_slice(path.as_slice().get(1..).ok_or(Self::gap(row, UNRESOLVED))?);
                    path = through;
                    abs = local.abs;
                    first_mark = local.first_mark;
                }
                // A block's type: only its variants are under it, never a trait. A block's
                // trait: `use Tr as _;` names it, and it is in scope here already (its block
                // is this row's or one around it: [`Self::declared`]); its associated items
                // are no traits. A block's `mod` or `extern crate` may hold a trait: the path is
                // walked at the block's module, where it is an item (super::scope_table); one
                // whose block the library filed no module for is refused by name.
                LocalKind::Mod | LocalKind::ExternCrate => match local.module {
                    Some(m) => {
                        at = m;
                        break;
                    }
                    None => return Err(LocalGap { item: local.key, form: local.kind.unplaced(), range: row.range }),
                },
                k if k.in_block_module() => return Ok(()),
                LocalKind::Fn | LocalKind::Const | LocalKind::Static | LocalKind::Struct | LocalKind::Enum | LocalKind::Union
                | LocalKind::Trait | LocalKind::TypeAlias | LocalKind::Impl | LocalKind::Use | LocalKind::ExternBlock | LocalKind::MacroRules
                | LocalKind::MacroDef | LocalKind::Other => return Err(LocalGap { item: local.key, form: THROUGH_LOCAL, range: row.range }),
            }
        }
        let krate = self.names.crate_of(self.module).ok_or(Self::gap(row, UNRESOLVED))?;
        let krate_key = self.names.crate_key(krate).ok_or(Self::gap(row, UNRESOLVED))?;
        // A `$crate` (or an opaque `crate`) a macro wrote names the macro's crate, by its mark
        // (`Row::first_mark`): read as the names library reads a module's `use`.
        let (kind, skip) = to_path_head(abs, path.as_slice(), first_mark, krate_key);
        let w = Written { kind, segments: path.as_slice().get(skip..).ok_or(Self::gap(row, UNRESOLVED))? };
        if row.name == GLOB {
            return self.glob(row, w, krate, at, out);
        }
        let len = w.segments.len();
        match self.names.walk(at, Namespace::Types, w) {
            Ok(r) if r.consumed == len => match r.def.kind {
                DefKind::Trait => out.push(checker_of(r.def.key)),
                DefKind::Other => {
                    if let Ok(Kind::TraitAlias) = (Paths { names: self.names }).kind_of(r.def) {
                        return Err(Self::gap(row, TRAIT_ALIAS));
                    }
                }
                DefKind::Module | DefKind::Enum | DefKind::Macro(_) => {}
            },
            // `use E::V;`: the walk stops at the enum; a variant is no trait.
            Ok(r) if r.def.kind == DefKind::Enum && r.consumed + 1 == len => {}
            Ok(_) => return Err(Self::gap(row, PARTIAL)),
            // No type of the name: a fn, a const, a macro (`use tracing::info;`) brings no trait.
            // Nor does a type of the name that is not visible here: an import takes, in each
            // namespace, only a binding it may name (the Reference, "Use declarations"; "Visibility
            // and privacy"), so core's `mod poll_fn;` (private) beside `pub use
            // poll_fn::poll_fn;` leaves `use std::future::poll_fn;` (tokio's `Receiver::recv`)
            // the fn alone. The walk answers `Private` for that module at the last segment; when
            // no namespace resolves it either, the `use` is refused below as before.
            Err(e) if matches!(e.why, PathWhy::NotFound | PathWhy::Private) && e.at + 1 == len => {
                let value = self.names.walk(at, Namespace::Values, w).is_ok_and(|r| r.consumed == len);
                if !value && !self.names.walk(at, Namespace::Macros, w).is_ok_and(|r| r.consumed == len) {
                    return Err(Self::gap(row, UNRESOLVED));
                }
            }
            Err(_) => return Err(Self::gap(row, UNRESOLVED)),
        }
        Ok(())
    }

    /// The trait a block declares (`trait SpecWriteFmt { .. }` in core's `Write::write_fmt`),
    /// in scope in its block and the blocks inside it. The Reference, "Statements", "Item
    /// declarations": "Declaring an item within a statement block restricts its scope to the
    /// block containing the statement"; "Method call expressions": "Then all remaining methods
    /// in scope are looked up." It is an item of its block's module in the names library
    /// ([`LocalKind::in_block_module`], [`Row::module`]): its one key is the one the name
    /// solver answers for its name there, the key its head is made under and the impls of the
    /// block that name it are filed under, as for a module's trait. Refused by name: a block
    /// whose module the library did not make ([`LocalKind::unplaced`]), a trait alias
    /// ([`LOCAL_TRAIT_ALIAS`]), and a name the module does not read as a trait
    /// ([`LOCAL_TRAIT`]).
    fn declared(&self, row: &Row<'n>, out: &mut Vec<ItemKey>) -> Result<(), LocalGap> using alloc: Alloc<'_> {
        let Some(module) = row.module else { return Err(Self::gap(row, row.kind.unplaced())) };
        let segments = [row.name];
        let w = Written { kind: PathKind::Plain, segments: &segments };
        match self.names.walk(module, Namespace::Types, w) {
            Ok(r) if r.consumed == 1 => match r.def.kind {
                DefKind::Trait => {
                    out.push(checker_of(r.def.key));
                    Ok(())
                }
                DefKind::Other if matches!((Paths { names: self.names }).kind_of(r.def), Ok(Kind::TraitAlias)) => Err(Self::gap(row, LOCAL_TRAIT_ALIAS)),
                DefKind::Module | DefKind::Enum | DefKind::Macro(_) | DefKind::Other => Err(Self::gap(row, LOCAL_TRAIT)),
            },
            Ok(_) | Err(_) => Err(Self::gap(row, LOCAL_TRAIT)),
        }
    }

    /// The traits a glob row `use <w>::*;` brings into scope.
    fn glob(&self, row: &Row<'n>, w: Written<'_, &str>, krate: usize, at: LibKey, out: &mut Vec<ItemKey>) -> Result<(), LocalGap> using alloc: Alloc<'_> {
        let target = if w.segments.is_empty() {
            // `self::*`, `super::*`, `crate::*`: the module the head names. `self` and `super`
            // as the names library reads a path's head: a block's module is passed over (the
            // Reference, `paths.qualifiers.mod-self`, `paths.qualifiers.super`).
            match w.kind {
                PathKind::SelfMod => self.names.written_module(self.module, 0).map_err(|_| Self::gap(row, UNRESOLVED))?,
                PathKind::Crate => self.names.root_module(krate).ok_or(Self::gap(row, UNRESOLVED))?,
                PathKind::Super(n) => self.names.written_module(self.module, n).map_err(|_| Self::gap(row, UNRESOLVED))?,
                PathKind::Plain | PathKind::Abs | PathKind::DollarCrate(_) => return Err(Self::gap(row, UNRESOLVED)),
            }
        } else {
            let len = w.segments.len();
            match self.names.walk(at, Namespace::Types, w) {
                Ok(r) if r.consumed == len => match r.def.kind {
                    DefKind::Module => r.def.key,
                    DefKind::Enum => return Ok(()),
                    DefKind::Other | DefKind::Macro(_) | DefKind::Trait => return Err(Self::gap(row, GLOB_NOT_MODULE)),
                },
                Ok(_) => return Err(Self::gap(row, PARTIAL)),
                Err(_) => return Err(Self::gap(row, UNRESOLVED)),
            }
        };
        // A glob import `use target::*;` imports `target`'s own and glob-re-exported traits,
        // never `target`'s crate's implicit standard prelude — so an earlier-edition body
        // glob-importing from a later-edition crate (e.g. an Edition 2018 crate expanding
        // Edition 2021 `quote!`'s `use $crate::__private::ext::*;`) never leaks `target`'s
        // edition prelude into the body's scope.
        // Keep the importing side of the path walk. A local module is seen from
        // its declaring block. A `$crate` head changes the target alone.
        let traits = self.names.traits_exported_for(target, at, alloc).map_err(|_| Self::gap(row, UNRESOLVED))?;
        for &k in traits.iter() {
            out.push(checker_of(k));
        }
        Ok(())
    }

    /// The traits the rows of block `scope` of `body` and of every block around it bring in,
    /// appended to `out`; the innermost refusal, if any.
    fn chain(&self, owner: ItemKey, body: &BodyLocals<'n>, scope: u32, out: &mut Vec<ItemKey>) -> Option<LocalGap> using alloc: Alloc<'_> {
        let mut refused = None;
        let mut here = Some(scope);
        // A chain is at most as long as the body's blocks.
        for _ in 0..=body.parents.len() {
            let Some(h) = here else { break };
            for row in body.rows.iter().filter(|r| r.scope == h) {
                if let Err(g) = self.row(owner, row, out) {
                    refused = refused.or(Some(g));
                }
            }
            here = usize::try_from(h).ok().and_then(|i| body.parents.get(i)).copied().flatten();
        }
        refused
    }
}

/// Appends `list` to `keys` unless the last kept list is equal: its range.
fn keep_list(keys: &mut Vec<ItemKey>, last: &mut Option<(usize, usize)>, list: &[ItemKey]) -> At using alloc: Alloc<'_> {
    if let Some((s, e)) = *last {
        if keys.as_slice().get(s..e) == Some(list) {
            return At::Traits { start: s, end: e };
        }
    }
    let s = keys.len();
    keys.extend_from_slice(list);
    let e = keys.len();
    *last = Some((s, e));
    At::Traits { start: s, end: e }
}

/// The traits in scope at each block of the body `owner` (whose module is `module`, of crate
/// `krate`) whose list is not `module_traits` (sorted checker keys, the body's `traits`).
/// Every kept list is in `alloc`; the scratch too.
pub fn of<'n, S: NamesSource<'n>>(names: S, locals: &Locals<'n>, owner: ItemKey, module: LibKey, _krate: usize, module_traits: &[ItemKey], alloc: Alloc<'static>) -> BlockTraits {
    with alloc = alloc {
        collect(names, locals, owner, module, module_traits)
    }
}

fn collect<'n, S: NamesSource<'n>>(names: S, locals: &Locals<'n>, owner: ItemKey, module: LibKey, module_traits: &[ItemKey]) -> BlockTraits using alloc: Alloc<'static> {
    let mut out = BlockTraits::module(alloc);
    let body = locals.body(owner);
    if body.is_none() && locals.head(owner).is_none() {
        return out;
    }
    let reader = Reader { names, locals, module };
    // The base: the module's traits and those of the blocks around the body's item, when the
    // body is a local item's (its declaration's block, then each block and item outward).
    let mut base = Covariant::new(Vec::new(), alloc);
    base.extend_from_slice(module_traits);
    let mut base_refused: Option<LocalGap> = None;
    let mut cur = owner;
    let mut nested = 0u32;
    while let Some(h) = locals.head(cur) {
        nested += 1;
        if nested > MOST_NESTING {
            base_refused = base_refused.or(Some(LocalGap { item: h.lib, form: NESTING, range: h.range }));
            break;
        }
        if let Some(b) = locals.body(h.enclosing) {
            if let Some(g) = reader.chain(h.enclosing, b, h.scope, &mut base) {
                base_refused = base_refused.or(Some(g));
            }
        }
        cur = h.enclosing;
    }
    base.sort_unstable();
    dedup_sorted(&mut base);
    let mut last: Option<(usize, usize)> = None;
    out.default = match base_refused {
        Some(g) => Some(At::Refused(g)),
        None if base.as_slice() == module_traits => None,
        None => Some(keep_list(&mut out.keys, &mut last, base.as_slice())),
    };
    let Some(b) = body else { return out };
    // Each block's own rows, read once: `own[s]` is its range in `own_keys` and its refusal.
    let blocks = b.parents.len();
    let mut own_keys = Covariant::new(Vec::new(), alloc);
    let mut own = guard(Vec::with_capacity(blocks), alloc);
    for s in (0..=u32::MAX).take(blocks) {
        let start = own_keys.len();
        let mut refused = None;
        for row in b.rows.iter().filter(|r| r.scope == s) {
            if let Err(g) = reader.row(owner, row, &mut own_keys) {
                refused = refused.or(Some(g));
            }
        }
        own.0.push((start, own_keys.len(), refused));
    }
    // Each block's answer: `None` is the default's. A block that adds nothing answers as its
    // parent does.
    let mut answer = guard(Vec::with_capacity(blocks), alloc);
    let mut list = Covariant::new(Vec::new(), alloc);
    for (s, (&(start, end, refused), &parent)) in (0..=u32::MAX).zip(own.0.iter().zip(b.parents.iter())) {
        if start == end && refused.is_none() {
            match parent {
                None => {
                    answer.0.push(None);
                    continue;
                }
                Some(p) if p < s => {
                    if let Some(&a) = usize::try_from(p).ok().and_then(|i| answer.0.as_slice().get(i)) {
                        answer.0.push(a);
                        continue;
                    }
                }
                Some(_) => {}
            }
        }
        list.clear();
        list.extend_from_slice(base.as_slice());
        let mut refused = None;
        let mut here = Some(s);
        for _ in 0..=blocks {
            let Some(h) = here else { break };
            let Some(&(a, e, r)) = usize::try_from(h).ok().and_then(|i| own.0.as_slice().get(i)) else { break };
            let Some(keys) = own_keys.as_slice().get(a..e) else { break };
            list.extend_from_slice(keys);
            if refused.is_none() {
                refused = r;
            }
            here = usize::try_from(h).ok().and_then(|i| b.parents.get(i)).copied().flatten();
        }
        let a = match refused.or(base_refused) {
            Some(g) => Some(At::Refused(g)),
            None => {
                list.sort_unstable();
                dedup_sorted(&mut list);
                if list.as_slice() == base.as_slice() { None } else { Some(keep_list(&mut out.keys, &mut last, list.as_slice())) }
            }
        };
        answer.0.push(a);
    }
    for (s, a) in (0..=u32::MAX).zip(answer.0.iter()) {
        if let Some(a) = *a {
            if Some(a) != out.default {
                out.scopes.push((s, a));
            }
        }
    }
    out
}
