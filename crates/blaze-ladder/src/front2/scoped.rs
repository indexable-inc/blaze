//! A body's macro calls resolved through a names source. [`ScopedBy`] applies the rules of
//! [`blaze_scope::body_macros::Scoped`] over [`NamesSource`], so a macro call in
//! a body or a signature expands the same over the solved names and over each crate's records.
//!
//! The rules are `Scoped`'s, unchanged (the Reference, "Macros By Example", Hygiene: "By
//! default, all identifiers referred to in a macro expansion are looked up as if they appeared
//! at the invocation site", with `$crate` the exception, "the crate where the macro was
//! defined"; a `macro` is def-site, its names resolved where it is written):
//! - a path the body writes: in the body's module;
//! - a path an expansion wrote: `$crate::m` in the crate the expansion's mark names; a path
//!   under an opaque mark (a `macro`'s) in the definition's module; every other path at the call
//!   site, the body's module, as a written one.
//!
//! [`NamesSource::body_macro_at`] bounds a body's textual lookup. It and
//! [`NamesSource::macro_at`] return the item the path names in
//! the macro namespace, its lowered source (a `macro_rules!`' or `macro`'s body, a builtin's
//! name, a proc macro's kind) and the defining crate's key, proc-macro key and edition. Over
//! records that is one walk through the names records and one macro row of the defining crate's
//! items record, whose body text is read from its file and checked against the row's digest.
//! The definition is then built by blaze-scope's `definition_of`, the one place a macro's source
//! becomes a definition (the names fill and `Names::macro_definition` build theirs there too).
//!
//! A `macro_rules!` or `macro` is lexed and compiled once per build, not at each call:
//! [`Prepares`] holds each by the key of the item that defines it.

use blaze_own::blaze_int::idx as u32_idx;
use blaze_expand::{DefAt, DefSite, Export, LocalInner, MacroDefinition, ProcKind};
use blaze_id::ItemKey;
use blaze_own::{Alloc, cap::Vec};
use blaze_scope::body_macros::{Prepares, macro_lookup_error};
use blaze_scope::names::Written;
use blaze_scope::prepares::Kept;
use blaze_scope::resolve::{MacroDefError, definition_of};
use blaze_scope::task::{MacroBody, MacroSrc};
use blaze_scope::{CallShape, PathKind};
use blaze_zir::body::by_name::{MacroNames, NoMacro, PathAt, Resolved};
use blaze_zir::body::expand::MacroLookupError;
use blaze_zir::body::scope_origin::CallAt;

use crate::guarded::{Guarded, guard};

use super::source::NamesSource;

pub(super) const FORBIDDEN_MACRO: &str = "MacrosForbiddenInBlazeEdition";

/// The macro names of one module, from the source `S`.
pub struct ScopedBy<'d, 'n: 'd, S> {
    /// The source; every definition built from it lives for `'n` (the command's).
    pub names: S,
    /// The module the body is in. The `macro_rules!` the body itself writes are in textual
    /// scope before any of these names: the lowering's driver hands them to each call.
    pub module: ItemKey,
    /// The definitions prepared so far, shared by every body over `names`; `None` prepares a
    /// definition at each call (a signature's type macro, which has no place to keep them).
    pub prepared: Option<&'d Prepares<'n>>,
    /// The body's blocks as the names library made them modules ([`body_blocks`]). A call-site
    /// path is read in the innermost block around its call: a block of the body's text
    /// ([`BlockModules::hand_module`]) or a block an expansion wrote
    /// ([`BlockModules::expansion_module`]). That block's module declares the block's items
    /// (blaze-scope blocks.rs, expanded_blocks.rs) and reaches the blocks around it and the
    /// module through its `use super::*`. `None` for a text with no block of the names library
    /// (a signature, a local item's own body).
    pub blocks: Option<&'d dyn BlockModules>,
}

/// A body's blocks as the names library made them modules. For the body's own text: the scan
/// of the text and each scanned block's module (blaze-scope `blocks::block_modules`, as front2
/// locals.rs `Locals::keep` names them). For the expansions lowered in it: each expansion's
/// blocks, keyed by front2 scope_table.rs `expanded`, the one derivation the body's scope
/// table uses too. An expansion's blocks are read once, at the first call that needs them.
pub struct BodyBlocks<'a> {
    krate: blaze_id::CrateItemKey,
    nested: blaze_zir::nested::Nested<'a>,
    hand: super::scope_table::OwnedHandBlocks<'a>,
    read: core::cell::RefCell<ReadExpansions<'a>>,
    alloc: Alloc<'a>,
}

/// The expansions a [`BodyBlocks`] has read, by index: each one's blocks and the place of its
/// text (its start and length) when read. The lowering appends expansions and never changes
/// one, so an entry stays true. A place that no longer matches means another lowering, and
/// every entry is read again.
struct ReadExpansions<'a> {
    made: Guarded<'a, Vec<Option<super::scope_table::Expanded<'a>>>>,
    at: Guarded<'a, Vec<Option<(u32, u32)>>>,
}

/// Why a call-site path in a block an expansion wrote is not read, while the names library
/// filed no module for that block. The block's call is no statement call of a block the
/// library filed: an expression call outside every block of the item, or a call whose writer
/// is unfiled too.
const UNFILED_BLOCK: &str = "the block declares items or holds statement calls, and the names library filed no module for it (its macro call is no statement call of a block the library filed), so a name it binds cannot be read";

/// The body's blocks for `text`, the whole text of the names library's item or member `body`
/// of the crate `krate`: the same scan of the same text the library made its block modules
/// from, so the same keys. A text whose scan does not end whole has none (`None`): its blocks
/// are not the library's either.
pub fn body_blocks<'a>(krate: blaze_id::CrateItemKey, body: ItemKey, text: &str, alloc: Alloc<'a>) -> Option<BodyBlocks<'a>> {
    let nested = with alloc = alloc { blaze_zir::nested::scan(text) };
    if nested.end != blaze_zir::nested::NestedEnd::Whole {
        return None;
    }
    let hand = super::scope_table::OwnedHandBlocks::library(krate, body, &nested, alloc);
    Some(body_blocks_from(krate, nested, hand, alloc))
}

/// [`body_blocks`] from an already-scanned `nested` and mapped `hand` block modules (used for both
/// direct library bodies and head-level anonymous constants mapped onto their enclosing item).
pub fn body_blocks_from<'a>(
    krate: blaze_id::CrateItemKey,
    nested: blaze_zir::nested::Nested<'a>,
    hand: super::scope_table::OwnedHandBlocks<'a>,
    alloc: Alloc<'a>,
) -> BodyBlocks<'a> {
    let read = ReadExpansions { made: guard(Vec::new(), alloc), at: guard(Vec::new(), alloc) };
    BodyBlocks { krate, nested, hand, read: core::cell::RefCell::new(read), alloc }
}

/// The questions [`ScopedBy`] asks of a body's blocks ([`BodyBlocks`]). It holds them
/// behind this trait because a [`BodyBlocks`] keeps the expansions it has read in a cell, so
/// its lifetime is invariant, and a `&'d BodyBlocks<'d>` of a body's local could not be
/// borrowed for as long as its own lifetime.
pub trait BlockModules {
    /// The item's or member's key for reading its module's textual mark.
    fn body_key(&self) -> Option<ItemKey> {
        None
    }

    /// The module of the innermost block of the body's text holding the call written at
    /// `call` (item-relative) that the names library made a module. `None` when no such block
    /// holds the call.
    fn hand_module(&self, call: blaze_surface::Range) -> Option<ItemKey>;

    /// The module of the innermost block an expansion wrote that holds the body call at `call`
    /// (a range of `expansions.text`). `Ok(None)` when no such block holds it.
    fn expansion_module(&self, expansions: blaze_zir::body::Expansions<'_>, call: blaze_surface::Range) -> Result<Option<ItemKey>, &'static str>;
}

impl BlockModules for BodyBlocks<'_> {
    fn body_key(&self) -> Option<ItemKey> {
        match &self.hand {
            super::scope_table::OwnedHandBlocks::Library { body, .. } => Some(*body),
            super::scope_table::OwnedHandBlocks::Mapped { .. } => None,
        }
    }

    /// The module of the innermost block of the body's text holding the call written at
    /// `call` (item-relative) that the names library made a module: the last in text order of
    /// those that hold it, since a block inside another opens after it. `None` when no block
    /// holds the call.
    fn hand_module(&self, call: blaze_surface::Range) -> Option<ItemKey> {
        self.nested.blocks.iter().zip(self.hand.as_ref().modules.iter()).filter(|(b, m)| m.is_some() && b.open < call.start && call.end <= b.close).last().and_then(|(_, m)| *m)
    }

    /// The module of the innermost block an expansion wrote that holds the body call at `call`
    /// (a range of `expansions.text`), walking out from the call through each block around it
    /// and then each expansion's call. `Ok(None)` when the walk reaches the body's own text
    /// first: the written call's block is read ([`Self::hand_module`]).
    ///
    /// The Reference, "Statements", "Item declarations": "Declaring an item within a statement
    /// block restricts its scope to the block containing the statement." A block an expansion
    /// wrote is a block like any other, and item names are not hygienic ("Macros By Example",
    /// "Hygiene": only "loop labels, block labels, and local variables are looked up at the
    /// macro definition site"). So whichever text wrote a path, the block holding it is
    /// decided by where the path stands.
    ///
    /// A block that would hold a module and holds none is refused by name
    /// ([`UNFILED_BLOCK`]). A block the library did not write (no item, no call) binds
    /// nothing, and the walk goes on to the block around it.
    fn expansion_module(&self, expansions: blaze_zir::body::Expansions<'_>, call: blaze_surface::Range) -> Result<Option<ItemKey>, &'static str> {
        let Some((mut e, mut at)) = expansions.holding(call.start) else { return Ok(None) };
        let mut read = self.read.try_borrow_mut().map_err(|_| "the body's expansion blocks were asked while they were being read")?;
        self.read_chain(&mut read, expansions, e)?;
        // Each step goes to an earlier expansion (a call is read before the expansion it
        // makes), so the walk takes at most one step per expansion.
        for _ in 0..=expansions.len() {
            let one = read.made.0.get(u32_idx(e)).and_then(|m| m.as_ref()).ok_or("an expansion of the chain was not read")?;
            let nested = &one.blocks.nested;
            let pos = at.checked_add(blaze_scope::expanded_blocks::WRAP_OPEN).ok_or("an expansion position exceeds u32")?;
            // The innermost block holding the call: the last in text order of those holding it.
            let mut b = nested.blocks.iter().rposition(|blk| blk.open < pos && pos < blk.close).map(u32::try_from).transpose().map_err(|_| "an expansion block index exceeds u32")?;
            // Block 0 stands for the calling block (expanded_blocks.rs `wrapped`), whose names
            // are the writer's, read after this loop.
            while let Some(i) = b.filter(|i| *i != 0) {
                if one.blocks.ordinals.get(u32_idx(i)).copied().flatten().is_some() {
                    match one.modules.as_slice().get(u32_idx(i)).copied().flatten() {
                        Some(module) => return Ok(Some(module)),
                        None if binds(nested, i) => return Err(UNFILED_BLOCK),
                        None => {}
                    }
                }
                b = nested.blocks.get(u32_idx(i)).and_then(|blk| blk.parent);
            }
            match expansions.call_at(e).ok_or("an expansion's call is not in the body's text")? {
                CallAt::Item { .. } => return Ok(None),
                CallAt::Expansion { expansion, start } => {
                    e = expansion;
                    at = start;
                }
            }
        }
        Err("an expansion's chain of calls does not reach the body's text")
    }
}

impl<'a> BodyBlocks<'a> {
    /// These blocks as [`ScopedBy::blocks`] holds them.
    pub fn modules(&self) -> &dyn BlockModules {
        self
    }

    /// Reads the blocks of expansion `e` and of every expansion whose text holds a call of
    /// the chain to it, writers first, each once.
    fn read_chain(&self, read: &mut ReadExpansions<'a>, expansions: blaze_zir::body::Expansions<'_>, e: u32) -> Result<(), &'static str> {
        let place = |j: u32| -> Option<(u32, u32)> { Some((*expansions.starts.get(u32_idx(j))?, u32::try_from(expansions.text(j)?.len()).ok()?)) };
        // An entry read from another lowering's expansions: read all again.
        let mut stale = false;
        for (j, p) in read.at.0.iter().enumerate() {
            let j = u32::try_from(j).map_err(|_| "an expansion index exceeds u32")?;
            if p.is_some() && *p != place(j) {
                stale = true;
                break;
            }
        }
        if stale {
            read.made.0.clear();
            read.at.0.clear();
        }
        let wanted = u32_idx(e).checked_add(1).ok_or("an expansion index exceeds the address space")?;
        let additional = wanted.saturating_sub(read.made.0.len());
        if additional != 0 {
            with alloc = self.alloc {
                read.made.0.reserve(additional);
                for _ in 0..additional {
                    read.made.0.push(None);
                }
                read.at.0.resize(wanted, None);
            }
        }
        // The chain from `e` out to the body's text, innermost first.
        let mut chain = guard(Vec::new(), self.alloc);
        let mut j = e;
        for _ in 0..=expansions.len() {
            if read.made.0.get(u32_idx(j)).is_some_and(|m| m.is_some()) {
                break;
            }
            with alloc = self.alloc {
                chain.0.push(j);
            }
            match expansions.call_at(j).ok_or("an expansion's call is not in the body's text")? {
                CallAt::Item { .. } => break,
                CallAt::Expansion { expansion, .. } => j = expansion,
            }
        }
        for &j in chain.0.iter().rev() {
            let one = super::scope_table::expanded(self.krate, &self.nested, Some(self.hand.as_ref()), &expansions, j, read.made.0.as_slice(), self.alloc).map_err(|r| r.form())?;
            let made = read.made.0.as_mut_slice().get_mut(u32_idx(j)).ok_or("missing expansion block slot")?;
            let at = read.at.0.as_mut_slice().get_mut(u32_idx(j)).ok_or("missing expansion position slot")?;
            *made = Some(one);
            *at = place(j);
        }
        Ok(())
    }
}

/// Whether block `b` of an expansion's scan binds a name: an item declared in it (any kind,
/// `use` too), or a statement call, whose expansion may declare one. An expression call's
/// items are its own expansion's.
fn binds(nested: &blaze_zir::nested::Nested<'_>, b: u32) -> bool {
    nested.items.iter().any(|i| i.block == b) || nested.calls.iter().any(|c| c.block == b && !c.expr)
}

/// A kept definition as this resolver answers it.
fn resolved<'d, 'a>(kept: Kept<'d>, library: bool) -> Resolved<'d, 'a>
where
    'd: 'a,
{
    // The item key can be shared by graphs with different sysroot slots.
    let def = kept.def();
    if def.is_library_macro() != library {
        return Resolved::Def(def.clone().with_library_macro(library));
    }
    match kept {
        Kept::Prepared(prepared) => Resolved::Prepared(prepared),
        Kept::Written(def) => Resolved::Def(def.clone()),
        Kept::Failed { def, error } => Resolved::Failed { def, error },
    }
}

pub struct AtOwner<'d, 'n: 'd, S> {
    scope: ScopedBy<'d, 'n, S>,
    owner: ItemKey,
}

impl<'d, 'n: 'd, S: NamesSource<'n>> ScopedBy<'d, 'n, S> {
    /// Attach the enclosing library item to a signature or a synthetic constant.
    /// A library body's own key takes precedence over this enclosing item.
    pub fn with_owner(self, owner: ItemKey) -> AtOwner<'d, 'n, S> {
        AtOwner { scope: self, owner }
    }

    fn resolve_at<'a>(&self, owner: Option<ItemKey>, path: &str, at: PathAt, kind: ProcKind, alloc: Alloc<'a>) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        let mut segments = guard(Vec::new(), alloc);
        with alloc = alloc {
            segments.0.extend_from_iter(path.split(|c: char| c == ':' || c.is_whitespace()).filter(|s| !s.is_empty()));
        }
        let absolute = path.trim_start().starts_with(':');
        let Some(&first) = segments.0.first() else { return Err(NoMacro::NotAPath) };
        if segments.0.iter().skip(1).any(|s| matches!(*s, "$crate" | "crate")) {
            return Err(NoMacro::NotAPath);
        }
        // Where the call's name is read, by its first token's mark: the one rule
        // (`blaze_zir::body::mark_site::site_of`). For a single-segment bare function-like macro call
        // emitted by a `#[macro_export(local_inner_macros)]` macro, resolve in the defining
        // crate (`$crate::name!`).
        let site = blaze_zir::body::mark_site::site_of(at.mark, first, absolute, self.module).map_err(NoMacro::Site)?;
        let local_inner_krate = match (kind, site.dollar_crate) {
            (ProcKind::FnLike, None) => blaze_zir::body::mark_site::local_inner_crate(at.mark, first, segments.0.len(), absolute),
            (ProcKind::FnLike, Some(_)) | (ProcKind::Attr | ProcKind::Derive, _) => None,
        };
        let (written_kind, rest) = match (absolute, site.dollar_crate, local_inner_krate) {
            (true, _, _) => (PathKind::Abs, 0),
            (false, Some(krate), _) => (PathKind::DollarCrate(krate), 1),
            (false, None, Some(krate)) => (PathKind::DollarCrate(krate), 0),
            (false, None, None) => match first {
                "crate" => (PathKind::Crate, 1),
                "self" => (PathKind::SelfMod, 1),
                "super" => {
                    let supers = segments.0.iter().take_while(|s| **s == "super").count();
                    (PathKind::Super(u8::try_from(supers).map_err(|_| NoMacro::NotAPath)?), supers)
                }
                _ => (PathKind::Plain, 0),
            },
        };
        for seg in segments.0.as_mut_slice().iter_mut().skip(rest) {
            *seg = seg.strip_prefix("r#").unwrap_or(seg);
        }
        let segments = segments.0.as_slice();
        let written = Written { kind: written_kind, segments: segments.get(rest..).ok_or(NoMacro::NotAPath)? };
        let shape = match kind {
            ProcKind::FnLike => CallShape::FnLike,
            ProcKind::Attr => CallShape::Attr,
            ProcKind::Derive => CallShape::Derive,
        };
        // A path read at the call site (no opaque mark, no `$crate`, no `local_inner_macros`) of a
        // call written in the body's text is read in the innermost written block around the call:
        // an `extern crate .. as` or `use` there binds its first segment (serde's derive writes
        // `extern crate serde as _serde; _serde::__require_serde_not_serde_core!();` in its
        // `const _` block). Every cell of that walk is the block module's (rule 21). Rust's
        // order is the walk's own (blaze-scope names.rs `lexical`): a one-segment name is read
        // first in textual scope, the block's `macro_rules!` and then each enclosing module's
        // (up to the mark of the child block or body), and only then as a
        // path from the block outward (its items, its `use super::*`, the preludes).
        // A call an expansion wrote inside a block of its own is read at that block first
        // (`PathAt::block`, `BlockModules::expansion_module`): proptest's `prop_assert!` writes
        // `extern crate alloc;` and `alloc::format!(..)` in one `if` block.
        let at_call = site.dollar_crate.is_none()
            && local_inner_krate.is_none()
            && !matches!(at.mark, Some(m) if m.transparency == blaze_expand::Transparency::Opaque);
        let module = match (at_call, at.block, at.written) {
            (true, Some(block), _) => block,
            (true, None, Some(call)) => self.blocks.and_then(|b| b.hand_module(call)).unwrap_or(site.module),
            (true, None, None) | (false, _, _) => site.module,
        };
        // Block walks already cross their parent's textual mark. A call made
        // directly in the enclosing module needs the body's own mark instead.
        let direct = at_call && module == self.module && written.kind == PathKind::Plain && written.segments.len() == 1;
        let body = self.blocks.and_then(|blocks| blocks.body_key()).or(owner);
        let found = match body {
            Some(key) if direct && key != module => {
                // A local item's library twin is declared in the block module.
                // Members use their container's module, supplied by the caller.
                let home = self.names.home_of(key).unwrap_or(module);
                self.names.body_macro_at(home, self.names.body_cut(home, key), written)
            }
            // A constant filed only under its module has no item mark.
            // Looking up that module's home would move the call to its parent.
            Some(_) | None => self.names.macro_at(module, written),
        }
        .map_err(|e| NoMacro::Names(macro_lookup_error(MacroDefError::Path(e))))?;
        // Reject forbidden named calls before consulting the shared preparation
        // cache. ZIR also forwards the caller's edition for body-local expansion.
        let edition = self.names.crate_of(self.module).and_then(|krate| self.names.blaze_edition(krate));
        let library = self.names.library_macros(found.krate);
        if blaze_expand::denies_rust_macros(edition) {
            let cause = match found.src.map(|src| src.body) {
                Some(MacroBody::Rules(_) | MacroBody::Macro2 { .. }) if library => None,
                Some(MacroBody::Rules(_)) => Some("the calling edition forbids `macro_rules!`"),
                Some(MacroBody::Macro2 { .. }) => Some("the calling edition forbids `macro`"),
                Some(MacroBody::Proc { .. }) => Some("the calling edition forbids procedural macros"),
                None if found.proc_key.is_some() => Some("the calling edition forbids procedural macros"),
                None | Some(MacroBody::BuiltinFn(_) | MacroBody::BuiltinDerive { .. } | MacroBody::BuiltinOther(_)) => None,
            };
            if let Some(cause) = cause {
                return Err(NoMacro::Names(MacroLookupError::Refused { category: FORBIDDEN_MACRO, cause }));
            }
        }
        let Some(src) = found.src else {
            // A procedural macro with no source row: its crate's runner, by the name it is
            // defined under. The last segment is that name unless a `use .. as` renamed it,
            // which the names do not record for a proc macro yet. The definition names the
            // crate by its RUNNER's key, as `definition_of` does (the runner knows a crate by
            // no other key); a crate no runner holds has no definition.
            let no_source = || NoMacro::Names(MacroLookupError::NoSource { krate: found.krate });
            let runner = found.proc_key.ok_or_else(no_source)?;
            let name = segments.last().copied().unwrap_or(first);
            let def_at = DefAt {
                site: DefSite { krate: runner, module: None },
                edition: found.edition,
                export: Export::Exported,
                local_inner: LocalInner::No,
                transparency: None,
            };
            return MacroDefinition::proc_macro(runner, kind, name, &[], def_at, alloc).map(Resolved::Def).map_err(|_| no_source());
        };
        // A `macro_rules!` or `macro` is prepared once, by its defining item's key.
        if let (Some(prepared), MacroBody::Rules(_) | MacroBody::Macro2 { .. }) = (self.prepared, src.body) {
            if let Some(kept) = prepared.get(found.def.key) {
                return Ok(resolved(kept, library));
            }
            let def = definition_of(src, found.crate_key, found.proc_key, found.edition, shape, prepared.alloc())
                .map_err(|note| NoMacro::Names(macro_lookup_error(MacroDefError::Refused(note))))?
                .with_library_macro(library);
            return Ok(resolved(prepared.keep(found.def.key, def), library));
        }
        let src: MacroSrc<'a> = src;
        definition_of(src, found.crate_key, found.proc_key, found.edition, shape, alloc)
            .map(|def| Resolved::Def(def.with_library_macro(library)))
            .map_err(|note| NoMacro::Names(macro_lookup_error(MacroDefError::Refused(note))))
    }
}

// A local expander may borrow this resolver for less than the prepared definitions live.
impl<'d, 'scope: 'd, 'n: 'scope, S: NamesSource<'n>> MacroNames<'d> for AtOwner<'scope, 'n, S> {
    fn resolve<'a>(&self, path: &str, at: PathAt, kind: ProcKind, alloc: Alloc<'a>) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        self.scope.resolve_at(Some(self.owner), path, at, kind, alloc)
    }

    fn local_site(&self) -> Option<DefSite> {
        self.scope.local_site()
    }

    fn expansion_block(&self, expansions: blaze_zir::body::Expansions<'_>, call: blaze_surface::Range) -> Result<Option<ItemKey>, &'static str> {
        self.scope.expansion_block(expansions, call)
    }
}

impl<'d, 'n: 'd, S: NamesSource<'n>> MacroNames<'d> for ScopedBy<'d, 'n, S> {
    fn resolve<'a>(&self, path: &str, at: PathAt, kind: ProcKind, alloc: Alloc<'a>) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        self.resolve_at(None, path, at, kind, alloc)
    }

    /// The crate of the body's module.
    fn local_site(&self) -> Option<DefSite> {
        let krate = self.names.crate_of(self.module)?;
        Some(DefSite { krate: self.names.crate_key(krate)?, module: None })
    }

    /// [`BlockModules::expansion_module`]; with no blocks of the names library (a signature, a
    /// local item's own body), none.
    fn expansion_block(&self, expansions: blaze_zir::body::Expansions<'_>, call: blaze_surface::Range) -> Result<Option<ItemKey>, &'static str> {
        match self.blocks {
            Some(blocks) => blocks.expansion_module(expansions, call),
            None => Ok(None),
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_id::{ContentId, CrateItemKey, ItemKey};
    use blaze_own::{Alloc, cap::String};
    use blaze_surface::Range;

    use blaze_scope::expanded_blocks::expansion_block_name;
    use blaze_scope::task::key_of;
    use crate::guarded::{Guarded, guard};

    use super::{BlockModules, UNFILED_BLOCK, body_blocks};

    #[test]
    fn a_blaze_body_refuses_a_macro_already_prepared_by_its_rust_dependency() {
        use crate::front2::body::{BodyError, lower_fn};
        use crate::front2::heads::Store;
        use crate::front2::keys::Keys;
        use blaze_scope::graph::{CrateId, Sysroot};
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_scope::task::Serial;
        use blaze_zir::body::by_name::{MacroNames, PathAt, Resolved};

        struct Files;
        impl<'a> SourceTexts<'a> for Files {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                match (krate, path) {
                    // The spelling of a standard macro grants no exemption.
                    (0, "/app/lib.rs") => Some("#![no_core]\npub fn f() -> u8 { dep::write!() }"),
                    (1, "/dep/lib.rs") => Some("#![no_core]\n#[macro_export]\nmacro_rules! write { () => { 7 } }"),
                    _ => None,
                }
            }
        }
        let implicit = |manifest| {
            let package = crate::must_ok(edition::PackageEdition::of_manifest(manifest), "known edition");
            blaze_unit_graph::implicit(package, &blaze_unit_graph::UnitKind::Lib)
        };
        let crates = [
            CrateInput {
                name: "app", key: CrateItemKey(key(b"app")), edition: blaze_surface::Edition::E2024,
                implicit: implicit("blaze-2026.11"), root: "/app/lib.rs", shown_from: "/app/",
                features: &[], deps: &[("dep", 1)], cfg: &[], script: None,
            },
            CrateInput {
                name: "dep", key: CrateItemKey(key(b"dep")), edition: blaze_surface::Edition::E2024,
                implicit: implicit("2024"), root: "/dep/lib.rs", shown_from: "/dep/",
                features: &[], deps: &[], cfg: &[], script: None,
            },
        ];
        let alloc = blaze_own::testing::heap().alloc();
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "test frame");
        let erased = blaze_own::Erased::new(&frame);
        let names = crate::must_ok(resolve_crates(&crates, Sysroot::default(), &Files, &Serial, erased.bump()), "resolve app and dep");
        let prepared = super::Prepares::new_in(erased.bump());
        let dep = super::ScopedBy { names: &names, module: crate::must_some(names.try_root(1), "dep root"), prepared: Some(prepared), blocks: None };
        assert!(matches!(
            dep.resolve("write", PathAt::default(), blaze_expand::ProcKind::FnLike, alloc),
            Ok(Resolved::Prepared(_))
        ));
        let (item, _, _) = crate::must_some(
            names.items(0).find(|(key, _, _)| names.item_text(*key).and_then(|row| row.name) == Some("f")),
            "app function",
        );
        let mut store = Store::new(None, &frame, alloc);
        let mut keys = Keys::new_in(alloc);
        match lower_fn(&names, prepared, &mut keys, &mut store, item) {
            Err(BodyError::Calls { errors, .. }) => assert!(errors.iter().any(|error| error.why.contains(super::FORBIDDEN_MACRO))),
            Err(other) => panic!("unexpected refusal: {other}"),
            Ok(_) => panic!("the Blaze caller expanded the Rust macro"),
        };

        // Give the same dependency the core slot, retaining the old cache as a control.
        let sysroot = Sysroot { core: Some(CrateId(1)), ..Sysroot::default() };
        let library = crate::must_ok(resolve_crates(&crates, sysroot, &Files, &Serial, erased.bump()), "resolve with core");
        let fresh = super::Prepares::new_in(erased.bump());
        for cache in [Some(prepared), None, Some(fresh)] {
            let app = super::ScopedBy { names: &library, module: crate::must_some(library.try_root(0), "app root"), prepared: cache, blocks: None };
            match app.resolve("dep::write", PathAt::default(), blaze_expand::ProcKind::FnLike, alloc) {
                Ok(Resolved::Def(def)) => assert!(def.is_library_macro()),
                Ok(Resolved::Prepared(p)) => assert!(p.def().is_library_macro()),
                Ok(Resolved::Failed { .. }) | Err(_) => panic!("core macro should resolve"),
            }
        }
    }

    fn key(s: &[u8]) -> ContentId {
        ContentId::of("blaze-ladder scoped test", s)
    }

    fn expansion_text<'a>(parts: &[&str], alloc: Alloc<'a>) -> Guarded<'a, String> {
        with alloc = alloc {
            let mut text = guard(String::with_capacity(parts.iter().map(|part| part.len()).sum()), alloc);
            for part in parts {
                text.0.push_str(part);
            }
            text
        }
    }

    /// The range of the `n`th occurrence of `s` in `text`.
    fn nth(text: &str, s: &str, n: usize) -> Range {
        let start = text.match_indices(s).nth(n).map(|(at, _)| at).unwrap_or_else(|| panic!("occurrence {n} of `{s}` in `{text}`"));
        let start = u32::try_from(start).unwrap_or(u32::MAX);
        Range::new(start, start + u32::try_from(s.len()).unwrap_or(u32::MAX))
    }

    /// A derive's `const _: () = { extern crate dep as _dep; _dep::m!(); impl .. };`: its block
    /// is written (a statement call, an impl), and a call inside it is read at the block's
    /// module, an inner block's call at the inner block's; a call outside every block at no
    /// block (the body's module: the control, the rule before blocks were read, for every
    /// call). A call in the impl's member `f` is in no block of this text: the scan does not
    /// read into an item (blaze-scope blocks.rs `a_block_with_an_impl_is_a_module`: the impl is
    /// copied whole), since `f`'s body is its own text, whose blocks are filed under `f`; the
    /// impl is an item of the constant's block, so that range answers the constant's block.
    /// (This test once asked that call to answer an inner module of this text: no module
    /// does, and none is wanted.)
    #[test]
    fn a_call_reads_its_innermost_written_block() {
        let text = "const _: () = { extern crate dep as _dep; _dep::m!(); impl T for U { fn f(&self) { { _dep::n!(); } } } { _dep::k!(); } };";
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(key(b"app"));
        let body = ItemKey(key(b"body"));
        let blocks = body_blocks(krate, body, text, alloc).unwrap_or_else(|| panic!("the text scans whole"));
        assert_eq!(blocks.modules().body_key(), Some(body));
        let nested = with alloc = alloc { blaze_zir::nested::scan(text) };
        let modules = blaze_scope::blocks::block_modules(krate, body, &nested, alloc);
        let outer = modules.first().copied().flatten().unwrap_or_else(|| panic!("the constant's block is written: {modules:?}"));
        assert_eq!(blocks.hand_module(nth(text, "_dep::m!();", 0)), Some(outer), "the call in the constant's block");
        assert_eq!(blocks.hand_module(nth(text, "const _", 0)), None, "a range outside every block is read at no block");
        let inner = blocks.hand_module(nth(text, "_dep::k!();", 0)).unwrap_or_else(|| panic!("the inner call is in a written block: {modules:?}"));
        assert_ne!(inner, outer, "the inner call reads its own block's module, not the constant's");
        assert!(modules.contains(&Some(inner)), "the inner call reads a written block's module: {modules:?}");
        assert_eq!(blocks.hand_module(nth(text, "_dep::n!();", 0)), Some(outer), "a call in the impl's member is read at the block the impl is an item of");
    }

    /// The module the names library files for the `ordinal`th written block of the expansion
    /// of the call keyed `call` (scope_table.rs, "The identities").
    fn expansion_block(krate: CrateItemKey, call: ItemKey, ordinal: u32) -> ItemKey {
        let alloc = blaze_own::testing::heap().alloc();
        key_of(krate, call, "mod", expansion_block_name(call, ordinal, alloc).as_str(), 0)
    }

    /// proptest 1.11.0's `prop_assert!` (sugar.rs:754-757), reduced: a statement call whose
    /// expansion writes `if x { extern crate dep as __d ; let _m = __d :: unit ! ( ) ; }`. The
    /// Reference, "Statements": "Declaring an item within a statement block restricts its
    /// scope to the block containing the statement". So `__d::unit!` in the `if` block is read
    /// at the module the names library filed for that block, which holds the `extern crate`.
    /// Twin: the same expansion's `__d :: unit ! ( )` after the block is in no block the
    /// expansion wrote (`Ok(None)`: the written call's block, where no `__d` is bound, and the
    /// call is refused there). Control: without the expansion's block, the call would be read
    /// at the written call's block (`hand_module`), which is another module.
    #[test]
    fn a_call_an_expansion_wrote_in_its_own_block_reads_that_block() {
        let item = "fn f(x: bool) { check!(x); }";
        let expansion = "if x { extern crate dep as __d ; let _m = __d :: unit ! ( ) ; } __d :: unit ! ( ) ;";
        let alloc = blaze_own::testing::heap().alloc();
        let text = expansion_text(&[item, expansion], alloc);
        let text = text.0.as_str();
        let krate = CrateItemKey(key(b"app"));
        let body = ItemKey(key(b"body"));
        let blocks = body_blocks(krate, body, item, alloc).unwrap_or_else(|| panic!("the item scans whole"));
        let written = nth(item, "check!(x)", 0);
        let calls = [written];
        let expansions = blaze_zir::body::Expansions { text, item_len: u32::try_from(item.len()).unwrap_or(u32::MAX), starts: &[0], calls: &calls };
        // The keys as the names library makes them: the fn's block, its statement call, the
        // call's `if` block (the expansion's first written block).
        let fn_block = blocks.hand_module(written).unwrap_or_else(|| panic!("the fn's block is written: it holds a statement call"));
        let call = key_of(krate, fn_block, "MacroCall", "", 0);
        let want = expansion_block(krate, call, 0);
        let inside = nth(text, "__d :: unit ! ( )", 0);
        let after = nth(text, "__d :: unit ! ( )", 1);
        assert_eq!(blocks.expansion_module(expansions, inside), Ok(Some(want)), "the path in the `if` block reads that block's module");
        assert_eq!(blocks.expansion_module(expansions, after), Ok(None), "the twin: the path after the block is in no block the expansion wrote");
        assert_ne!(Some(want), blocks.hand_module(written), "the control: the written call's block is another module");
        // Read again from the kept expansion: the same answer.
        assert_eq!(blocks.expansion_module(expansions, inside), Ok(Some(want)), "the second read answers the same");
    }

    /// Two expansions deep, as proptest's `prop_assert_eq!` calls `$crate::prop_assert!` inside
    /// `{{ let left = ..; .. }}`: the inner call is keyed under the module of the outer
    /// expansion's block that holds it, and the inner expansion's `if` block under that call.
    #[test]
    fn a_call_two_expansions_deep_reads_the_inner_expansions_block() {
        let item = "fn f(x: bool) { outer!(x); }";
        let first = "{ let left = x ; check ! ( left ) ; }";
        let second = "if left { extern crate dep as __d ; let _m = __d :: unit ! ( ) ; }";
        let alloc = blaze_own::testing::heap().alloc();
        let text = expansion_text(&[item, first, second], alloc);
        let text = text.0.as_str();
        let krate = CrateItemKey(key(b"app"));
        let body = ItemKey(key(b"body"));
        let blocks = body_blocks(krate, body, item, alloc).unwrap_or_else(|| panic!("the item scans whole"));
        let written = nth(item, "outer!(x)", 0);
        let calls = [written, nth(text, "check ! ( left )", 0)];
        let starts = [0, u32::try_from(first.len()).unwrap_or(u32::MAX)];
        let expansions = blaze_zir::body::Expansions { text, item_len: u32::try_from(item.len()).unwrap_or(u32::MAX), starts: &starts, calls: &calls };
        let fn_block = blocks.hand_module(written).unwrap_or_else(|| panic!("the fn's block is written"));
        let outer = key_of(krate, fn_block, "MacroCall", "", 0);
        let first_block = expansion_block(krate, outer, 0);
        let check = key_of(krate, first_block, "MacroCall", "", 0);
        let want = expansion_block(krate, check, 0);
        assert_eq!(blocks.expansion_module(expansions, nth(text, "__d :: unit ! ( )", 0)), Ok(Some(want)), "the path reads the inner expansion's `if` block");
        assert_eq!(blocks.expansion_module(expansions, calls[1]), Ok(Some(first_block)), "the inner call itself stands in the outer expansion's block");
    }

    /// A block an expansion wrote that declares an item, where the expansion's call is not
    /// filed by the names library (e.g. a nested argument call `outer!(check!(x))` that is
    /// neither a block call nor a top-level head call): refused by name, never read at an
    /// outer block, where the block's `__d` is not bound. Meanwhile a direct top-level `const`
    /// initializer call (`const C: () = check!(x);`) IS filed as a head call and resolves its
    /// block module.
    #[test]
    fn an_unfiled_expansion_block_that_binds_is_refused() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(key(b"app"));
        let body = ItemKey(key(b"body"));
        let item = "fn f(x: bool) { outer!(check!(x)); }";
        let expansion = "if x { extern crate dep as __d ; let _m = __d :: unit ! ( ) ; }";
        let text = expansion_text(&[item, expansion], alloc);
        let text = text.0.as_str();
        let blocks = body_blocks(krate, body, item, alloc).unwrap_or_else(|| panic!("the item scans whole"));
        let calls = [nth(item, "check!(x)", 0)];
        let expansions = blaze_zir::body::Expansions { text, item_len: u32::try_from(item.len()).unwrap_or(u32::MAX), starts: &[0], calls: &calls };
        assert_eq!(blocks.expansion_module(expansions, nth(text, "__d :: unit ! ( )", 0)), Err(UNFILED_BLOCK));

        let const_item = "const C: () = check!(x);";
        let const_text = expansion_text(&[const_item, expansion], alloc);
        let const_text = const_text.0.as_str();
        let const_blocks = body_blocks(krate, body, const_item, alloc).unwrap_or_else(|| panic!("the const scans whole"));
        let const_calls = [nth(const_item, "check!(x)", 0)];
        let const_expansions = blaze_zir::body::Expansions {
            text: const_text,
            item_len: u32::try_from(const_item.len()).unwrap_or(u32::MAX),
            starts: &[0],
            calls: &const_calls,
        };
        let head_mod = crate::must_some(const_blocks.hand.as_ref().head_module, "top-level const call must have a head module");
        let call_key = key_of(krate, head_mod, "MacroCall", "", 0);
        assert_eq!(
            const_blocks.expansion_module(const_expansions, nth(const_text, "__d :: unit ! ( )", 0)),
            Ok(Some(expansion_block(krate, call_key, 0))),
            "a top-level const initializer macro call is filed under the head calls module",
        );
    }

    /// `cfg_if!` (nybbles 0.4.8 `Nibbles::as_array`) expands through an attributed statement call
    /// `#[cfg(all(..))] $crate :: cfg_if ! { @ __temp_group .. }` whose `MACRO_CALL` range in
    /// body lowering starts at `$crate`, after the attribute, and whose expansion writes a
    /// `const { assert!(..); }` block. Both an attributed hand-written call and an attributed
    /// call inside an expansion must resolve to their filed block module, never `UNFILED_BLOCK`.
    #[test]
    fn an_attributed_statement_call_resolves_its_expansion_block() {
        let item = "fn as_array() { #[cfg(all())] outer!(); }";
        let first = "# [ cfg ( all ( ) ) ] $crate :: inner ! { }";
        let second = "const { assert ! ( true ) ; }";
        let alloc = blaze_own::testing::heap().alloc();
        let text = expansion_text(&[item, first, second], alloc);
        let text = text.0.as_str();
        let krate = CrateItemKey(key(b"app"));
        let body = ItemKey(key(b"body"));
        let blocks = body_blocks(krate, body, item, alloc).unwrap_or_else(|| panic!("the item scans whole"));
        // Body lowering places `MACRO_CALL` at the path (`outer!()`, `$crate :: inner ! { }`),
        // after any leading `#[cfg(..)]` attribute on the enclosing `MACRO_EXPR`.
        let written = nth(item, "outer!()", 0);
        let inner_call = nth(text, "$crate :: inner ! { }", 0);
        let calls = [written, inner_call];
        let starts = [0, u32::try_from(first.len()).unwrap_or(u32::MAX)];
        let expansions = blaze_zir::body::Expansions { text, item_len: u32::try_from(item.len()).unwrap_or(u32::MAX), starts: &starts, calls: &calls };
        let fn_block = blocks.hand_module(written).unwrap_or_else(|| panic!("the fn's block is written"));
        let outer = key_of(krate, fn_block, "MacroCall", "", 0);
        let inner = key_of(krate, outer, "MacroCall", "", 0);
        let want = expansion_block(krate, inner, 0);
        assert_eq!(blocks.expansion_module(expansions, nth(text, "assert ! ( true )", 0)), Ok(Some(want)));
    }
}
