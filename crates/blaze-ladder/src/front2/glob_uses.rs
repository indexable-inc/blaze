//! A glob `use` declared in a block (`use Enum::*;`, `use self::Kind::*;`, `use super::*;`):
//! a name of the body is looked up through it lazily, by the questions a path through the
//! glob's module or enum asks ([`Paths::path`] over any [`NamesSource`], so it reads the same
//! over the solved names and over records).
//!
//! The Reference, "Use declarations": "Use declarations may appear in modules and blocks,
//! usually at the top."; "Glob imports": "The `*` character may be used as the last segment of
//! a `use` path to import all importable entities from the entity of the preceding segment."
//! and "Items and named imports are allowed to shadow names from glob imports in the same
//! namespace." "Name resolution" [names.resolution.expansion.imports.shadowing]: "Names
//! introduced via use declarations in an outer scope are shadowed by candidates in the same
//! namespace with the same name from an inner scope"; [..ambiguity.glob-vs-glob]: "Names may
//! not be resolved through ambiguous glob imports. Glob imports are allowed to import
//! conflicting names in the same namespace as long as the name is not used. [..] The errors
//! occur at time of use, not time of import." and "Multiple glob imports are allowed to import
//! the same name, and that name is allowed to be used if the imports are of the same item".
//!
//! So a name written in a block is, in this order: the block's own item or named import
//! ([`Locals::find`], the lowering's `local_value`), then what the block's globs import, then
//! the same of the block around it, then the module's. A glob imports `name` when the path
//! `<the glob's path>::name` resolves whole, read where the `use` is written: that walk is the
//! library's, so what is private to the body's module is not imported, and an enum's variants
//! answer in both namespaces. Two globs of one block that give a USED name two different items
//! are refused ([`AMBIGUOUS`]); unused, nothing is asked.
//!
//! Why not a block module (blaze-scope blocks.rs, as a block holding an impl or a type is):
//! `self::` and `super::` in a block's `use` name the body's module and its parent, where a
//! block module's are the block and the body's module (blocks.rs, "Known differences"); the
//! block module's own `use super::*` and the block's glob would be two globs of one module, so
//! a name in both would be ambiguous where the rule above says the inner one shadows; and a
//! `use` an expansion wrote, or one in a local item's body, has no block module at all.
//!
//! A glob's own path: `::a`, `crate::`, `self::`, `super::` are read at the body's module. A
//! path that starts with a block's struct, enum, union or alias is read at that block's module
//! (where the type is an item); one that starts with a named import of a block stands for the
//! import's path; one that starts with a name another glob around it imports (`use super::*;
//! use Kind::*;`) stands for that path. Owed, each refused by name or read at the module:
//! a first segment found only through a glob that itself needs a glob; a macro imported by a
//! block's glob (the macro resolver asks the module); a written TYPE whose first segment only a
//! block's glob imports ([`TYPE_THROUGH_GLOB`]: the type builder reads at one module).

use blaze_own::blaze_int::idx as u32_idx;
use blaze_zir::nested::Nested;
use blaze_id::CrateItemKey;
use blaze_id::ItemKey as LibKey;
use blaze_zir::body::Range;
use blaze_zir::body::block_uses::BlockUse;
use blaze_own::{Alloc, cap::Vec};
use blaze_surface::{Rename, UseForm};
use blaze_typeck::ItemKey;

use super::locals::{BodyLocals, LocalGap, LocalKind, LocalNs, Locals, Row};
use super::source::NamesSource;
use crate::guarded::Covariant;
use crate::resolve::{Kind, Ns, Paths, ResolveError, Target};

/// The name a glob import's row is kept under ([`Row::name`]): no identifier, so no lookup by
/// name finds it.
pub const GLOB: &str = "*";

/// Two globs of one block give the used name two different items (rustc's E0659).
pub const AMBIGUOUS: &str = "a name that two glob uses of one block import as two different items (ambiguous, E0659)";
/// The glob's own path does not resolve where it is written.
pub const TARGET: &str = "a glob use in a block whose path does not resolve";
/// The glob's path names something with no importable entities.
pub const NOT_A_MODULE: &str = "a glob use in a block of what is neither a module nor an enum";
/// The path starts with an item of a block that the names library has no module for.
pub const THROUGH_LOCAL: &str = "a use in a block whose path starts with a block's item that has no module";
/// A named import of a block, asked by a pattern, whose path does not resolve.
pub const NAMED_TARGET: &str = "a use in a block whose path does not resolve (asked by a pattern)";
/// The `use` item's tree does not read.
pub const UNREAD: &str = "a use tree in a block that does not read";
/// The marks of a block `use`'s words do not read from the body's record, or its path's first
/// segment is not in its text: a `$crate` a macro wrote could not be placed.
pub const MARKS_UNREAD: &str = "a use in a block whose words' marks do not read";
/// The blocks around a name nest deeper than [`MAX_STEPS`].
pub const TOO_DEEP: &str = "a use in a block under more blocks than the lookup walks";
/// A written type in a body some block of which holds a glob import, whose path does not
/// resolve at the body's module: it may be the glob's to give.
pub const TYPE_THROUGH_GLOB: &str = "a written type in a body with a glob use in a block, not found at the body's module";

/// The most blocks (and bodies) a lookup walks outward.
pub const MAX_STEPS: u32 = 4096;

/// Whether `segment` is a path head the names library reads itself.
fn is_head(segment: &str) -> bool {
    matches!(segment, "self" | "super" | "crate" | "{{root}}") || segment.starts_with('$')
}

/// A copy of `segments` in `alloc`.
fn copy<'a>(segments: &[&'a str], alloc: Alloc<'a>) -> Covariant<'a, Vec<&'a str>> {
    Covariant::new(with alloc = alloc { Vec::from_slice(segments) }, alloc)
}

/// Where a `use`'s path is read: the module, whether from the global root, the path, and the
/// crate a first segment `$crate` (or an opaque `crate`) names.
pub struct Start<'a> {
    pub abs: bool,
    pub at: LibKey,
    pub path: Covariant<'a, Vec<&'a str>>,
    /// The crate of the macro that wrote the path's first segment when that segment is a
    /// `$crate` (or an opaque `crate`): its token's mark's, by the one resolver-by-mark
    /// (blaze-scope `crate_roots::root_by_mark`, [`Row::first_mark`]). `None`: the body's
    /// crate. The Reference, "Macros By Example", "Hygiene": "`$crate` [..] refers to the crate
    /// that defines the macro". clap_builder 4.6.7's `value_parser!` writes `use
    /// $crate::builder::impl_prelude::*;` in the block it expands to; read as the calling
    /// crate's `crate::builder`, every clap derive's method body was refused [`TARGET`]
    /// (port27/mini/clap-root, MX 2026-11-17).
    pub dollar: Option<CrateItemKey>,
}

impl<'a> Start<'a> {
    fn again(&self, alloc: Alloc<'a>) -> Start<'a> {
        Start { abs: self.abs, at: self.at, path: copy(&self.path, alloc), dollar: self.dollar }
    }

    /// [`Paths::path_with`] of `path` from this start.
    fn walk<'n, S: NamesSource<'n>>(&self, paths: &Paths<S>, path: &[&str], ns: Ns) -> Result<Target, ResolveError> {
        paths.path_with(self.at, self.dollar, self.abs, path, ns)
    }
}

/// The crate a path whose first segment is `first`, of mark `mark`, names by `$crate` (or an
/// opaque `crate`) when it is another crate's ([`Start::dollar`]).
pub fn dollar_of(first: Option<&str>, mark: Option<blaze_expand::origin_column::TextMark>) -> Option<CrateItemKey> {
    match blaze_scope::crate_roots::root_by_mark(first?, mark) {
        blaze_scope::crate_roots::Root::Crate(k) => Some(k),
        blaze_scope::crate_roots::Root::Here | blaze_scope::crate_roots::Root::NotARoot => None,
    }
}

/// One import of a block around a name.
pub struct UseAt<'a> {
    /// How many blocks out from the name's block it is declared.
    pub depth: u32,
    /// `None`: a glob; else the name a named import binds.
    pub bound: Option<&'a str>,
    /// Where its path is read; `None`: a plain first segment no block's item takes, read
    /// through the globs around it, else at the body's module.
    pub start: Option<Start<'a>>,
    /// The path as written (without the `*` of a glob).
    pub written: Covariant<'a, Vec<&'a str>>,
    /// What a refusal names: the body's item and the `use`'s place in it.
    pub item: LibKey,
    pub range: Range,
}

/// What a name is through a block's import: the path that stands for it (read at `at`), and
/// the item.
pub struct Hit<'a> {
    pub abs: bool,
    pub at: LibKey,
    /// The import's path with the name as its last segment (a named import's: its path).
    pub path: Covariant<'a, Vec<&'a str>>,
    pub target: Target,
    /// The crate [`Self::path`]'s first segment `$crate` names ([`Start::dollar`]).
    pub dollar: Option<CrateItemKey>,
}

/// Whether `t`, the answer to a path asked in `ns` (which [`Paths::path`] also looks up in the
/// other namespace), is an entity of `ns` itself.
fn of_namespace<'n, S: NamesSource<'n>>(paths: &Paths<S>, t: &Target, ns: Ns) -> bool {
    let value_only = matches!(t.kind, Kind::Fn | Kind::Const | Kind::Static);
    match ns {
        Ns::Type => !value_only,
        Ns::Value => value_only || matches!(t.kind, Kind::Variant { .. }) || (matches!(t.kind, Kind::Struct) && paths.names.is_ctor(t.key)),
    }
}

/// What `name` is through the globs `globs` of ONE block (each with its start): the one item
/// they import under it in `ns`, `None` when none does, [`AMBIGUOUS`] when two differ.
fn through<'n, 'a, S: NamesSource<'n>>(paths: &Paths<S>, globs: &[(&UseAt<'a>, Start<'a>)], name: &'a str, ns: Ns, alloc: Alloc<'a>) -> Result<Option<Hit<'a>>, LocalGap> {
    let mut hit: Option<(Hit<'a>, bool)> = None;
    for (glob, start) in globs {
        let gap = |form: &'static str| LocalGap { item: glob.item, form, range: glob.range };
        // The entity whose names are imported: a module or an enum. A path of heads alone
        // (`super::*`, `crate::*`) names a module.
        if !start.path.iter().all(|s| is_head(s)) {
            match start.walk(paths, &start.path, Ns::Type) {
                Ok(t) if u32_idx(t.consumed) == start.path.len() && matches!(t.kind, Kind::Module | Kind::Enum) => {}
                Ok(t) if u32_idx(t.consumed) == start.path.len() => return Err(gap(NOT_A_MODULE)),
                Ok(_) | Err(_) => return Err(gap(TARGET)),
            }
        }
        let mut path = Covariant::new(with alloc = alloc { Vec::with_capacity(start.path.len() + 1) }, alloc);
        with alloc = alloc {
            path.extend_from_slice(&start.path);
            path.push(name);
        }
        let target = match start.walk(paths, &path, ns) {
            Ok(t) if u32_idx(t.consumed) == path.len() => t,
            // The walk stopped before the name (an enum's associated item is no import), or
            // the name is not there or not visible from here: this glob does not import it.
            Ok(_) | Err(ResolveError::Path(_)) => continue,
            Err(ResolveError::NoText { .. }) => return Err(gap(TARGET)),
        };
        let own = of_namespace(paths, &target, ns);
        let takes = match &hit {
            // The same item through two globs is one import.
            Some((h, _)) if h.target.key == target.key => false,
            Some((_, had)) if *had == own => return Err(gap(AMBIGUOUS)),
            // An entity of the asked namespace is the answer over one of the other.
            Some((_, true)) => false,
            Some((_, false)) | None => true,
        };
        if takes {
            hit = Some((Hit { abs: start.abs, at: start.at, path, target, dollar: start.dollar }, own));
        }
    }
    Ok(hit.map(|(h, _)| h))
}

/// Where `u`'s path is read: its own start, else its first segment through the globs around
/// it that have a start of their own (nearest block first), else the body's module as written.
fn start_of<'n, 'a, S: NamesSource<'n>>(paths: &Paths<S>, module: LibKey, uses: &[UseAt<'a>], u: &UseAt<'a>, alloc: Alloc<'a>) -> Result<Start<'a>, LocalGap> {
    if let Some(s) = &u.start {
        return Ok(s.again(alloc));
    }
    let as_written = |alloc: Alloc<'a>| Start { abs: false, at: module, path: copy(&u.written, alloc), dollar: None };
    let Some((&first, tail)) = u.written.split_first() else { return Ok(as_written(alloc)) };
    let mut depth = u.depth;
    let mut at = 0usize;
    while let Some(current) = uses.get(at) {
        // `uses` is sorted by depth: one block's imports at a time, from `u`'s outward.
        if current.depth < depth {
            at += 1;
            continue;
        }
        depth = current.depth;
        let mut group = Covariant::new(Vec::new(), alloc);
        while let Some(entry) = uses.get(at).filter(|entry| entry.depth == depth) {
            if let (None, Some(s)) = (entry.bound, &entry.start) {
                with alloc = alloc { group.push((entry, s.again(alloc))) };
            }
            at += 1;
        }
        if let Some(hit) = through(paths, &group, first, Ns::Type, alloc)? {
            let mut path = hit.path;
            with alloc = alloc { path.extend_from_slice(tail) };
            return Ok(Start { abs: hit.abs, at: hit.at, path, dollar: hit.dollar });
        }
    }
    Ok(as_written(alloc))
}

/// What `name` is in `ns` through `uses` (sorted by depth, nearest block first), read in a
/// body of `module`: each block's named imports of it, then its globs, then the next block
/// out. `None`: none of them binds it.
pub fn lookup<'n, 'a, S: NamesSource<'n>>(paths: &Paths<S>, module: LibKey, uses: &[UseAt<'a>], name: &'a str, ns: Ns, alloc: Alloc<'a>) -> Result<Option<Hit<'a>>, LocalGap> {
    if is_head(name) {
        return Ok(None);
    }
    let mut remaining = uses;
    while let Some(first) = remaining.first() {
        let count = remaining.iter().take_while(|u| u.depth == first.depth).count();
        let (Some(block), Some(rest)) = (remaining.get(..count), remaining.get(count..)) else {
            return Err(LocalGap { item: first.item, form: UNREAD, range: first.range });
        };
        remaining = rest;
        // A named import of the block shadows its globs.
        for u in block.iter().filter(|u| u.bound == Some(name)) {
            let start = start_of(paths, module, uses, u, alloc)?;
            match start.walk(paths, &start.path, ns) {
                Ok(target) if u32_idx(target.consumed) == start.path.len() => {
                    if of_namespace(paths, &target, ns) {
                        return Ok(Some(Hit { abs: start.abs, at: start.at, dollar: start.dollar, path: start.path, target }));
                    }
                }
                Ok(_) | Err(_) => return Err(LocalGap { item: u.item, form: NAMED_TARGET, range: u.range }),
            }
        }
        let mut globs = Covariant::new(Vec::new(), alloc);
        for u in block.iter().filter(|u| u.bound.is_none()) {
            let start = start_of(paths, module, uses, u, alloc)?;
            with alloc = alloc { globs.push((u, start)) };
        }
        if let Some(hit) = through(paths, &globs, name, ns, alloc)? {
            return Ok(Some(hit));
        }
    }
    Ok(None)
}

/// Whether `row` is a glob import's row.
pub fn is_glob(row: &Row<'_>) -> bool {
    row.kind == LocalKind::Use && row.name == GLOB
}

/// Whether the body `owner`, or a body around it, declares a glob import in any block.
pub fn any_glob(locals: &Locals<'_>, owner: ItemKey) -> bool {
    let mut body = owner;
    for _ in 0..MAX_STEPS {
        if locals.body(body).is_some_and(|b| b.rows.iter().any(is_glob)) {
            return true;
        }
        match locals.head(body) {
            Some(h) => body = h.enclosing,
            None => return false,
        }
    }
    false
}

/// A glob or named `use` row's own start, when its path says where it is read (the module doc):
/// `None` for a plain invocation-site first segment no block's item or named import takes.
fn row_start<'n, 'l, 'a, S: NamesSource<'n>>(
    names: S,
    locals: &Locals<'l>,
    module: LibKey,
    body: ItemKey,
    row: &Row<'l>,
    alloc: Alloc<'a>,
) -> Result<Option<Start<'a>>, LocalGap>
where
    'l: 'a,
{
    let mut path: Covariant<'a, Vec<&'a str>> = Covariant::new(Vec::new(), alloc);
    let Some(&first) = row.path.first() else { return Ok(Some(Start { abs: row.abs, at: module, path, dollar: None })) };
    if !super::scope_table::invocation_name(row.abs, first, row.first_mark) {
        with alloc = alloc { path.extend_from_slice(row.path) };
        // A `$crate` a macro wrote or an opaque macro-generated import head resolves at its
        // mark's definition site, never through caller-local `use` rows.
        let (at, dollar) = match super::item_site::site_in(names, row.first_mark, first, row.abs, module) {
            Ok(site) => (site.module, site.dollar_crate),
            Err(_) => (module, if row.abs { None } else { dollar_of(Some(first), row.first_mark) }),
        };
        return Ok(Some(Start { abs: row.abs, at, path, dollar }));
    }
    let gap = LocalGap { item: row.key, form: THROUGH_LOCAL, range: row.range };
    match locals.find(body, Some(row.scope), first, LocalNs::Type) {
        None => Ok(None),
        // A block's struct, enum, union or alias: an item of its block's module.
        Some(local) if local.kind.in_block_module() => match local.module {
            Some(m) => {
                with alloc = alloc { path.extend_from_slice(row.path) };
                Ok(Some(Start { abs: false, at: m, path, dollar: None }))
            }
            None => Err(gap),
        },
        // A named import (possibly chained or ending in an opaque macro import): expand through
        // `expand_local_use` so cycle checks and def-site mark resolution stay in one place.
        Some(local) if local.kind == LocalKind::Use => {
            let expanded = super::world_paths::expand_local_use(names, locals, body, module, *row, &[], alloc)?;
            with alloc = alloc { path.extend_from_slice(&expanded.segments) };
            Ok(Some(Start { abs: expanded.abs, at: expanded.module, path, dollar: expanded.dollar }))
        }
        Some(_) => Err(gap),
    }
}

/// What `name`, the first segment of a path written in block `scope` of the body `owner` (of
/// `module`), names before reaching `explicit`, the item or named import [`Locals::find`]
/// found in the original syntax. At each block a direct binding from an attribute replacement
/// wins over that block's globs. Inner blocks are searched first. With no hit, the caller
/// continues with `explicit` or the body's module.
pub fn before<'n, 'l, 'a, S: NamesSource<'n>>(
    locals: &Locals<'l>,
    paths: &Paths<S>,
    module: LibKey,
    owner: ItemKey,
    scope: u32,
    name: &'a str,
    ns: Ns,
    explicit: Option<&Row<'l>>,
    alloc: Alloc<'a>,
) -> Result<Option<Hit<'a>>, LocalGap>
where
    'l: 'a,
{
    if is_head(name) {
        return Ok(None);
    }
    let mut uses = Covariant::new(Vec::new(), alloc);
    let mut has_glob_or_direct = false;
    let explicit_is_use = explicit.is_some_and(|e| e.kind == LocalKind::Use);
    let mut body = owner;
    let mut at = Some(scope);
    let mut depth = 0u32;
    let mut steps = 0u32;
    let mut ended = false;
    while steps < MAX_STEPS {
        steps += 1;
        let (b, here): (&BodyLocals<'l>, u32) = match (locals.body(body), at) {
            (Some(b), Some(here)) => (b, here),
            // Out of this body's blocks: the blocks around a local item's declaration.
            (None, _) | (Some(_), None) => match locals.head(body) {
                Some(h) => {
                    body = h.enclosing;
                    at = Some(h.scope);
                    continue;
                }
                None => {
                    ended = true;
                    break;
                }
            },
        };
        let declares = |e: &Row<'l>| b.rows.iter().any(|r| r.scope == here && r.kind == e.kind && r.name == e.name && r.key == e.key && r.range == e.range);
        if explicit.is_some_and(declares) && !explicit_is_use {
            ended = true;
            break;
        }
        if explicit_is_use {
            // A named `use` (e.g. `use hir::{Class, HirKind::*};`) only shadows globs and outer
            // imports in the namespace(s) it actually binds: `Class` is type-only, so
            // `HirKind::Class` from `HirKind::*` still answers `Ns::Value`. Keep named `use`
            // bindings alongside globs so `lookup` applies per-namespace shadowing.
            for row in b.rows.iter().filter(|r| r.scope == here && r.kind == LocalKind::Use && r.name == name) {
                let written = copy(row.path, alloc);
                let start = row_start(paths.names, locals, module, body, row, alloc)?;
                with alloc = alloc { uses.push(UseAt { depth, bound: Some(name), start, written, item: row.key, range: row.range }) };
            }
        }
        if let Some(binding) = super::scope_table::direct_name_in(b, here, name, ns, depth, alloc, paths.names, b.names_of_blocks)? {
            with alloc = alloc { uses.push(binding) };
            has_glob_or_direct = true;
            ended = true;
            break;
        }
        for row in b.rows.iter().filter(|r| r.scope == here && is_glob(r)) {
            let written = copy(row.path, alloc);
            let start = row_start(paths.names, locals, module, body, row, alloc)?;
            with alloc = alloc { uses.push(UseAt { depth, bound: None, start, written, item: row.key, range: row.range }) };
            has_glob_or_direct = true;
        }
        at = b.parents.get(u32_idx(here)).copied().flatten();
        depth += 1;
    }
    if !has_glob_or_direct {
        return Ok(None);
    }
    let Some(first) = uses.first() else { return Ok(None) };
    if !ended {
        return Err(LocalGap { item: first.item, form: TOO_DEEP, range: first.range });
    }
    let hit = lookup(paths, module, &uses, name, ns, alloc)?;
    Ok(hit.filter(|h| !explicit_is_use || of_namespace(paths, &h.target, ns)))
}

/// A body's blocks as the names library made them modules, for a pattern's question (asked
/// while the body is lowered, before its local items are kept): the scan of the body's text
/// and each written block's module ([`blaze_scope::blocks::block_modules`]). No modules when
/// the body is no item or member of the library (a local item's own body).
pub struct PatternBlocks<'a> {
    nested: Nested<'a>,
    modules: Option<super::scope_table::OwnedHandBlocks<'a>>,
}

impl<'a> PatternBlocks<'a> {
    /// Of the body `owner` whose text is `text`, the item `item` (a member's: its container)
    /// of crate `krate`.
    pub fn of<'n, S: NamesSource<'n>>(names: S, locals: &super::locals::Locals<'n>, keys: &super::keys::Keys, krate: usize, item: LibKey, owner: ItemKey, text: &str, alloc: Alloc<'a>) -> PatternBlocks<'a> {
        let nested = with alloc = alloc { blaze_zir::nested::scan(text) };
        // The library's block modules, the one answer `Locals::keep` and `body::lower_at` take too.
        let modules = names.crate_key(krate).and_then(|crate_key| locals.body_block_modules(names, keys, crate_key, item, owner, text, &nested, alloc).0);
        PatternBlocks { nested, modules }
    }
}

/// What `name`, an identifier pattern, is in the value namespace through the `use` items
/// `block_uses` of the blocks around it (the lowering's list, nearest first; `local_names`:
/// the names of those blocks' own items), in a body of `module` whose item is `item`, lowered
/// to `view` (as far as it is lowered: every scope around the pattern is in it):
/// [`blaze_zir::body::ValueNames::value_name_by_uses`]'s answer before its shape. `None`: no `use`
/// binds it as a value. `planted`: the scope table's planted bug (`Planted::None` but in its
/// test).
pub fn by_uses<'n, 'a, S: NamesSource<'n>>(
    paths: &Paths<S>,
    module: LibKey,
    item: LibKey,
    blocks: &PatternBlocks<'_>,
    view: &blaze_zir::body::ZirBodyView<'_>,
    name: &'a str,
    block_uses: &[BlockUse<'a>],
    local_names: &[&str],
    planted: super::scope_table::Planted,
    alloc: Alloc<'a>,
) -> Result<Option<Target>, LocalGap> {
    // The body's scope table (super::scope_table), built at the first `use` whose path starts
    // with an item of a block.
    let mut table: Option<super::scope_table::ScopeTable<'a>> = None;
    let mut uses = Covariant::new(Vec::new(), alloc);
    // (the name a named import binds, its path, whether from the root): what a later `use`
    // path may start with.
    // (.., and the crate its first segment `$crate` names: [`Start::dollar`]).
    let mut named = Covariant::new(Vec::new(), alloc);
    // Each import's (its `use`'s scope, where shown, its first segment's `$crate`).
    let mut leaves_of = Covariant::new(Vec::new(), alloc);
    for u in block_uses {
        // Where the `use` is shown in the body's item, for a refusal's words.
        let range: Range = u.shown;
        let Some(leaves) = blaze_scope::task::use_leaves(super::locals::use_tree(u.text), alloc) else {
            return Err(LocalGap { item, form: UNREAD, range });
        };
        // The marks of the `use`'s words, each at its start in `u.text`: a `$crate` (or opaque
        // `crate`) a macro wrote names that macro's crate (blaze-scope `root_by_mark`, as a
        // module's `use` and a block's kept row are read, locals.rs `Row::first_mark`).
        let marks = with alloc = alloc { view.marks_in(u.range) }.map_err(|_| LocalGap { item, form: MARKS_UNREAD, range })?;
        for leaf in leaves.iter() {
            let first = leaf.segments.first().copied();
            let mark = match first {
                Some(first) if !leaf.abs => {
                    let Some(at) = blaze_scope::expansion_origins::offset_in(u.text, first) else {
                        return Err(LocalGap { item, form: MARKS_UNREAD, range });
                    };
                    marks.iter().find(|(start, _)| *start == at).map(|(_, m)| *m)
                }
                Some(_) | None => None,
            };
            let dollar = if leaf.abs { None } else { dollar_of(first, mark) };
            let bound = match leaf.form {
                UseForm::Named { rename: Rename::Same, .. } => Some(leaf.segments.last().copied().unwrap_or("")),
                UseForm::Named { rename: Rename::To(n), .. } => Some(n),
                // `as _` binds no name.
                UseForm::Named { rename: Rename::Underscore, .. } => continue,
                UseForm::Glob => None,
            };
            if let Some(b) = bound {
                with alloc = alloc {
                    let path = Covariant::new(Vec::from_slice(&leaf.segments), alloc);
                    named.push((b, path, leaf.abs, dollar));
                };
            }
            // `::a::*` is read from the global root, whatever the blocks declare.
            let start = leaf.abs.then(|| Start { abs: true, at: module, path: copy(&leaf.segments, alloc), dollar: None });
            with alloc = alloc {
                uses.push(UseAt { depth: u.depth, bound, start, written: copy(&leaf.segments, alloc), item, range });
                leaves_of.push((u.scope.0, range, dollar));
            }
        }
    }
    // Each import's start, where its own path says it (the module doc).
    for (entry, &(scope, range, root)) in uses.iter_mut().zip(leaves_of.iter()) {
        if entry.start.is_some() {
            continue;
        }
        let Some((&first, tail)) = entry.written.split_first() else {
            entry.start = Some(Start { abs: false, at: module, path: Covariant::new(Vec::new(), alloc), dollar: None });
            continue;
        };
        if is_head(first) {
            let path = copy(&entry.written, alloc);
            entry.start = Some(Start { abs: false, at: module, path, dollar: root });
        } else if local_names.contains(&first) {
            // An item of a block: read at the module of the block the `use` is written in, the
            // scope table's for the `use`'s scope (super::scope_table, where the order is
            // stated): a hand block's or an expansion's, by the block, never by a site.
            if table.is_none() {
                let Some(crate_key) = paths.names.crate_of(module).and_then(|k| paths.names.crate_key(k)) else {
                    return Err(LocalGap { item, form: THROUGH_LOCAL, range });
                };
                let built = super::scope_table::build(crate_key, module, view, &blocks.nested, blocks.modules.as_ref().map(super::scope_table::OwnedHandBlocks::as_ref), planted, alloc)
                    .map_err(|r| LocalGap { item, form: r.form(), range })?;
                table = Some(built);
            }
            // A block the library filed no module for: its items are nowhere to read (refused).
            let m = match table.as_ref().and_then(|t| t.at(scope)) {
                Some(super::scope_table::ScopeAt::Own(m) | super::scope_table::ScopeAt::Inherits(m)) => m,
                Some(super::scope_table::ScopeAt::Unfiled(_)) | None => return Err(LocalGap { item, form: THROUGH_LOCAL, range }),
            };
            let path = copy(&entry.written, alloc);
            entry.start = Some(Start { abs: false, at: m, path, dollar: None });
        } else if entry.bound != Some(first) {
            if let Some((_, through, abs, dollar)) = named.iter().find(|(b, _, _, _)| *b == first) {
                // A named import of a block: its path stands for the name (one step: an import
                // through another block import is read as written there; `use x::x;` names the
                // `x` outside), its first segment's `$crate` with it.
                let mut path = copy(through, alloc);
                with alloc = alloc { path.extend_from_slice(tail) };
                entry.start = Some(Start { abs: *abs, at: module, path, dollar: *dollar });
            }
        }
    }
    Ok(lookup(paths, module, &uses, name, Ns::Value, alloc)?.map(|hit| hit.target))
}
