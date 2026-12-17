//! One table per lowered body: for each block scope of the body, the module of the names
//! library its names are read in. Built once, when the body's local items are kept
//! (`Locals::keep`), and again for a pattern's question while the body is lowered
//! (`glob_uses::by_uses`, before the items are kept). Every reader that places a local item,
//! or reads a block `use`'s path at a block, takes its module from here, by the SCOPE the item
//! or the path stands in. Nothing here looks at where a site falls between macro calls.
//!
//! # The rules
//!
//! The Reference, "Statements", "Item declarations" [statement.item.scope]: "Declaring an item
//! within a statement block restricts its scope to the block containing the statement."
//! "Names", "Scopes", "Item scopes": "The name of an item declared directly in a block is in
//! scope for the entire block" (before its declaration too). "Use declarations": "Use
//! declarations may appear in modules and blocks, usually at the top." "Macros by example",
//! "Hygiene": "`macro_rules` macros have mixed-site hygiene. This means that loop labels,
//! block labels, and local variables are looked up at the macro definition site while other
//! symbols are looked up at the macro invocation site." "Macros", "Macro invocation": a macro
//! may be invoked as a statement, and its expansion is then statements of the calling block.
//!
//! A local item replaced by an attribute contributes the items in its replacement to its
//! block. The body lowering sees the annotated item in the input, while the names library
//! sees the replacement in the block's module.
//!
//! For `macro_rules!`:
//! - An item NAME an expansion writes is not hygienic: it is an item of the block its
//!   statement stands in. Where an expansion's top-level statement is an item, that block is
//!   the CALLING block: the item is visible to the caller's code in the whole calling block,
//!   after the call and before it. Where it is inside a block the expansion wrote (`{ mod
//!   __select_util { .. } use __select_util::Out; .. }`), it is an item of THAT block, seen
//!   only inside it.
//! - A path's first segment `n` (not `self`, `super`, `crate`, `$crate` or `::`), written in
//!   scope `s`, is read in this order: the items and named imports of `s`, then the globs of
//!   `s` (an item or named import shadows a glob of its block: super::glob_uses), then the
//!   same for each block around `s`, outward; then the body's module. A block an expansion
//!   wrote is a block in that chain like any hand block. The text that wrote a block decides
//!   which block it is. Hygiene decides nothing for item names.
//! - What a found item continues into is read at the module of the block that declares it:
//!   this table's [`ScopeAt::Own`] module of the item's scope, the module the names library
//!   files for that block (blaze-scope blocks.rs for a hand block, expanded_blocks.rs for an
//!   expansion's). A block `use` is read where it is written: its path's first segment goes
//!   through the same order from the `use`'s scope (super::world_paths, super::glob_uses).
//! - A name that no block declares is the module's. That is the scope chain's last step, not a
//!   guess. An item of a block whose module the library did not file (an expansion that is not
//!   a statement call, a local item's own body) is refused by name
//!   (`LocalKind::unplaced`), never read at the calling block. The calling block's module is
//!   NOT an answer for an expansion's block: two `{ mod m { .. } }` blocks of one expansion, or
//!   of two calls, are two modules.
//!
//! In tests/front2_macro_block_mods.rs `select_shaped`, `Out::A(5)`, `Out::A(x)` and
//! `Out::B` are all the MACRO's own tokens (the transcriber of `select_like!`). Of the
//! caller's tokens only `$out`'s `out` is in the expansion, and it is a local variable. Those
//! three paths stand in the block the expansion wrote. Their `Out` is that block's named
//! import `use __select_util::Out;`, whose `__select_util` is that block's own `mod`. So all
//! three resolve at the block's module, `__blaze_block_x<tag>_0` under the call. The crate's
//! own items are seen there only through the module's `use super::*` chain, after the block's
//! own.
//!
//! # The identities
//!
//! A scope's row says which text wrote its `{` (blaze-zir scope_origin.rs: the lowering
//! reads it off the word, whose expansion index it carries). The module the names library files
//! for a block is keyed by WHERE the writing call stands, never by the call's content:
//! `blaze_expand::call_key` is one key for two equal calls (they share one kept expansion),
//! while two equal calls in one block are two modules with two `Out` enums. The names
//! library keys a statement call `key_of(krate, owner, "MacroCall", "", n)`: `owner` is the
//! module of the hand block that holds it (blocks::block_modules), or the writing call's key
//! for a call at an expansion's top level (the call's fragment), or the module of the
//! expansion's block that holds it; `n` is its place among that owner's statement calls. The
//! `ordinal`th written block of a call `k`'s expansion is named
//! `expanded_blocks::expansion_block_name(k, ordinal)`. Its key is `key_of(krate, outer,
//! "mod", name, 0)`, where `outer` is `k` for a block at the expansion's top level and the
//! module of the written block around it otherwise (a made module keys its inner `mod`s under
//! itself: blaze-scope task/lower.rs). Each step here derives the same key from the same scan
//! of the same expansion text (`expanded_blocks::expansion_blocks`, the one place that
//! numbers an expansion's blocks).

use blaze_own::blaze_int::idx as u32_idx;
use blaze_zir::nested::Nested;
use blaze_id::{CrateItemKey, ItemKey as LibKey};
use blaze_zir::body::scope_origin::{CallAt, ScopeOrigin};
use blaze_zir::body::{ScopeId, TextAt, ZirBodyView};
use blaze_own::{Alloc, cap::Vec};
use blaze_scope::expanded_blocks::{ExpansionBlocks, WRAP_OPEN, expansion_block_name, expansion_blocks};
use blaze_scope::task::key_of;

use crate::guarded::Covariant;

/// Where the names written in one block scope of a body are read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScopeAt {
    /// The block is a module of the names library: its own items are that module's.
    Own(LibKey),
    /// The block declares nothing that makes a module (nor holds a statement call): its names
    /// are its parent's, read at this module.
    Inherits(LibKey),
    /// The block would need a module and the names library filed none (it is written by an
    /// expansion of a call in expression position, or the body is a local item's own): names
    /// that are not its own items read at its parent's module, given here; its own
    /// module-making items are refused by name (`LocalKind::unplaced`).
    Unfiled(LibKey),
}

impl ScopeAt {
    /// The module a name written in the block, not one of its own items, is read at.
    pub fn module(self) -> LibKey {
        match self {
            ScopeAt::Own(m) | ScopeAt::Inherits(m) | ScopeAt::Unfiled(m) => m,
        }
    }

    /// The block's own module, where its module-making items are; `None` when it has none.
    pub fn own(self) -> Option<LibKey> {
        match self {
            ScopeAt::Own(m) => Some(m),
            ScopeAt::Inherits(_) | ScopeAt::Unfiled(_) => None,
        }
    }
}

/// Where a body's blocks' own names are: D189 step 4's seam (rule 78), matched at ONE place,
/// [`block_binding`]. Under `BlockScopes::Modules` (the default) the crate solve made each
/// block a module of its crate, read through the names source like any module; under
/// `BlockScopes::Bodies` the crate's names hold no block, and the body's `BodyScope` record
/// (blaze-scope body_scope.rs) holds each block's scope by the same module key (the one
/// `make_blocks` names both).
#[derive(Clone, Copy, Debug)]
pub enum BlockNames<'r, 'a> {
    Modules,
    /// The body's `BodyScope` record as the store holds it, read in place.
    Bodies(&'r blaze_scope::body_scope::BodyScopeView<'a>),
}

impl BlockNames<'_, '_> {
    /// The strategy this answers by.
    pub fn strategy(self) -> blaze_scope::surface::BlockScopes {
        match self {
            BlockNames::Modules => blaze_scope::surface::BlockScopes::Modules,
            BlockNames::Bodies(_) => blaze_scope::surface::BlockScopes::Bodies,
        }
    }
}

/// The direct binding of `name` in `ns` in the block whose module is `module`, before its globs:
/// the outer option says whether the block's scope was read (`None`: the block is no module of
/// the names under `Modules`, or no block of the body under `Bodies`: a gap, never "unbound").
pub fn block_binding<'n, S: super::source::NamesSource<'n>>(
    names: S,
    blocks: BlockNames<'_, '_>,
    module: LibKey,
    ns: blaze_surface::Namespace,
    name: &str,
) -> Option<Option<blaze_surface::Binding>> {
    match blocks {
        BlockNames::Modules => names.block_binding(module, ns, name),
        BlockNames::Bodies(body) => body.binding(module, ns, name),
    }
}

/// A name whose first segment is looked up in the block that contains the invocation.
pub(super) fn invocation_name(absolute: bool, first: &str, mark: Option<blaze_zir::body::mark_site::TextMark>) -> bool {
    !absolute
        && !matches!(first, "self" | "super" | "crate" | "$crate" | "Self" | "{{root}}" | "<qualified>")
        && !mark.is_some_and(|m| m.transparency == blaze_expand::Transparency::Opaque)
}

/// A direct binding that the lowerer's syntax rows did not list. It enters the existing
/// block walk at its own lexical depth, before that block's globs. The solver reads the
/// unchanged path from this module, including any remaining segments. The body's blocks are
/// read by `blocks` (D189's seam: the body's `BodyLocals::names_of_blocks`).
#[expect(clippy::too_many_arguments, reason = "direct_name's arguments and the seam")]
pub(super) fn direct_name_in<'a, 'n, S: super::source::NamesSource<'n>>(
    body: &super::locals::BodyLocals<'_>,
    scope: u32,
    name: &'a str,
    ns: crate::resolve::Ns,
    depth: u32,
    alloc: Alloc<'a>,
    names: S,
    blocks: BlockNames<'_, '_>,
) -> Result<Option<super::glob_uses::UseAt<'a>>, super::locals::LocalGap> {
    use super::glob_uses::{Start, UseAt};
    let Some(place) = body.scopes.get(u32_idx(scope)) else { return Ok(None) };
    let Some(module) = place.own() else { return Ok(None) };
    let ns = match ns {
        crate::resolve::Ns::Type => blaze_surface::Namespace::Types,
        crate::resolve::Ns::Value => blaze_surface::Namespace::Values,
    };
    let range = blaze_surface::Range::new(0, 0);
    let bound = block_binding(names, blocks, module, ns, name).ok_or(super::locals::LocalGap { item: module, form: "the names scope of the block containing the path", range })?;
    let Some(bound) = bound else { return Ok(None) };
    if bound.def.kind == blaze_surface::DefKind::Module {
        let origin = match blocks {
            BlockNames::Modules => names.module_origin(bound.def.key),
            BlockNames::Bodies(view) => view.module_origin(bound.def.key),
        };
        if origin == Some(blaze_scope::blocks::ModuleOrigin::AnonBlock) {
            return Ok(None);
        }
    }
    let start = Start { at: module, abs: false, dollar: None, path: Covariant::new(with alloc = alloc { Vec::from_slice(&[name]) }, alloc) };
    Ok(Some(UseAt { depth, bound: Some(name), start: Some(start), written: Covariant::new(Vec::new(), alloc), item: module, range }))
}

/// Whether a block `use` row resolves only in the type namespace (e.g. `use foo::bar::{self}`
/// importing module `bar`, or importing a braced struct/trait/enum, including through a chained
/// block-local `use`) and NOT in the value namespace. In Rust's namespaces a type-only `use` must
/// not shadow an outer value binding (`fn bar()`) for a single-segment value path. `Err`, never
/// read as "binds a value": the names library could not say
/// ([`crate::resolve::Paths::resolves_exact`], [`use_ns_gap`]), or the chain reaches a block item
/// the library made no module for ([`super::locals::LocalKind::unplaced`],
/// world_paths.rs `expand_local_use`), the gap the world refuses the same `use` with.
pub(super) fn use_is_type_only<'n, 'l, 'a, S: super::source::NamesSource<'n>>(
    paths: &crate::resolve::Paths<S>,
    locals: &super::locals::Locals<'l>,
    owner: blaze_typeck::ItemKey,
    module: LibKey,
    row: &super::locals::Row<'l>,
    alloc: Alloc<'a>,
) -> Result<bool, super::locals::LocalGap>
where
    'l: 'a,
{
    let expanded = super::world_paths::expand_local_use(paths.names, locals, owner, module, *row, &[], alloc)?;
    let exact = |ns| {
        paths.resolves_exact(expanded.module, expanded.dollar, expanded.abs, &expanded.segments, ns).map_err(|error| use_ns_gap(row, &error))
    };
    Ok(!exact(crate::resolve::Ns::Value)? && exact(crate::resolve::Ns::Type)?)
}

/// [`value_prefix`]'s refusal of a block `use` whose namespaces the names library could not
/// tell ([`use_is_type_only`]'s `Err`): a scope not read yet (`NotRead`, `Unbounded`), or a
/// refused macro call, kept apart from a binding error (private, ambiguous, a crate key).
const USE_NS_UNREAD: &str = "a block `use` whose target's scope is not read yet (the names library's NotRead, Unbounded or Refused answer), so whether it binds a value is not known";
const USE_NS_REFUSED: &str = "a block `use` whose target the names library refuses (private, ambiguous, or past a non-module), so whether it binds a value is not known";

fn use_ns_gap(row: &super::locals::Row<'_>, error: &crate::resolve::ResolveError) -> super::locals::LocalGap {
    use blaze_scope::names::Why;
    let form = match error {
        crate::resolve::ResolveError::Path(e) if matches!(e.why, Why::NotRead { .. } | Why::Unbounded | Why::Refused { .. }) => USE_NS_UNREAD,
        crate::resolve::ResolveError::Path(_) | crate::resolve::ResolveError::NoText { .. } => USE_NS_REFUSED,
    };
    super::locals::LocalGap { item: row.key, form, range: row.range }
}

/// The first segment of an expression path. A local item keeps its body's key and shadows an
/// outer name before mark-based lookup applies. A binding in a nearer block shadows an outer
/// syntax row.
#[expect(clippy::too_many_arguments, reason = "the path's first word and site, and the enclosing body")]
pub(super) fn value_prefix<'n, 'l: 'a, 'a, S: super::source::NamesSource<'n>>(
    paths: &crate::resolve::Paths<S>,
    locals: &super::locals::Locals<'l>,
    owner: blaze_typeck::ItemKey,
    module: LibKey,
    scope: Option<u32>,
    first: &'a str,
    single: bool,
    path_ns: crate::resolve::Ns,
    mark: Option<blaze_zir::body::mark_site::TextMark>,
    alloc: Alloc<'a>,
) -> Result<(Option<super::locals::Row<'l>>, Option<super::glob_uses::Hit<'a>>), super::locals::LocalGap> {
    use super::locals::{LocalKind, LocalNs};
    let in_value = single && path_ns == crate::resolve::Ns::Value;
    let ns = if in_value { LocalNs::Value } else { LocalNs::Type };
    let mut row = if in_value {
        // The first `use` whose namespaces could not be told stops the search: read as
        // "binds a value" it would shadow an outer binding it may not bind, read as
        // "type only" it would let one through that it shadows.
        let mut unread: Option<super::locals::LocalGap> = None;
        let found = locals.find_matching(owner, scope, first, ns, |r| {
            if unread.is_some() {
                return false;
            }
            if r.kind != LocalKind::Use {
                return true;
            }
            match use_is_type_only(paths, locals, owner, module, r, alloc) {
                Ok(type_only) => !type_only,
                Err(gap) => {
                    unread = Some(gap);
                    false
                }
            }
        });
        if let Some(gap) = unread {
            return Err(gap);
        }
        found
    } else {
        locals.find(owner, scope, first, ns)
    };
    if row.is_none() && in_value {
        row = locals.find(owner, scope, first, LocalNs::Type)
            .filter(|r| r.kind.in_block_module() && !matches!(r.kind, LocalKind::Mod | LocalKind::ExternCrate));
    }
    if !invocation_name(false, first, mark) {
        // Item names in a block use the block's lexical scope even when the token came from a
        // macro definition. Mixed-site hygiene applies to locals and labels, not to item names
        // (the Reference, "Macros by example", "Hygiene"). Keep a local item found above, but
        // do not inspect invocation-site imports or globs for an opaque path.
        return Ok((row, None));
    }
    let Some(scope) = scope else { return Ok((row, None)) };
    let ns = if in_value { crate::resolve::Ns::Value } else { crate::resolve::Ns::Type };
    let hit = super::glob_uses::before(locals, paths, module, owner, scope, first, ns, row.as_ref(), alloc)?;
    Ok((if hit.is_none() { row } else { None }, hit))
}

/// A body block supplies the first segment of a plain invocation-site path when the
/// enclosing blocks bind that name. A named import stands for its target, and an item is
/// read in its declaring block's module, even before its declaration. The first token's
/// mark decides whether invocation-site lookup applies at all: an opaque name uses its
/// definition site. A rooted path (including a marked `crate` for `$crate`) or a
/// `self`/`super` path starts at its designated root or lexical module. Those paths, and
/// plain names outside the block bindings, are left to [`super::item_site::resolve_written`].
/// Thus block lookup refines only the invocation site's unqualified names.
#[expect(clippy::too_many_arguments, reason = "one path of the builder, its body and the namespace it asks")]
pub(super) fn written<'n, S: super::source::NamesSource<'n>>(
    resolver: &crate::resolve::Paths<S>,
    marks: Option<blaze_scope::crate_roots::TextMarks<'_>>,
    body: &super::block_type_uses::BodyScope<'_>,
    view: &ZirBodyView<'_>,
    path: blaze_typeck::PathIdx,
    absolute: bool,
    segments: &[&str],
    ns: crate::resolve::Ns,
    at: blaze_surface::Range,
) -> Result<Option<crate::resolve::Target>, super::types::Why> {
    let found = written_raw(resolver, marks, body, view, path, absolute, segments, ns, at)?;
    let Some(target) = found else { return Ok(None) };
    // Mirror `blaze_scope::names` (names.rs): a whole one-segment path in the type namespace
    // bound in a block to a module (e.g. `use std::u32;` then `value as u32` in proptest-derive)
    // resolves to the built-in primitive type, since a module is never a type. As a prefix
    // (`u32::MAX`) the module stands.
    if !absolute
        && segments.len() == 1
        && ns == crate::resolve::Ns::Type
        && target.kind == crate::resolve::Kind::Module
    {
        if let Some(def) = segments.first().and_then(|first| blaze_scope::builtin_type(first)) {
            if let Some(blaze_scope::Builtin::Named(name)) = blaze_scope::builtin_of(def.key) {
                return Ok(Some(crate::resolve::Target { key: def.key, kind: crate::resolve::Kind::Builtin(name), consumed: 1 }));
            }
        }
    }
    Ok(Some(target))
}

#[expect(clippy::too_many_arguments, reason = "mirrors written")]
fn written_raw<'n, S: super::source::NamesSource<'n>>(
    resolver: &crate::resolve::Paths<S>,
    marks: Option<blaze_scope::crate_roots::TextMarks<'_>>,
    body: &super::block_type_uses::BodyScope<'_>,
    view: &ZirBodyView<'_>,
    path: blaze_typeck::PathIdx,
    absolute: bool,
    segments: &[&str],
    ns: crate::resolve::Ns,
    at: blaze_surface::Range,
) -> Result<Option<crate::resolve::Target>, super::types::Why> {
    use super::locals::{LocalKind, LocalNs};
    use super::types::Why;

    let Some((&first, tail)) = segments.split_first() else { return Ok(None) };
    // A path of no block scope is a signature's. A LOCAL item's signature (a fn, const or
    // static declared in a body, its head or its body lowered) stands in the block it is
    // declared in (the Reference, "Statements", "Item declarations": "Declaring an item within
    // a statement block restricts its scope to the block containing the statement"): asked
    // as the enclosing body's, at the declaring block's scope (`LocalHead::enclosing`,
    // `LocalHead::scope`), one step out, as `Locals::find` steps out of a local's body. A
    // block of only `use` items and fns is no module of the names library, so its import was
    // read nowhere else (alloc's `custom_owner_from_box`: `use core::ptr::NonNull;` then
    // `unsafe fn drop_box_raw<T: ?Sized>(ptr: NonNull<T>)`: E0412; ladder rungs f3-dyn,
    // x0-ref-11-deref-unsized, x0-ref-12-wide-ptr-eq; tests/front2_block_use_types.rs). Any
    // other body's signature path is its module's.
    let declared;
    let Some((owner, scope)) = body.locals.scope_or_declared(body.owner, view.path(path)?.scope.map(|s| s.0)) else {
        return Ok(None);
    };
    let body = if owner == body.owner {
        body
    } else {
        declared = super::block_type_uses::BodyScope { owner, ..*body };
        &declared
    };
    // Body lowering already put the first token's mark in the path's view. An opaque
    // token names the definition module even if that module also encloses the invocation.
    if !invocation_name(absolute, first, view.mark_of_path(path)?) {
        return Ok(None);
    }
    // The first segment's namespace: the asked one for a one-segment path, else the type
    // namespace (the Reference, "Paths": every segment before the last names a module, a type or
    // a trait), as `value_prefix` reads it. A one-name const argument asked in the value
    // namespace (types.rs `path_args`) read a block's `const` in the type namespace, found
    // nothing and fell to the module.
    let first_ns = if segments.len() == 1 { ns } else { crate::resolve::Ns::Type };
    let local_ns = match first_ns {
        crate::resolve::Ns::Type => LocalNs::Type,
        crate::resolve::Ns::Value => LocalNs::Value,
    };
    let row = body.locals.find(body.owner, Some(scope), first, local_ns);
    let hit = super::glob_uses::before(body.locals, resolver, body.module, body.owner, scope, first, first_ns, row.as_ref(), body.alloc)
        .map_err(|gap| Why::Unsupported(gap.form, gap.range))?;
    if let Some(hit) = hit {
        // A direct declaration keeps the original first segment. A glob prepends its path.
        if !hit.abs && hit.dollar.is_none() && hit.path.as_slice() == [first] {
            return super::item_site::resolve_written(resolver, marks, hit.at, view, path, absolute, segments, ns, at).map(Some);
        }
        let mut through = hit.path;
        let prefix = u32::try_from(through.len()).map_err(|_| Why::Unsupported(super::glob_uses::TYPE_THROUGH_GLOB, at))?;
        with alloc = through.get().1 { through.extend_from_slice(tail) };
        let target = resolver.path_with(hit.at, hit.dollar, hit.abs, &through, ns).map_err(|e| Why::Resolve(e, at))?;
        let rest = target.consumed.checked_sub(prefix).ok_or(Why::Unsupported(super::glob_uses::TYPE_THROUGH_GLOB, at))?;
        return Ok(Some(crate::resolve::Target { consumed: rest.checked_add(1).ok_or(Why::Unsupported(super::glob_uses::TYPE_THROUGH_GLOB, at))?, ..target }));
    }
    let Some(row) = row else { return Ok(None) };
    if row.kind == LocalKind::Use {
        return super::block_type_uses::through_use(resolver, marks, body, scope, view, path, absolute, segments, ns, at);
    }
    let module = row.module.ok_or(Why::Unsupported(row.kind.unplaced(), at))?;
    super::item_site::resolve_written(resolver, marks, module, view, path, absolute, segments, ns, at).map(Some)
}

/// A planted bug for the test that must catch it (rule 8): the table answers the CALLING
/// block's module for a block an expansion wrote.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Planted {
    #[default]
    None,
    CallingModuleForExpansions,
}

/// Why a body's scope table was not built, naming the rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScopeRefused {
    /// A row of the lowered record did not read (a record whose bytes are wrong).
    Record(TextAt),
    /// A scope's `{` is no brace group of the scan of the text that wrote it: the lowering and
    /// the names library's scan disagree about the block.
    ScopeNotScanned { scope: u32 },
    /// A scope's parent is not written before it (the lowering writes scopes outermost first).
    ParentAfterChild { scope: u32 },
    /// An expansion's text does not balance its brackets: its blocks cannot be numbered
    /// (`expanded_blocks::StatementsRefused::Unbalanced`).
    ExpansionUnbalanced { expansion: u32 },
}

impl ScopeRefused {
    /// The refusal's words (a front2 `Why::Unsupported` form).
    pub fn form(self) -> &'static str {
        match self {
            ScopeRefused::Record(_) => "a lowered body whose scope rows do not read",
            ScopeRefused::ScopeNotScanned { .. } => {
                "a block of a body that the scan of the text that wrote it does not see: which module the block is cannot be read (statement.item.scope)"
            }
            ScopeRefused::ParentAfterChild { .. } => "a lowered body whose block scopes are not written outermost first",
            ScopeRefused::ExpansionUnbalanced { .. } => {
                "a macro expansion in a body whose brackets do not balance: its blocks (the scope of the items it declares) cannot be read"
            }
        }
    }
}

impl From<TextAt> for ScopeRefused {
    fn from(t: TextAt) -> ScopeRefused {
        ScopeRefused::Record(t)
    }
}

impl From<blaze_zir::body::BadRow> for ScopeRefused {
    fn from(b: blaze_zir::body::BadRow) -> ScopeRefused {
        ScopeRefused::Record(TextAt::Row(b))
    }
}

/// A body's scope table: per lowered scope (by `ScopeId`), where its names are read, and the
/// hand block of the body's scan it is (`None` for the outermost scope and a block an
/// expansion wrote).
pub struct ScopeTable<'a> {
    pub scopes: Covariant<'a, Vec<ScopeAt>>,
    pub hand_blocks: Covariant<'a, Vec<Option<u32>>>,
}

impl ScopeTable<'_> {
    /// Where the names of scope `s` are read; `None` for a scope the body does not have.
    pub fn at(&self, s: u32) -> Option<ScopeAt> {
        self.scopes.as_slice().get(u32_idx(s)).copied()
    }
}

/// One expansion the table reads: its blocks as the names library numbers them, the names key
/// of its call (`None`: the call is not a statement call of a block the library filed), and
/// the module of each of its blocks (`None` for block 0, the calling block, and every block
/// not written).
pub(super) struct Expanded<'a> {
    pub(super) blocks: ExpansionBlocks<'a>,
    pub(super) call: Option<LibKey>,
    pub(super) modules: Covariant<'a, Vec<Option<LibKey>>>,
}

/// A body's expansions as [`expanded`] reads them: each one's text and where its call stands.
/// Two sources give them: the finished record's [`ZirBodyView`] (the table, built after the
/// lowering), and the lowering's expansions so far, [`blaze_zir::body::Expansions`] (the macro
/// resolver, front2 scoped.rs, which reads a call's block while the body is lowered). Both
/// read the same columns, so a block is keyed the same way by both.
pub(super) trait ExpansionTexts {
    fn text_of(&self, j: u32) -> Result<&str, ScopeRefused>;
    fn call_of(&self, j: u32) -> Result<CallAt, ScopeRefused>;
}

impl ExpansionTexts for ZirBodyView<'_> {
    fn text_of(&self, j: u32) -> Result<&str, ScopeRefused> {
        Ok(self.expansion_text(j)?)
    }

    fn call_of(&self, j: u32) -> Result<CallAt, ScopeRefused> {
        Ok(self.expansion_call_at(j)?)
    }
}

impl ExpansionTexts for blaze_zir::body::Expansions<'_> {
    fn text_of(&self, j: u32) -> Result<&str, ScopeRefused> {
        self.text(j).ok_or(ScopeRefused::Record(TextAt::Row(blaze_zir::body::BadRow { column: "expansion_starts", tag: u16::MAX })))
    }

    fn call_of(&self, j: u32) -> Result<CallAt, ScopeRefused> {
        self.call_at(j).ok_or(ScopeRefused::Record(TextAt::Row(blaze_zir::body::BadRow { column: "expansion_calls", tag: u16::MAX })))
    }
}

/// Borrowed view of a body's `blaze-scope` hand block modules and direct item-level call keys.
#[derive(Clone, Copy)]
pub(super) struct HandBlocks<'a> {
    /// Module key for each hand `{ ... }` block of `nested.blocks`.
    pub(super) modules: &'a [Option<LibKey>],
    /// Module key for [`blaze_scope::blocks::HEAD_BLOCK_MODULE`] when a library body's own text
    /// has direct unbraced macro calls (`nested.head_calls`).
    pub(super) head_module: Option<LibKey>,
    /// Direct mapping from item-relative call start offset (`CallAt::Item { start }`) to the
    /// enclosing owner item's `blaze-scope` `MacroCall` key, used for synthetic head-level
    /// anonymous constants (`HeadAnon`) whose calls may live in either `owner_nested.calls` or
    /// `owner_nested.head_calls`.
    pub(super) call_keys: &'a [(u32, LibKey)],
}

/// Owned counterpart of [`HandBlocks`] returned by `Locals::body_block_modules`.
pub enum OwnedHandBlocks<'a> {
    /// Module keys in the names library's block order.
    Library {
        body: LibKey,
        modules: Covariant<'a, Vec<Option<LibKey>>>,
        head_module: Option<LibKey>,
    },
    /// Synthetic constants map their blocks and direct calls to the enclosing item.
    Mapped {
        modules: Covariant<'a, Vec<Option<LibKey>>>,
        call_keys: Covariant<'a, Vec<(u32, LibKey)>>,
    },
}

impl<'a> OwnedHandBlocks<'a> {
    /// Import the names library's block keys once, before any scope lookups.
    pub(super) fn library(krate: CrateItemKey, body: LibKey, nested: &Nested<'_>, alloc: Alloc<'a>) -> Self {
        // Only nested items and statement calls can introduce a block module.
        // Keep the block ordinals but avoid the library's scratch tables when both are absent.
        let modules = with alloc = alloc {
            let keys = if nested.items.is_empty() && nested.calls.is_empty() {
                Vec::from_elem(None, nested.blocks.len())
            } else {
                let keys = blaze_scope::blocks::block_modules(krate, body, nested, alloc);
                Vec::from_slice(&keys)
            };
            Covariant::new(keys, alloc)
        };
        let head_module = (!nested.head_calls.is_empty()).then(|| blaze_scope::blocks::head_call_module(krate, body));
        Self::Library { body, modules, head_module }
    }

    pub(super) fn as_ref(&self) -> HandBlocks<'_> {
        match self {
            Self::Library { modules, head_module, .. } => HandBlocks {
                modules: modules.as_slice(),
                head_module: *head_module,
                call_keys: &[],
            },
            Self::Mapped { modules, call_keys } => HandBlocks {
                modules: modules.as_slice(),
                head_module: None,
                call_keys: call_keys.as_slice(),
            },
        }
    }
}

/// Expansion `j`'s blocks as the names library numbers and keys them ([`Expanded`]): its
/// call's key from where the call stands, in the item's text `nested` (whose blocks' modules
/// are `hand`) or in its writer's expansion, which `made` holds at the writer's index (a
/// writer's index is below its calls', so it is made first); then each written block's
/// module under that key. The module doc's "The identities" states the keys.
pub(super) fn expanded<'a, E: ExpansionTexts + ?Sized>(
    krate: CrateItemKey,
    nested: &Nested<'_>,
    hand: Option<HandBlocks<'_>>,
    texts: &E,
    j: u32,
    made: &[Option<Expanded<'a>>],
    alloc: Alloc<'a>,
) -> Result<Expanded<'a>, ScopeRefused> {
    let text = texts.text_of(j)?;
    let blocks = expansion_blocks(text, alloc).map_err(|_| ScopeRefused::ExpansionUnbalanced { expansion: j })?;
    let call = match texts.call_of(j)? {
        CallAt::Item { start } => hand.and_then(|h| {
            if let Some(&(_, direct)) = h.call_keys.iter().find(|&&(at, _)| at == start) {
                return Some(direct);
            }
            if let Some((block, n)) = statement_call(nested, start) {
                let owner = h.modules.get(u32_idx(block)).copied().flatten()?;
                return Some(key_of(krate, owner, "MacroCall", "", n));
            }
            let head_mod = h.head_module?;
            let n = head_call(nested, start)?;
            Some(key_of(krate, head_mod, "MacroCall", "", n))
        }),
        CallAt::Expansion { expansion: writer, start } => match made.get(u32_idx(writer)).and_then(|w| w.as_ref()) {
            Some(w) => w.call.and_then(|k| {
                let (block, n) = statement_call(&w.blocks.nested, start + WRAP_OPEN)?;
                // A call at the writer's top level is a call of the writer's fragment,
                // keyed under the writer's call; one in a block, under that block's module.
                let owner = (if block == 0 { Some(k) } else { w.modules.as_slice().get(u32_idx(block)).copied().flatten() })?;
                Some(key_of(krate, owner, "MacroCall", "", n))
            }),
            None => None,
        },
    };
    let written = call.filter(|_| blocks.ordinals.iter().any(Option::is_some));
    let modules: Covariant<'a, Vec<Option<LibKey>>> = if let Some(k) = written {
        let block_count = blocks.nested.blocks.len();
        let mut modules = Covariant::new(with alloc = alloc { Vec::with_capacity(block_count.min(4096)) }, alloc);
        with alloc = alloc { modules.resize(block_count, None) };
        for (b, block) in blocks.nested.blocks.iter().enumerate() {
            let Some(ordinal) = blocks.ordinals.get(b).copied().flatten() else { continue };
            // A written block's parent is written (or is block 0) and comes first.
            let outer = match block.parent {
                None | Some(0) => Some(k),
                Some(p) => usize::try_from(p).ok().and_then(|idx| modules.as_slice().get(idx).copied().flatten()),
            };
            let name = expansion_block_name(k, ordinal, alloc);
            if let Some(slot) = modules.get_mut(b) {
                *slot = outer.map(|o| key_of(krate, o, "mod", name.as_str(), 0));
            }
        }
        modules
    } else {
        Covariant::new(Vec::new(), alloc)
    };
    Ok(Expanded { blocks, call, modules })
}

/// The statement call of `nested` that starts at `start` (an exact place, never a range
/// holding it): its block and its place among that block's statement calls. The lowering's
/// call node starts at its first outer attribute or at its path, and the scan's call at its
/// statement's start or its path: each is one of THIS call's own anchors, which no other
/// call shares.
pub(super) fn statement_call(nested: &Nested<'_>, start: u32) -> Option<(u32, u32)> {
    let i = nested.calls.iter().position(|c| c.range.start == start || c.path.start == start)?;
    let block = nested.calls.get(i)?.block;
    let prefix = nested.calls.get(..i)?;
    let n = u32::try_from(prefix.iter().filter(|c| c.block == block).count()).ok()?;
    Some((block, n))
}

/// The top-level unbraced call of `nested.head_calls` that starts at `start`: its ordinal in
/// [`blaze_scope::blocks::HEAD_BLOCK_MODULE`].
pub(super) fn head_call(nested: &Nested<'_>, start: u32) -> Option<u32> {
    let i = nested.head_calls.iter().position(|c| c.range.start == start || c.path.start == start)?;
    u32::try_from(i).ok()
}

/// The scope table of the body lowered to `view`: its crate `krate`, its module
/// `body_module`, the scan of its item's text `nested`, and each scanned block's module
/// (`blaze_scope::blocks::block_modules`), `None` when the body is no item or member of the
/// library (a local item's own body). `alloc` holds the table and the expansions' scans.
pub fn build<'a>(
    krate: CrateItemKey,
    body_module: LibKey,
    view: &ZirBodyView<'_>,
    nested: &Nested<'_>,
    hand: Option<HandBlocks<'_>>,
    planted: Planted,
    alloc: Alloc<'a>,
) -> Result<ScopeTable<'a>, ScopeRefused> {
    let scopes = view.scopes.len();
    let expansions = view.expansion_keys.len();
    // The expansions a scope stands in, and every expansion whose text holds such a call:
    // the call's key needs its writer's blocks. Allocated lazily only when a scope actually comes
    // from an expansion, keeping expansion-free and expression-macro bodies zero-alloc here.
    let mut needed = Covariant::new(Vec::new(), alloc);
    let mut max_needed: Option<usize> = None;
    for s in 0..scopes {
        let s_u32 = u32::try_from(s).map_err(|_| ScopeRefused::Record(TextAt::Row(blaze_zir::body::BadRow { column: "scopes", tag: u16::MAX })))?;
        let ScopeOrigin::Expansion { expansion, .. } = view.scope_origin(ScopeId(s_u32))? else { continue };
        if needed.is_empty() && expansions > 0 {
            with alloc = alloc {
                needed.resize(expansions, false);
            }
        }
        let mut e = expansion;
        // Each step goes to an earlier expansion (`ZirBodyView::expansion_call_at`): at most one step
        // per expansion.
        for _ in 0..=expansions {
            let e_idx = usize::try_from(e).map_err(|_| ScopeRefused::Record(TextAt::Row(blaze_zir::body::BadRow { column: "scopes", tag: u16::MAX })))?;
            match needed.as_mut_slice().get_mut(e_idx) {
                Some(slot) if !*slot => {
                    *slot = true;
                    max_needed = Some(max_needed.map_or(e_idx, |prev| prev.max(e_idx)));
                }
                Some(_) => break,
                None => return Err(ScopeRefused::Record(TextAt::Row(blaze_zir::body::BadRow { column: "scopes", tag: u16::MAX }))),
            }
            match view.expansion_call_at(e)? {
                CallAt::Item { .. } => break,
                CallAt::Expansion { expansion: writer, .. } => e = writer,
            }
        }
    }
    // Each needed expansion in order: a writer's index is below its calls' (the ZirBodyView's rule),
    // so its key and modules are made first.
    let made_len = max_needed.map_or(0, |last| last.saturating_add(1));
    let mut made = Covariant::new(with alloc = alloc { Vec::with_capacity(made_len.min(4096)) }, alloc);
    for j in 0..made_len {
        if !needed.as_slice().get(j).copied().unwrap_or(false) {
            with alloc = alloc { made.push(None) };
            continue;
        }
        let j_u32 = u32::try_from(j).map_err(|_| ScopeRefused::Record(TextAt::Row(blaze_zir::body::BadRow { column: "expansion_keys", tag: u16::MAX })))?;
        let one = expanded(krate, nested, hand, view, j_u32, &made, alloc)?;
        with alloc = alloc { made.push(Some(one)) };
    }
    let mut table = ScopeTable {
        scopes: Covariant::new(with alloc = alloc { Vec::with_capacity(scopes.min(4096)) }, alloc),
        hand_blocks: Covariant::new(with alloc = alloc { Vec::with_capacity(scopes.min(4096)) }, alloc),
    };
    for s in 0..scopes {
        let s_u32 = u32::try_from(s).map_err(|_| ScopeRefused::Record(TextAt::Row(blaze_zir::body::BadRow { column: "scopes", tag: u16::MAX })))?;
        let id = ScopeId(s_u32);
        let parent = match view.scope(id)?.parent {
            None => body_module,
            Some(p) => match usize::try_from(p.0).ok().and_then(|idx| table.scopes.as_slice().get(idx)) {
                Some(at) => at.module(),
                None => return Err(ScopeRefused::ParentAfterChild { scope: s_u32 }),
            },
        };
        let (at, hand_block) = match view.scope_origin(id)? {
            ScopeOrigin::Unwritten => (ScopeAt::Inherits(parent), None),
            ScopeOrigin::Item { open } => {
                // `nested.blocks` is pushed in left-to-right lex order, so `blk.open` is strictly sorted.
                let b = nested.blocks.binary_search_by_key(&open, |blk| blk.open).map_err(|_| ScopeRefused::ScopeNotScanned { scope: s_u32 })?;
                let at = match hand {
                    Some(h) => match h.modules.get(b).copied().flatten() {
                        Some(m) => ScopeAt::Own(m),
                        None => ScopeAt::Inherits(parent),
                    },
                    None => ScopeAt::Unfiled(parent),
                };
                let b_u32 = u32::try_from(b).map_err(|_| ScopeRefused::ScopeNotScanned { scope: s_u32 })?;
                (at, Some(b_u32))
            }
            ScopeOrigin::Expansion { expansion, open } => {
                let e = usize::try_from(expansion)
                    .ok()
                    .and_then(|idx| made.as_slice().get(idx))
                    .and_then(|e| e.as_ref())
                    .ok_or(ScopeRefused::ScopeNotScanned { scope: s_u32 })?;
                let target_open = open.saturating_add(WRAP_OPEN);
                let b = e.blocks.nested.blocks.binary_search_by_key(&target_open, |blk| blk.open).map_err(|_| ScopeRefused::ScopeNotScanned { scope: s_u32 })?;
                let at = match (e.blocks.ordinals.get(b).copied().flatten(), e.modules.as_slice().get(b).copied().flatten()) {
                    (None, _) => ScopeAt::Inherits(parent),
                    (Some(_), Some(_)) if planted == Planted::CallingModuleForExpansions => ScopeAt::Own(parent),
                    (Some(_), Some(m)) => ScopeAt::Own(m),
                    (Some(_), None) => ScopeAt::Unfiled(parent),
                };
                (at, None)
            }
        };
        with alloc = alloc {
            table.scopes.push(at);
            table.hand_blocks.push(hand_block);
        }
    }
    Ok(table)
}
