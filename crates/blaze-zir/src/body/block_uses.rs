//! The `use` declarations of a body's blocks, as an identifier pattern sees them.
//!
//! The Reference, "Use declarations": "Use declarations may appear in modules and blocks,
//! usually at the top." and, "Glob imports": "The `*` character may be used as the last segment
//! of a `use` path to import all importable entities from the entity of the preceding segment."
//! So after `use E::*;` in a block, a pattern `A` in that block is the VARIANT `E::A`, never a
//! binding (the Reference, "Identifier patterns": "Path patterns take precedence over
//! identifier patterns"). The lowering does not read a module's names, so it hands the world
//! the `use` items around the pattern, innermost block first, and the world answers
//! ([`ValueNames::value_name_by_uses`]).
//!
//! The order is the Reference's ("Name resolution", [names.resolution.expansion.imports.shadowing]):
//! "Names introduced via use declarations in an outer scope are shadowed by candidates in the
//! same namespace with the same name from an inner scope"; and ("Use declarations", "Glob
//! imports") "Items and named imports are allowed to shadow names from glob imports in the same
//! namespace." So: a block's own item, then that block's `use`s, then the block around it. The
//! `use`s handed over are therefore those of the blocks INSIDE the nearest block that declares
//! a value item of the name (that block's item wins over its own globs), or of every block
//! around the pattern when no block declares one.
//!
//! Every question is a row of the record's read list (`value_reads`, flagged [`BY_USES`]):
//! [`reads_hold`] asks each again.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};
use parser::SyntaxKind::USE;

use crate::body::form::{BadRow, LocalItem, NameIdx, Node, ScopeId};
use crate::body::resolve_local;
use crate::body::view::{TextAt, ZirBodyView};
use crate::body::{ValueName, ValueNames};
use crate::{Guarded, scratch::vector};

/// A read-list row's flag: the name was asked through the `use`s of the blocks around the
/// pattern; `b` is the pattern's block. A row with no flag is the module's answer.
pub const BY_USES: u16 = 1;
/// With [`BY_USES`]: no `use` binds the name (the row's answer is [`ValueName::Nothing`], and
/// the block's item or the module was asked next).
pub const UNBOUND: u16 = 2;
/// With [`BY_USES`]: a block around the pattern declares a value item of the name, and only
/// the `use`s of the blocks inside that block were asked.
pub const OWN_ITEM: u16 = 4;

/// One `use` item declared in a block around a pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockUse<'a> {
    /// How many blocks out from the pattern's own block it is declared (0: the same block).
    pub depth: u32,
    /// The item's text, attributes and `;` included.
    pub text: &'a str,
    /// The block it is declared in: where its path is read is that block's (the world's scope
    /// table, by the scope's [`crate::body::scope_origin::ScopeOrigin`]).
    pub scope: ScopeId,
    /// Where it is shown in the enclosing item ([`ZirBodyView::site`]), for a refusal's words only:
    /// never a key, never a lookup.
    pub shown: blaze_surface::Range,
    /// Its range in the view: the marks of its words ([`ZirBodyView::marks_in`], a start in
    /// [`Self::text`] each), so a `$crate` a macro wrote in it is read as the MACRO's crate
    /// (clap_builder's `value_parser!` writes `use $crate::builder::impl_prelude::*;`).
    pub range: crate::body::view::BodyRange,
}

/// What the `use`s around a pattern make of its name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Asked {
    /// No `use` is declared in the blocks asked: nothing was asked.
    NoUses,
    /// A `use` binds the name in the value namespace.
    Bound(ValueName),
    /// None does.
    Unbound,
}

/// The `use` items of the blocks around `scope`, innermost first, and the names of the other
/// items those blocks declare.
pub struct InScope<'a, 'b> {
    pub uses: Guarded<'a, Vec<BlockUse<'b>>>,
    /// The names of the blocks' own items (any namespace): a `use` path that starts with one
    /// names an item of a block, which the world reads at the block's module or refuses.
    pub locals: Guarded<'a, Vec<&'b str>>,
}

/// Each block owns its item rows. A malformed record reusing one block's
/// list at every ancestor would otherwise multiply work and storage by depth.
pub(super) fn scoped_item(v: &ZirBodyView<'_>, row: Node, scope: ScopeId) -> Result<LocalItem, TextAt> {
    let item = v.local_item(row)?;
    if item.scope != Some(scope) {
        return Err(TextAt::Row(BadRow { column: "local items", tag: row.tag }));
    }
    Ok(item)
}

/// The `use`s and item names of the blocks around `scope`. With `own_item`, only those inside
/// the nearest block that declares `name` in the value namespace.
pub fn in_scope<'a, 'b>(
    v: &ZirBodyView<'b>,
    scope: ScopeId,
    name: u64,
    own_item: bool,
) -> Result<InScope<'a, 'b>, TextAt> using alloc: Alloc<'a> {
    let mut found = InScope {
        uses: vector::<BlockUse<'b>>(alloc).freeze(),
        locals: vector::<&'b str>(alloc).freeze(),
    };
    let mut at = Some(scope);
    let mut depth = 0u32;
    // A chain is at most as long as the scopes column: a cycle is a malformed record.
    for _ in 0..=v.scopes.len() {
        let Some(s) = at else { return Ok(found) };
        let block = v.scope(s)?;
        let uses_before = found.uses.len();
        let mut declares = false;
        for &row in v.rows(block.items)? {
            let item = scoped_item(v, row, s)?;
            if item.syntax == u16::from(USE) {
                found.uses.value_mut().push(BlockUse {
                    depth,
                    text: v.text_at(item.range)?,
                    scope: s,
                    shown: v.site(item.range)?,
                    range: item.range,
                });
            } else if let Some(n) = item.name {
                if own_item && v.name(n)? == name {
                    declares |= resolve_local::value(v, item, n)?.is_some();
                }
                found.locals.value_mut().push(v.name_text(n)?);
            }
        }
        if own_item && declares {
            // The block's own item wins over the block's `use`s.
            found.uses.value_mut().truncate(uses_before);
            return Ok(found);
        }
        at = block.parent;
        depth = depth.checked_add(1).ok_or(TextAt::Row(BadRow { column: "scopes", tag: u16::MAX }))?;
    }
    Err(TextAt::Row(BadRow { column: "scopes", tag: u16::MAX }))
}

/// Asks `names` what `name`, an identifier pattern written in `scope`, is through the `use`s
/// around it. Set `own_item` when a block declares the name in the value namespace.
pub fn ask(
    v: &ZirBodyView<'_>,
    scope: ScopeId,
    name: NameIdx,
    own_item: bool,
    names: &mut dyn ValueNames,
) -> Result<Asked, TextAt> using alloc: Alloc<'_> {
    let found = in_scope(v, scope, v.name(name)?, own_item)?;
    ask_found(v, name, &found, names)
}

fn ask_found(
    v: &ZirBodyView<'_>, name: NameIdx, found: &InScope<'_, '_>, names: &mut dyn ValueNames,
) -> Result<Asked, TextAt> {
    if found.uses.is_empty() {
        return Ok(Asked::NoUses);
    }
    Ok(match names.value_name_by_uses(v, v.name_text(name)?, &found.uses, &found.locals) {
        Some(answer) => Asked::Bound(answer),
        None => Asked::Unbound,
    })
}

/// Each visible import list depends only on the starting block and the nearest
/// block declaring the value. Share it across names, including during replay.
pub(super) struct Lookup<'a, 'b> {
    items: resolve_local::Items<'a>,
    lists: crate::scratch::Guarded<'a, Map<(u32, Option<u32>), InScope<'a, 'b>>>,
}

impl<'a, 'b> Lookup<'a, 'b> {
    pub(super) fn new(alloc: Alloc<'a>) -> Self {
        Self {
            items: resolve_local::Items::new(alloc),
            lists: crate::scratch::guard(Map::new(), alloc),
        }
    }

    pub(super) fn resolve(
        &mut self, v: &ZirBodyView<'b>, scope: ScopeId, name: NameIdx, names: &mut dyn ValueNames,
    ) -> Result<(Option<ValueName>, Asked), TextAt> using alloc: Alloc<'a> {
        let hash = v.name(name)?;
        let (owner, uses) = self.items.lookup(v, scope, hash)?;
        let local = owner.map(|(_, answer)| answer);
        if !uses {
            return Ok((local, Asked::NoUses));
        }
        let key = (scope.0, owner.map(|(s, _)| s.0));
        if !self.lists.contains_key(&key) {
            let found = in_scope(v, scope, hash, owner.is_some())?;
            self.lists.insert(key, found);
        }
        let found = self.lists.get(&key).ok_or(TextAt::Row(BadRow { column: "scopes", tag: u16::MAX }))?;
        Ok((local, ask_found(v, name, found, names)?))
    }
}

/// The read-list row of one question [`ask`] answered; `None` for [`Asked::NoUses`].
pub fn read_row(name: NameIdx, scope: ScopeId, own_item: bool, asked: Asked) -> Option<Node> {
    let own = if own_item { OWN_ITEM } else { 0 };
    match asked {
        Asked::NoUses => None,
        Asked::Bound(answer) => {
            Some(Node { a: name.0, b: scope.0, flags: BY_USES | own, ..Node::of(answer.code()) })
        }
        Asked::Unbound => Some(Node {
            a: name.0,
            b: scope.0,
            flags: BY_USES | UNBOUND | own,
            ..Node::of(ValueName::Nothing.code())
        }),
    }
}

/// Whether every answer of `view`'s read list still holds: the module's
/// ([`ValueNames::value_name`]) and those through the blocks' `use`s. When one does not (a glob
/// import's enum gained a variant of a name the body binds), the body is lowered again.
pub fn reads_hold(
    view: &ZirBodyView<'_>,
    names: &mut dyn ValueNames,
) -> Result<bool, TextAt> using alloc: Alloc<'_> {
    let mut blocks = Lookup::new(alloc);
    for row in view.value_reads.iter() {
        let Some(answer) = ValueName::of_code(row.tag) else {
            return Err(TextAt::Row(BadRow { column: "value_reads", tag: row.tag }));
        };
        let name = NameIdx(row.a);
        if row.flags & BY_USES == 0 {
            if names.value_name(view.name_text(name)?) != answer {
                return Ok(false);
            }
            continue;
        }
        let was = if row.flags & UNBOUND != 0 { Asked::Unbound } else { Asked::Bound(answer) };
        let (local, asked) = blocks.resolve(view, ScopeId(row.b), name, names)?;
        if local.is_some() != (row.flags & OWN_ITEM != 0) || asked != was {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::{Asked, BY_USES, Lookup, NameIdx, OWN_ITEM, ScopeId, UNBOUND, ValueName, reads_hold};
    use crate::body::{Edition, NoModule, Pat, PatId, TestCfg, lower_body};

    #[test]
    fn pattern_lookup_skips_type_items_and_lexes_constructor_trivia() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for text in [
            "fn f() { type C = u8; const C: u8 = 1; let C = 1; }",
            "fn f() { const C: u8 = 1; { type C = u8; let C = 1; } }",
            "fn f() { const C: u8 = 1; { struct C { x: u8 } let C = 1; } }",
            "fn f() { struct S /* comment */; let S = (); }",
            "fn f() { struct/**/r#S /* nested /* ; */ */ // line\n; let S = (); }",
        ] {
            let body = lower_body(text, Edition::E2024, &mut TestCfg, &mut NoModule, alloc)
                .map_err(|_| text)?;
            let view = body.view();
            assert!(matches!(view.pat(PatId(0)), Ok(Pat::Path(_))), "{text}");
            assert!(view.value_reads.is_empty(), "{text}");
        }
        Ok(())
    }

    #[test]
    fn inner_imports_survive_type_names_and_share_one_list_on_replay() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let body = lower_body(
            "fn f() { const C: u8 = 1; const D: u8 = 2; { type C = u8; use m::*; let C = 1; let D = 2; } }",
            Edition::E2024, &mut TestCfg, &mut NoModule, alloc,
        ).map_err(|_| "lower inner imports")?;
        let view = body.view();
        assert_eq!(view.value_reads.len(), 2);
        let mut blocks = Lookup::new(alloc);
        for row in view.value_reads {
            assert_eq!(row.flags, BY_USES | OWN_ITEM | UNBOUND);
            let (local, asked) = with alloc = alloc {
                blocks.resolve(&view, ScopeId(row.b), NameIdx(row.a), &mut NoModule)
            }.map_err(|_| "resolve block import")?;
            assert_eq!(local, Some(ValueName::Const));
            assert_eq!(asked, Asked::Unbound);
        }
        assert_eq!(blocks.lists.len(), 1);
        let held = with alloc = alloc { reads_hold(&view, &mut NoModule) }
            .map_err(|_| "replay block reads")?;
        assert!(held);
        Ok(())
    }
}
