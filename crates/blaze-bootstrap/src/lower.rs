//! Generic-aware ZIR type, predicate, attribute, effect-mark, and signature lowering for Stage-1
//! `blaze-bootstrap`.
//!
//! Handles type & const generic parameter scopes (`ParamScope`), `Self` substitution, anchored
//! qualified paths (`<T as Trait<A>>::Assoc` -> `PNode::Alias`), trait object `dyn Trait` lowering
//! (`PortableTys::dynamic`), argument-position `impl Trait`, generic bounds & `where` clauses
//! (`PClause::Trait`, `PClause::Projection`, `PClause::Const`, `PClause::ForFields`, plus implicit
//! `Sized` unless `?Sized`), purity/repr/valid-range attributes, and full `LangItem` mapping.

use blaze_build::compiled_world::item_key_from_content_id;
use blaze_build::layout::{IntRepr, ReprAttrs, ValidRange};
use blaze_expand::{
    ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, MacroDefinition, Place, PlaceOf,
    ProcCall, Produced, TokenStream,
};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_id::{CrateItemKey, ItemKey as ScopeItemKey};
use blaze_ids::{ContentId, Hasher};
use blaze_lir::func::{FnAttrs, Inline};
use blaze_own::{Alloc, DropWith, LinearGuard, cap};
use blaze_scope::names::{PathError, Resolved, Why, Written};
use blaze_scope::resolve::{At, CrateNames, Names};
use blaze_surface::{DefKind, ItemDetail, Namespace, PathKind};
use blaze_ty::effect_ty::EffectSet;
use blaze_typeck::dyn_compat::{FnFacts, MemberFacts, MemberShape, Receiver};
use blaze_typeck::typed_body::const_eval_seam::ConstUsingCaps;
use blaze_typeck::zir::{Refused, parse_pattern_type, pattern_type};
use blaze_typeck::{
    Abi, DiscrRepr, FloatTy, FnPtrHeader, IntTy, ItemKey, LangItem, List, Mutbl, Name, PClause,
    PNode, PTy, PTys, PortableTys, Prim, Safety, ScopeId, TraitFlags, TypeAttrs, UintTy, UsingParam,
};
use blaze_zir::body::form::{
    self, Bound, ConstIdx, GenericArg, GenericParam, Param, PathIdx, SegKind, Segment,
    SelfKind, TypeId, TypeRef, WherePred,
};
use blaze_zir::body::machine::sig;
use blaze_zir::body::mark_site::{SiteRefused, TextMark, site_of};
use blaze_zir::body::view::{BodyRange, ZirBodyView, head};

use crate::guarded::{Buffer, Text};

/// Metadata indexed for every top-level or member item discovered in `blaze-scope::resolve::Names`.
#[derive(Clone, Copy)]
pub struct IndexedItem<'n> {
    pub scope_key: ScopeItemKey,
    pub krate: usize,
    pub module: ScopeItemKey,
    pub detail: ItemDetail,
    /// The enclosing extern block supplies the ABI for functions and identifies
    /// foreign types among declarations outlined as type aliases.
    pub foreign_abi: Option<Abi>,
    pub name: Option<&'n str>,
    pub text: &'n str,
    /// Enclosing `trait` or `impl` item key if this item is an associated member.
    pub container: Option<ItemKey>,
    /// Expansion inside a trait or impl that wrote this member, if any.
    pub written_by: Option<ScopeItemKey>,
    pub local_marks: Option<blaze_zir::body::mark_site::TextMarks<'n>>,
    pub local_location: Option<(blaze_scope::task::Loc, bool)>,
}

/// Converts a 32-byte `blaze_id::ItemKey` to its 16-byte `blaze_typeck::ItemKey` prefix.
#[inline]
pub fn to_tc_key(key: ScopeItemKey) -> ItemKey {
    item_key_from_content_id(key.0)
}

/// Local symbol for instances, relocations and const records. Only the
/// constant evaluator handles the `BlazeCodeId` intrinsic.
pub fn item_symbol_id(item: ItemKey) -> ContentId {
    let mut h = Hasher::new("blaze-bootstrap item code 1");
    h.update(&item.0.to_le_bytes());
    h.finish()
}

/// A member span excludes its parent's generic parameters. Index only free
/// definitions at file scope, once per file containing a candidate.
pub(crate) fn free_function_starts<'a>(
    text: &str,
    edition: blaze_surface::Edition,
    alloc: Alloc<'a>,
) -> Map<u32, (), FixedState, Alloc<'a>> {
    let mut starts = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
    if text.len() > crate::index(u32::MAX) {
        return starts;
    }
    let lex = parser::LexedStr::new(blaze_zir::parser_edition(edition), text);
    if lex.errors().next().is_some() {
        return starts;
    }
    let mut delimiters = Buffer::new_in(alloc);
    let mut boundary = true;
    for i in 0..lex.len() {
        // The lexer gives doc attributes their own non-trivia token kinds.
        if lex.kind(i).is_trivia() {
            continue;
        }
        let token = lex.text(i);
        if boundary && delimiters.is_empty() && token == "fn" {
            if let Ok(start) = u32::try_from(lex.text_start(i)) {
                let _ = starts.insert(start, ());
            }
        }
        if token == "(" {
            delimiters.push(")");
        } else if token == "[" {
            delimiters.push("]");
        } else if token == "{" {
            delimiters.push("}");
        } else if matches!(token, ")" | "]" | "}") && delimiters.pop() != Some(token) {
            starts.clear();
            return starts;
        }
        boundary = token == ";" || token == "}";
    }
    if !delimiters.is_empty() {
        starts.clear();
    }
    starts
}

/// Recognize a whole, unexpanded pointer identity definition. The emission
/// directory has no type arguments. Require the declaration itself to put the
/// sole (implicitly Sized) parameter behind a pointer on both sides, and
/// verify the lowered body separately. Reject all attributes, bounds, parent
/// references, const parameters, casts, adjustments and calls.
pub(crate) fn pointer_identity(text: &str, edition: blaze_surface::Edition) -> Option<bool> {
    if text.len() > 1024 {
        return None;
    }
    let lex = parser::LexedStr::new(blaze_zir::parser_edition(edition), text);
    if lex.errors().next().is_some() {
        return None;
    }
    let mut tokens = (0..lex.len()).filter(|&i| !lex.kind(i).is_trivia());
    let ident = |i: usize| (lex.kind(i) == parser::SyntaxKind::IDENT).then(|| lex.text(i));
    if lex.text(tokens.next()?) != "fn" || matches!(ident(tokens.next()?)?, "main" | "r#main") {
        return None;
    }
    if lex.text(tokens.next()?) != "<" {
        return None;
    }
    let ty = ident(tokens.next()?)?;
    if lex.text(tokens.next()?) != ">" || lex.text(tokens.next()?) != "(" {
        return None;
    }
    let arg = ident(tokens.next()?)?;
    if lex.text(tokens.next()?) != ":" {
        return None;
    }
    let pointer = lex.text(tokens.next()?);
    let nonnull = pointer == "&";
    if !nonnull && (pointer != "*" || lex.text(tokens.next()?) != "const") {
        return None;
    }
    if lex.text(tokens.next()?) != ty || lex.text(tokens.next()?) != ")" {
        return None;
    }
    let dash = tokens.next()?;
    let arrow = tokens.next()?;
    if lex.text(dash) != "-" || arrow != dash + 1 || lex.text(arrow) != ">" {
        return None;
    }
    let mut tokens = tokens.map(|i| lex.text(i));
    if tokens.next()? != pointer
        || (!nonnull && tokens.next()? != "const")
        || tokens.next()? != ty || tokens.next()? != "{" || tokens.next()? != arg
        || tokens.next()? != "}" || tokens.next().is_some()
    {
        return None;
    }
    Some(nonnull)
}

#[cfg(test)]
#[test]
fn shape_identity_requires_the_complete_definition() {
    let arena = blaze_own::HeapArena::new();
    let text = "impl<const N: usize> C<N> { fn id<T>(x: &T) -> &T { x } } fn yes<T>(x: &T) -> &T { x }";
    let edition = blaze_surface::Edition::E2021;
    let starts = free_function_starts(text, edition, arena.alloc());
    let classify = |source: &str| pointer_identity(source, edition);
    let legacy = "fn gen<T>(x: &T) -> &T { x }";
    assert_eq!(classify(legacy), Some(true));
    assert_eq!(pointer_identity(legacy, blaze_surface::Edition::E2024), None);
    let offset = |position: Option<usize>| {
        let start = crate::must_some(position, "locate function in fixture");
        crate::must_ok(u32::try_from(start), "function offset fits u32")
    };
    assert!(starts.get(&offset(text.find("fn id"))).is_none());
    assert!(starts.get(&offset(text.find("fn yes"))).is_some());
    assert_eq!(classify("fn id<T>(x: *const T) -> *const T { x }"), Some(false));
    assert_eq!(classify("fn id<A>(p: &A) -> &A { /* } */ p }"), Some(true));
    assert_eq!(classify("pub fn id<A>(p: &A) -> &A { p }"), None);
    assert_eq!(classify("fn main<A>(p: &A) -> &A { p }"), None);
    assert_eq!(classify("fn id<A>(p: &A) -> &A { p } /*"), None);
    assert_eq!(classify("fn id<0>(p: &0) -> &0 { p }"), None);
    assert_eq!(classify("fn id<A>(p: &A) - > &A { p }"), None);
    assert_eq!(classify("fn id<T, const N: usize>(x: &T) -> &T { x }"), None);
    assert_eq!(classify("fn id<T>(x: &T) -> &T { x.clone() }"), None);
    assert_eq!(classify("#[track_caller] fn id<T>(x: &T) -> &T { x }"), None);
    for text in [
        "#[track_caller] fn id<T>(x: &T) -> &T { x }",
        "#[no_mangle] fn id<T>(x: &T) -> &T { x }",
        "#[unsafe(export_name = \"id\")] fn id<T>(x: &T) -> &T { x }",
        "pub(crate) fn id<T>(x: &T) -> &T { x }",
        "/// docs\nfn id<T>(x: &T) -> &T { x }",
        "/* fn id<T>(x: &T) -> &T { x } */",
        "const S: &str = \"fn id<T>(x: &T) -> &T { x }\";",
        "const S: &str = r#\"fn id<T>(x: &T) -> &T { x }\"#;",
        "fn outer() { let x = 1; fn id<T>(x: &T) -> &T { x } }",
        "m! { fn id<T>(x: &T) -> &T { x } }",
    ] {
        let starts = free_function_starts(text, edition, arena.alloc());
        assert!(starts.get(&offset(text.find("fn id"))).is_none(), "{text}");
    }
}

/// Deterministic synthetic key for an item's anonymous const (e.g. `where const { .. }` or enum
/// explicit discriminant `Variant = expr`).
pub fn anon_const_key(owner: ItemKey, tag: u8, ordinal: u32) -> ItemKey {
    let mut h = Hasher::new("blaze-bootstrap anon const 1");
    h.update(&owner.0.to_le_bytes());
    h.update(&[tag]);
    h.update(&ordinal.to_le_bytes());
    item_key_from_content_id(h.finish())
}

/// One generic parameter entry in a `ParamScope`.
#[derive(Clone, Copy, Debug)]
pub struct ParamEntry {
    pub name: Name,
    pub index: u32,
    pub is_const: bool,
    pub const_ty: Option<PTy>,
}

/// Only array lengths have a fixed type. A generic argument's type belongs
/// to the declaration table, even when the expression occurs in a body.
#[derive(Clone, Copy)]
pub enum ConstContext {
    ArrayLength,
    Argument(PTy),
}

/// Group bounds by their subject, preserving source order within each group.
struct ParamBounds<'a> {
    traits: Buffer<'a, (ItemKey, List)>,
    preliminary: usize,
}

/// Lexical scope of parent + own generic type and const parameters in `blaze-typeck` numbering.
///
/// Lifetimes are omitted from portable parameter indices (matching `blaze-typeck`'s erased-region
/// `Param(i)` / `ConstParam(i)` convention).
pub struct ParamScope<'a> {
    // The portable FnPtrHeader carries only ABI, safety and variadic status.
    // Key bounds by written type, since equal portable types can differ here.
    pointer_bounds: Map<u32, EffectSet, FixedState, Alloc<'a>>,
    // Only signature roots have storage for a pointer contract.
    in_component: bool,
    // Aggregate pointer and item diagnostics while lowering a signature.
    pub(crate) effect_marks: Option<crate::effects::Marks>,
    entries: Buffer<'a, ParamEntry>,
    by_name: Map<Name, usize, FixedState, Alloc<'a>>,
    bounds: Buffer<'a, ParamBounds<'a>>,
    // For chains like T::A::B the next subject is the interned projection,
    // including its GAT arguments, rather than a parameter ordinal.
    projection_bounds: Map<PTy, ParamBounds<'a>, FixedState, Alloc<'a>>,
    pub parent_count: u32,
    pub own_count: u32,
    pub declared_count: u32,
    /// Replacement for bare `Self` (e.g. `PNode::Param(0)` in a trait, or the impl's lowered
    /// `self_ty` in an impl block).
    pub self_ty: Option<PTy>,
    /// Trait key when lowering inside a `trait` definition (`Self::Assoc` -> `PNode::Alias`).
    pub self_trait: Option<ItemKey>,
    /// Inside an impl the trait's arguments are not the impl's generic parameters.
    pub self_impl: Option<(ItemKey, List)>,
    pub const_container: Option<ConstContainer<'a>>,
    pub body_owner: Option<ItemKey>,
    /// Scope's original declaration, including for a synthetic anonymous constant.
    pub macro_owner: Option<ScopeItemKey>,
    pub body_modules: Buffer<'a, ScopeItemKey>,
    pub signature_owner: Option<ItemKey>,
    /// The lexical block declaring a local item, outside its signature ZIR.
    pub signature_block: Option<(ItemKey, ScopeId)>,
    pub pending_exprs: Buffer<'a, (ItemKey, BodyRange, Option<ScopeId>, ConstContext)>,
    pub pending_bound: Option<ItemKey>,
    /// Set only while walking the output. Nested `impl Trait` occurrences
    /// share the defining function and are numbered in source preorder.
    pub return_owner: Option<ItemKey>,
    pub return_bounds: Buffer<'a, (ItemKey, Buffer<'a, PClause>)>,
    /// Const generic parameter types `(index, ty)` sorted by `index`.
    pub const_params: Buffer<'a, (u32, PTy)>,
}

/// Follow the same substitutions as portable alias expansion, stopping at
/// a written override or a concrete default. Each step consumes an earlier
/// declaration, even when several defaults forward the same argument.
fn pointer_source(
    tys: PTys<'_>, defaults: &[Option<PTy>], mut slot: u32, written: usize,
) -> Result<u32, Refused> {
    while crate::index(slot) >= written {
        let Some(&Some(default)) = defaults.get(crate::index(slot)) else { break };
        let PNode::Param(previous) = tys.node(default)? else { break };
        if previous >= slot {
            return Err(Refused::Form {
                what: "alias default depends on a non-earlier parameter", range: Default::default(),
            });
        }
        slot = previous;
    }
    Ok(slot)
}

// A selected default may embed an earlier slot through other defaults.
fn default_uses_slot(
    tys: PTys<'_>, defaults: &[Option<PTy>], root: PTy, written: usize, slot: usize,
) -> Result<bool, Refused> {
    let scratch = blaze_own::HeapArena::new();
    let alloc = scratch.alloc();
    let mut work = Buffer::from_slice_in(&[root], alloc);
    let mut seen: Map<PTy, (), FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
    while let Some(ty) = work.pop() {
        if seen.insert(ty, ()).is_some() { continue; }
        let node = tys.node(ty)?;
        if let PNode::Param(param) = node {
            let index = crate::index(param);
            if index == slot { return Ok(true); }
            if index >= written {
                if let Some(&Some(default)) = defaults.get(index) {
                    work.push(default);
                }
            }
        } else {
            tys.children_of(node, &mut work)?;
        }
    }
    Ok(false)
}

impl<'a> ParamScope<'a> {
    pub(crate) fn pointer_bound(&self, tid: TypeId) -> Option<EffectSet> {
        if self.pointer_bounds.is_empty() { return None; }
        self.pointer_bounds.get(&tid.0).copied()
    }

    fn nested_pointer(&mut self, view: &ZirBodyView<'_>, tid: TypeId) -> Result<(), Refused> {
        let range = view.site(view.type_range(tid)?)?;
        Err(self.effect_marks.get_or_insert_with(Default::default).nested_pointer_bound(range))
    }

    fn check_pointer_bound(&mut self, view: &ZirBodyView<'_>, tid: TypeId) -> Result<(), Refused> {
        if self.in_component {
            return self.nested_pointer(view, tid);
        }
        Ok(())
    }

    pub(crate) fn begin_pointer_bounds(&mut self) {
        if !self.pointer_bounds.is_empty() {
            self.pointer_bounds.clear();
        }
        self.effect_marks = Some(crate::effects::Marks::default());
    }

    pub(crate) fn output_pointer_bound(&self, view: &ZirBodyView<'_>) -> Option<EffectSet> {
        view.head_opt(head::TY).and_then(|id| self.pointer_bound(TypeId(id)))
    }

    fn check_generic_bound(
        &mut self, view: &ZirBodyView<'_>, tid: TypeId, owner: Option<ItemKey>, ctx: &dyn LowerContext<'a>,
    ) -> Result<(), Refused> {
        if self.pointer_bound(tid).is_some()
            && !owner.and_then(|key| ctx.items().get(&key))
                .is_some_and(|i| i.detail == ItemDetail::TypeAlias && i.container.is_none())
        {
            return self.nested_pointer(view, tid);
        }
        Ok(())
    }

    pub(crate) fn alias_pointer_bound(
        &mut self, view: &ZirBodyView<'_>, tys: PTys<'_>, ty: PTy, defaults: &[Option<PTy>],
    ) -> Result<Option<EffectSet>, Refused> {
        if self.pointer_bounds.is_empty() { return Ok(None); }
        let bound = self.output_pointer_bound(view);
        self.substitution_bound(view, tys, ty, defaults, None, 0, bound)
    }

    // At declaration time inspect concrete defaults. At use time inspect the
    // written overrides, retaining the declaration bound only for omitted slots.
    fn substitution_bound(
        &mut self, view: &ZirBodyView<'_>, tys: PTys<'_>, ty: PTy, defaults: &[Option<PTy>],
        args: Option<List>, written: usize, mut bound: Option<EffectSet>,
    ) -> Result<Option<EffectSet>, Refused> {
        let selected = if let PNode::Param(param) = tys.node(ty)? {
            Some(crate::index(pointer_source(tys, defaults, param, written)?))
        } else {
            None
        };
        let mut index = 0;
        for &row in view.rows(args.unwrap_or_else(|| view.list(head::GENERICS)))? {
            let input = if args.is_some() {
                match GenericArg::decode(row)? {
                    GenericArg::Type(id) => Some(id),
                    GenericArg::Const(_) => None,
                    GenericArg::Lifetime(_) | GenericArg::AssocType { .. }
                    | GenericArg::AssocConst { .. } | GenericArg::AssocBound { .. } => continue,
                }
            } else {
                match GenericParam::decode(row)? {
                    GenericParam::Lifetime { .. } => continue,
                    GenericParam::Type { default, .. } => default,
                    GenericParam::Const { .. } => None,
                }
            };
            let slot = index;
            index += 1;
            let row_bound = input.and_then(|id| self.pointer_bound(id));
            if selected == Some(slot) {
                bound = row_bound;
            } else if let (Some(id), Some(_)) = (input, row_bound) {
                if let Some(root) = selected {
                    if root < written || slot >= root { continue; }
                    let Some(&Some(default)) = defaults.get(root) else { continue };
                    if !default_uses_slot(tys, defaults, default, written, slot)? { continue; }
                }
                self.nested_pointer(view, id)?;
            }
        }
        Ok(bound)
    }

    pub fn empty(alloc: Alloc<'a>) -> Self {
        Self {
            pointer_bounds: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            in_component: false,
            effect_marks: None,
            entries: Buffer::new_in(alloc),
            by_name: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            bounds: Buffer::new_in(alloc),
            projection_bounds: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            parent_count: 0,
            own_count: 0,
            declared_count: 0,
            self_ty: None,
            self_trait: None,
            self_impl: None,
            const_container: None,
            body_owner: None,
            macro_owner: None,
            body_modules: Buffer::new_in(alloc),
            signature_owner: None,
            signature_block: None,
            pending_exprs: Buffer::new_in(alloc),
            pending_bound: None,
            return_owner: None,
            return_bounds: Buffer::new_in(alloc),
            const_params: Buffer::new_in(alloc),
        }
    }

    /// Creates a child scope inheriting every parameter of `parent` as parent parameters.
    pub fn child_of(parent: &ParamScope<'_>, alloc: Alloc<'a>) -> Self {
        let mut child = Self::empty(alloc);
        child.entries.reserve(parent.entries.len());
        for &entry in parent.entries.iter() {
            child.push_entry(entry);
        }
        child.bounds.reserve(parent.bounds.len());
        for group in parent.bounds.iter() {
            child.bounds.push(ParamBounds {
                traits: Buffer::from_slice_in(&group.traits, alloc),
                preliminary: 0,
            });
        }
        for (&subject, group) in parent.projection_bounds.iter() {
            child.projection_bounds.insert(subject, ParamBounds {
                traits: Buffer::from_slice_in(&group.traits, alloc),
                preliminary: 0,
            });
        }
        child.const_params.extend_from_slice(&parent.const_params);
        child.parent_count = parent.total_count();
        child.self_ty = parent.self_ty;
        child.self_trait = parent.self_trait;
        child.self_impl = parent.self_impl;
        child
    }

    pub(crate) fn identity_param(&self, index: u32) -> PNode {
        // Anonymous impl Trait parameters can leave gaps in declaration order.
        if self.entries.binary_search_by_key(&index, |entry| entry.index)
            .map_or(false, |i| self.entries.get(i).map_or(false, |entry| entry.is_const))
        {
            PNode::ConstParam(index)
        } else {
            PNode::Param(index)
        }
    }

    fn reserve_declared(&mut self) -> u32 {
        self.declared_count = self.declared_count.saturating_add(1);
        self.reserve_param()
    }

    /// Reserves `Self` at parameter index `0` for a trait definition (`Param(0)`).
    pub fn push_trait_self(&mut self, trait_key: ItemKey, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        let idx = self.reserve_declared();
        self.push_entry(ParamEntry {
            name: Name::of("Self"),
            index: idx,
            is_const: false,
            const_ty: None,
        });
        let self_ty = tys.intern(PNode::Param(idx))?;
        self.self_ty = Some(self_ty);
        self.self_trait = Some(trait_key);
        Ok(self_ty)
    }

    /// Anonymous argument-position `impl Trait` reserves an index without a declaration.
    fn reserve_param(&mut self) -> u32 {
        let idx = self.total_count();
        self.own_count = self.own_count.saturating_add(1);
        idx
    }

    pub(crate) fn entries(&self) -> &[ParamEntry] {
        &self.entries
    }

    pub(crate) fn push_entry(&mut self, entry: ParamEntry) {
        // Tiny scopes stay allocation-free apart from the entries themselves.
        const LINEAR: usize = 8;
        let pos = self.entries.len();
        if pos == LINEAR {
            self.by_name.reserve(pos + 1);
            for (i, old) in self.entries.iter().enumerate() {
                self.by_name.insert(old.name, i);
            }
        }
        if pos >= LINEAR {
            self.by_name.insert(entry.name, pos);
        }
        self.entries.push(entry);
    }

    pub(crate) fn push_trait_bound(&mut self, index: u32, trait_: ItemKey, args: List) {
        let pos = crate::index(index);
        if let Some(group) = self.bounds.get_mut(pos) {
            group.traits.push((trait_, args));
            return;
        }
        let alloc = *self.bounds.allocator();
        self.bounds.resize_with(pos, || ParamBounds {
            traits: Buffer::new_in(alloc),
            preliminary: 0,
        });
        let mut traits = Buffer::new_in(alloc);
        traits.push((trait_, args));
        self.bounds.push(ParamBounds { traits, preliminary: 0 });
    }

    pub(crate) fn retain_preliminary_bounds(&mut self) {
        for group in self.bounds.iter_mut().chain(self.projection_bounds.values_mut()) {
            group.traits.retain(|&(_, args)| args.len == 1);
            group.preliminary = group.traits.len();
        }
    }

    pub(crate) fn remove_preliminary_bounds(&mut self) {
        for group in self.bounds.iter_mut().chain(self.projection_bounds.values_mut()) {
            let start = group.preliminary;
            if start == 0 {
                continue;
            }
            // Keep final predicates in source order without depending on a
            // discarded Drain's destructor to restore the tail in stage 1.
            let end = group.traits.len();
            group.traits.as_mut_slice().copy_within(start..end, 0);
            group.traits.truncate(end - start);
            group.preliminary = 0;
        }
    }

    /// Looks up a type or const generic parameter by its identifier name (innermost wins).
    pub fn lookup(&self, name: Name) -> Option<ParamEntry> {
        if self.by_name.is_empty() {
            self.entries.iter().rev().find(|e| e.name == name).copied()
        } else {
            self.by_name.get(&name).and_then(|&i| self.entries.get(i)).copied()
        }
    }

    fn type_param(&self, name: Name) -> Option<ParamEntry> {
        self.lookup(name).filter(|entry: &ParamEntry| !entry.is_const)
    }

    /// A block type hides the parameter both as a bare type and as a path head.
    fn head_param(
        &self,
        view: &ZirBodyView<'_>,
        path: form::PathRef,
        head: Segment,
        ctx: &dyn LowerContext<'_>,
    ) -> Result<Option<ParamEntry>, Refused> {
        if path.absolute || head.kind != SegKind::Ident {
            return Ok(None);
        }
        let Some(id) = head.name else { return Ok(None) };
        let name = view.name_text(id)?;
        Ok(self.type_param(Name::of(name)).filter(|_: &ParamEntry| {
            !self.body_owner.zip(path.scope).map_or(false,
                |(owner, block): (ItemKey, ScopeId)| ctx.block_shadows_type(owner, block, name),
            )
        }))
    }

    pub fn total_count(&self) -> u32 {
        self.parent_count.saturating_add(self.own_count)
    }
}

/// Optional resolver for named/path constants and type alias definitions during signature lowering.
pub trait LowerContext<'n> {
    fn names(&self) -> &'n Names<'n>;
    fn crate_extensions(&self) -> &[edition::Extensions];

    /// Reparsed types and constants use the grammar of the enclosing source file.
    fn extensions_for(&self, krate: usize, owner: Option<ScopeItemKey>) -> Option<edition::Extensions> {
        let defaults = *self.crate_extensions().get(krate)?;
        let names = self.names();
        let c = *names.crates().get(krate)?;
        let place = owner.and_then(|key| {
            names.place(key).or_else(|| {
                let container = self.items().get(&to_tc_key(key))?.container?;
                names.place(self.items().get(&container)?.scope_key)
            })
        });
        let Some(place) = place else { return Some(defaults) };
        if place.krate != krate {
            return None;
        }
        let path = match place.at {
            At::File(file) => c.files.get(crate::index(file))?.path,
            At::Expansion(call) => c.tables.calls.get(&call)?.written,
        };
        Some(edition::default_extensions_for_path(path, defaults))
    }

    /// A body-local item takes precedence over a module value or parameter.
    fn local_value(&self, owner: ItemKey, block: ScopeId, name: Name) -> Option<ItemKey>;
    /// Whether a nearer block declaration or import hides a type parameter.
    fn block_shadows_type(&self, owner: ItemKey, scope: ScopeId, name: &str) -> bool;
    fn path(
        &self,
        block: Option<(ItemKey, ScopeId)>,
        site: ScopeItemKey,
        ns: Namespace,
        written: Written<'_, &str>,
        alloc: Alloc<'_>,
    ) -> Result<Resolved, PathError>;
    /// Signatures borrow the item's marks. Expanded bodies carry their own in ZIR.
    fn text_marks(&self) -> Option<blaze_scope::crate_roots::TextMarks<'n>> {
        None
    }
    fn items(&self) -> &Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>;
    fn lang_item(&self, item: LangItem) -> Option<ItemKey>;
    fn eval_const_u64(&self, item: ItemKey) -> Option<u64> {
        u64::try_from(self.eval_const_bits(item)?).ok()
    }
    fn eval_const_bits(&self, item: ItemKey) -> Option<u128>;
    /// Heads already use the declaration table. Bodies must import from it.
    fn body_types(&self) -> Option<PTys<'_>> { None }
    fn const_param_ty(&self, item: ItemKey, index: u32) -> Option<PTy>;
    /// A head can refer to a declaration whose parameters have yet to be indexed.
    fn defer_const_param(&self, item: ItemKey, index: u32) -> bool;
    fn unit_variant(&self, item: ItemKey) -> Option<(ItemKey, u32)>;
    fn type_defaults(&self, item: ItemKey) -> Option<(&[Option<PTy>], Option<PTys<'_>>)>;
    /// Returns `(generics, aliased_ty, source_tys, pointer_bound)`. When `source_tys` is `None`, `aliased_ty`
    /// already lives in the caller's target `PortableTys` and can be substituted in place via
    /// `tys.subst(...)`; when `Some(src)`, `tys.copy_from(src, ...)` is used instead.
    fn type_alias_body(&self, item: ItemKey) -> Option<(u32, PTy, Option<PTys<'_>>, Option<EffectSet>)>;
    fn trait_alias(&self, item: ItemKey) -> Option<(u32, &[PClause], Option<PTys<'_>>)>;
    fn trait_is_auto(&self, trait_: ItemKey) -> bool;
    fn direct_supers(&self, trait_: ItemKey) -> Option<(&[blaze_build::vtable::ObjectSuper], Option<PTys<'_>>)>;
    fn assoc_type(&self, trait_: ItemKey, name: Name) -> Option<ItemKey>;
}

/// Populates `scope` with the non-lifetime generic parameters declared on `view`.
pub fn collect_generic_params<'n>(
    view: &ZirBodyView<'_>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<(), Refused> {
    let rows = view.rows(view.list(head::GENERICS))?;
    for &node in rows {
        let gp = GenericParam::decode(node)?;
        match gp {
            GenericParam::Lifetime { .. } => {}
            GenericParam::Type { name, .. } => {
                let text = view.name_text(name)?;
                let idx = scope.reserve_declared();
                scope.push_entry(ParamEntry {
                    name: Name::of(text),
                    index: idx,
                    is_const: false,
                    const_ty: None,
                });
            }
            GenericParam::Const { name, ty, .. } => {
                let text = view.name_text(name)?;
                let idx = scope.reserve_declared();
                let cty = lower_component(view, ty, module, ctx, scope, None, tys, alloc)?;
                scope.push_entry(ParamEntry {
                    name: Name::of(text),
                    index: idx,
                    is_const: true,
                    const_ty: Some(cty),
                });
                scope.const_params.push((idx, cty));
            }
        }
    }
    Ok(())
}

/// One slot per declared type or const parameter. Lifetimes and implicit `Self` have no slot.
pub fn lower_generic_defaults<'n>(
    view: &ZirBodyView<'_>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<Buffer<'n, Option<PTy>>, Refused> {
    let mut defaults = Buffer::new_in(alloc);
    let rows = view.rows(view.list(head::GENERICS))?;
    for &node in rows {
        let gp = GenericParam::decode(node)?;
        match gp {
            GenericParam::Lifetime { .. } => {}
            GenericParam::Type { default, .. } => {
                let lowered = match default {
                    Some(tid) => {
                        let ty = lower_type_ref(view, tid, module, ctx, scope, None, tys, alloc)?;
                        scope.check_generic_bound(view, tid, scope.signature_owner, ctx)?;
                        Some(ty)
                    }
                    None => None,
                };
                defaults.push(lowered);
            }
            GenericParam::Const { name, default, .. } => {
                let lowered = match default {
                    Some(cid) => {
                        let ty = scope.lookup(Name::of(view.name_text(name)?))
                            .and_then(|p| p.const_ty).ok_or(Refused::Form {
                                what: "const default without a declared type",
                                range: view.site(view.const_range(cid)?)?,
                            })?;
                        Some(lower_const_argument(view, cid, ty, None, module, ctx, scope, tys, alloc)?)
                    }
                    None => None,
                };
                defaults.push(lowered);
            }
        }
    }
    Ok(defaults)
}

/// Lowers inline generic bounds, `where` clauses, and implicit `T: Sized` clauses (unless `?Sized`)
/// into `out_clauses`.
pub fn lower_predicates<'n>(
    view: &ZirBodyView<'_>,
    owner: ItemKey,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    out_clauses: &mut Buffer<'n, PClause>,
    alloc: Alloc<'n>,
) -> Result<(), Refused> {
    // A trait alias adds only the bounds as written.
    let sized_trait = if ctx.items().get(&owner).map_or(false, |info| info.detail == ItemDetail::TraitAlias) {
        None
    } else {
        ctx.lang_item(LangItem::Sized)
    };
    let mut param_sizes: Buffer<'n, Sizing> = Buffer::new_in(alloc);

    // 1. Collect `?Sized` relaxations from `where` clauses first so implicit `Sized` is accurate.
    {
        let where_rows = view.rows(view.list(head::WHERE))?;
        for &node in where_rows {
            if let WherePred::Type { ty, bounds, .. } = WherePred::decode(node)? {
                // Leave unrelated subjects (including projections that need
                // inline bounds) for the full predicate pass below.
                let sizing = written_size(view, bounds, module, ctx, alloc)?;
                if sizing == Sizing::Default {
                    continue;
                }
                // Projections cannot be bare parameters. Defer them until
                // inline bounds are available, but still lower module paths
                // since a qualified alias can expand to a parameter.
                if let TypeRef::Path(pid) = view.ty(ty)? {
                    let path = view.path(pid)?;
                    let segments = view.segments(path)?;
                    if let [first, _, ..] = segments {
                        let head = Segment::decode(*first)?;
                        if matches!(head.kind, SegKind::SelfTy | SegKind::Anchor)
                            || scope.head_param(view, path, head, ctx)?.is_some()
                        {
                            continue;
                        }
                    }
                }
                let subj = lower_component(view, ty, module, ctx, scope, None, tys, alloc)?;
                let PNode::Param(index) = tys.view().node(subj)? else { continue };
                if index < scope.parent_count || index >= scope.total_count() {
                    continue;
                }
                let slot = crate::index(index - scope.parent_count);
                if let Some(size) = param_sizes.get_mut(slot) {
                    *size = size.merge(sizing);
                } else {
                    param_sizes.resize(slot, Sizing::Default);
                    param_sizes.push(sizing);
                }
            }
        }
    }

    // 2. Inline bounds on each own generic parameter.
    let mut own_param_idx = scope.parent_count;
    // Skip `Self` at index 0 when lowering a trait's own generic params.
    if scope.self_trait.is_some() && own_param_idx == 0 {
        own_param_idx = 1;
    }
    {
        let rows = view.rows(view.list(head::GENERICS))?;
        for &node in rows {
            let gp = GenericParam::decode(node)?;
            match gp {
                GenericParam::Lifetime { .. } => {}
                GenericParam::Type { bounds, .. } => {
                    let param_ty = tys.intern(PNode::Param(own_param_idx))?;
                    let inline_size = written_size(view, bounds, module, ctx, alloc)?;
                    let slot = crate::index(own_param_idx - scope.parent_count);
                    let sizing = inline_size.merge(param_sizes.get(slot).copied().unwrap_or(Sizing::Default));
                    if let Some(sized) = sizing.implied(ctx, sized_trait) {
                        let args = tys.intern_list(&[param_ty])?;
                        out_clauses.push(PClause::Trait { trait_: sized, args });
                    }
                    lower_bound_list(
                        view,
                        param_ty,
                        bounds,
                        module,
                        ctx,
                        scope,
                        tys,
                        out_clauses,
                        alloc,
                    )?;
                    own_param_idx = own_param_idx.saturating_add(1);
                }
                GenericParam::Const { .. } => {
                    own_param_idx = own_param_idx.saturating_add(1);
                }
            }
        }
    }

    // 3. Explicit `where` predicates.
    let mut const_pred_ord = 0u32;
    {
        let where_rows = view.rows(view.list(head::WHERE))?;
        for &node in where_rows {
            let pred = WherePred::decode(node)?;
            match pred {
                WherePred::Type { ty, bounds, .. } => {
                    let subj = lower_component(view, ty, module, ctx, scope, None, tys, alloc)?;
                    lower_bound_list(
                        view,
                        subj,
                        bounds,
                        module,
                        ctx,
                        scope,
                        tys,
                        out_clauses,
                        alloc,
                    )?;
                }
                WherePred::Lifetime { .. } => {}
                WherePred::Const { .. } => {
                    let cond = anon_const_key(owner, 1, const_pred_ord);
                    const_pred_ord = const_pred_ord.saturating_add(1);
                    let args = identity_args(scope, tys, alloc)?;
                    out_clauses.push(PClause::Const { cond, args });
                }
                WherePred::ForFields { container, bounds, .. } => {
                    let cont_ty =
                        lower_component(view, container, module, ctx, scope, None, tys, alloc)?;
                    lower_for_fields_bounds(
                        view,
                        cont_ty,
                        bounds,
                        module,
                        ctx,
                        scope,
                        tys,
                        out_clauses,
                        alloc,
                    )?;
                }
            }
        }
    }

    Ok(())
}

/// Lowers a trait's supertrait bounds (`head::BOUNDS`) on `Self` (`Param(0)`).
pub fn lower_supertraits<'n>(
    view: &ZirBodyView<'_>,
    self_ty: PTy,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    out_clauses: &mut Buffer<'n, PClause>,
    alloc: Alloc<'n>,
) -> Result<(), Refused> {
    let bounds = view.list(head::BOUNDS);
    lower_bound_list(view, self_ty, bounds, module, ctx, scope, tys, out_clauses, alloc)
}

fn identity_args<'n>(
    scope: &ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<List, Refused> {
    let mut args = Buffer::with_capacity_in(crate::index(scope.total_count()), alloc);
    for i in 0..scope.total_count() {
        args.push(tys.intern(scope.identity_param(i))?);
    }
    Ok(tys.intern_list(&args)?)
}

/// Reserve the slot before descending into bounds or the async output so nested
/// opaques have distinct keys in declaration order.
fn reserve_return_opaque<'n>(
    owner: ItemKey,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<(usize, PTy), Refused> {
    let slot = scope.return_bounds.len();
    let mut hash = Hasher::new("blaze-bootstrap opaque return 1");
    hash.update(&owner.0.to_le_bytes());
    let ordinal = u64::try_from(slot).map_err(|_| Refused::Form {
        what: "opaque return index overflow", range: Default::default(),
    })?;
    hash.update(&ordinal.to_le_bytes());
    let key = item_key_from_content_id(hash.finish());
    let args = identity_args(scope, tys, alloc)?;
    let opaque = tys.intern(PNode::Opaque(key, args))?;
    scope.return_bounds.push((key, Buffer::new_in(alloc)));
    Ok((slot, opaque))
}

/// The call returns the outer opaque, including for a bodyless trait method.
/// Only the coroutine body and the Future::Output projection see the written type.
pub(crate) fn lower_fn_output<'n>(
    view: &ZirBodyView<'_>,
    owner: ItemKey,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let flags = *view.head.get(head::FLAGS).ok_or(Refused::Form {
        what: "missing function signature flags", range: Default::default(),
    })?;
    let future = if flags & sig::ASYNC != 0 {
        Some(reserve_return_opaque(owner, scope, tys, alloc)?)
    } else {
        None
    };
    scope.return_owner = Some(owner);
    let written = match view.head_opt(head::TY) {
        Some(tid) => lower_type_ref(view, TypeId(tid), module, ctx, scope, None, tys, alloc),
        None => tys.intern(PNode::Tuple(List::EMPTY)).map_err(Refused::Check),
    };
    scope.return_owner = None;
    let written = written?;
    let Some((slot, opaque)) = future else { return Ok(written) };
    let trait_ = ctx.lang_item(LangItem::Future).ok_or(Refused::Form {
        what: "async fn without the Future lang item", range: Default::default(),
    })?;
    let sized = ctx.lang_item(LangItem::Sized).ok_or(Refused::Form {
        what: "async fn without the Sized lang item", range: Default::default(),
    })?;
    let args = tys.intern_list(&[opaque])?;
    let (_, clauses) = scope.return_bounds.get_mut(slot).ok_or(Refused::Form {
        what: "missing async return bounds", range: Default::default(),
    })?;
    clauses.push(PClause::Trait { trait_, args });
    clauses.push(PClause::Projection { trait_, args, name: Name::of("Output"), term: written });
    clauses.push(PClause::Trait { trait_: sized, args });
    Ok(opaque)
}

pub(crate) fn lower_assoc_bounds<'n>(
    view: &ZirBodyView<'_>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    trait_: ItemKey,
    name: Name,
    item: ItemKey,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<Buffer<'n, PClause>, Refused> {
    let args = identity_args(scope, tys, alloc)?;
    let projection = tys.intern(PNode::Alias { trait_, name, args })?;
    let mut clauses = Buffer::new_in(alloc);
    let bounds = view.list(head::BOUNDS);
    lower_bound_list(view, projection, bounds, module, ctx, scope, tys, &mut clauses, alloc)?;
    let sizing = written_size(view, bounds, module, ctx, alloc)?;
    if let Some(sized) = sizing.implied(ctx, ctx.lang_item(LangItem::Sized)) {
        let args = tys.intern_list(&[projection])?;
        // A nested bound such as `type A: Trait<B: Sized>` only sizes B.
        if !clauses.iter().any(|c| {
            matches!(c, PClause::Trait { trait_, args: subject } if *trait_ == sized && *subject == args)
        }) {
            clauses.push(PClause::Trait { trait_: sized, args });
        }
    }
    lower_predicates(view, item, module, ctx, scope, tys, &mut clauses, alloc)?;
    Ok(clauses)
}

/// RFC 3729: `?Sized` weakens the default by one step, to `MetaSized`.
/// Any explicitly written sizedness trait overrides that default.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sizing {
    Default,
    Relaxed,
    Explicit,
}

impl Sizing {
    fn merge(self, other: Self) -> Self {
        if self == Self::Explicit || other == Self::Explicit {
            Self::Explicit
        } else if self == Self::Relaxed || other == Self::Relaxed {
            Self::Relaxed
        } else {
            Self::Default
        }
    }

    fn implied(self, ctx: &dyn LowerContext<'_>, sized: Option<ItemKey>) -> Option<ItemKey> {
        let sized = sized?;
        match self {
            Self::Default => Some(sized),
            Self::Relaxed => ctx.lang_item(LangItem::MetaSized),
            Self::Explicit => None,
        }
    }
}

fn written_size<'n>(
    view: &ZirBodyView<'_>,
    bounds: List,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    alloc: Alloc<'n>,
) -> Result<Sizing, Refused> {
    let rows = view.rows(bounds)?;
    let mut sizing = Sizing::Default;
    for &node in rows {
        let Bound::Trait { ty, mods, .. } = Bound::decode(node)? else { continue };
        let TypeRef::Path(pid) = view.ty(ty)? else { continue };
        let Some((tr_key, _)) = resolve_trait_path_key(view, pid, None, module, ctx, alloc)? else { continue };
        if mods.negative {
            continue;
        }
        if mods.maybe {
            if ctx.lang_item(LangItem::Sized) == Some(tr_key) {
                sizing = Sizing::Relaxed;
            }
        } else if ctx.lang_item(LangItem::Sized) == Some(tr_key)
            || ctx.lang_item(LangItem::PointeeSized) == Some(tr_key)
            || ctx.lang_item(LangItem::MetaSized) == Some(tr_key)
        {
            return Ok(Sizing::Explicit);
        }
    }
    Ok(sizing)
}

/// Lowers a list of `Bound` rows applied to `subject`, emitting `PClause::Trait` and
/// `PClause::Projection` clauses into `out_clauses`.
pub fn lower_bound_list<'n>(
    view: &ZirBodyView<'_>,
    subject: PTy,
    bounds: List,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    out_clauses: &mut Buffer<'n, PClause>,
    alloc: Alloc<'n>,
) -> Result<(), Refused> {
    let rows = view.rows(bounds)?;
    for &node in rows {
        let bound = Bound::decode(node)?;
        let Bound::Trait { ty, mods, .. } = bound else {
            continue;
        };
        if mods.maybe || mods.negative {
            continue;
        }
        let TypeRef::Path(pid) = view.ty(ty)? else {
            continue;
        };
        lower_trait_bound_path(view, subject, pid, module, ctx, scope, tys, out_clauses, alloc)?;
    }
    Ok(())
}

fn lower_for_fields_bounds<'n>(
    view: &ZirBodyView<'_>,
    container: PTy,
    bounds: List,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    out_clauses: &mut Buffer<'n, PClause>,
    alloc: Alloc<'n>,
) -> Result<(), Refused> {
    let rows = view.rows(bounds)?;
    for &node in rows {
        let Bound::Trait { ty, mods, .. } = Bound::decode(node)? else {
            continue;
        };
        if mods.maybe || mods.negative {
            continue;
        }
        let TypeRef::Path(pid) = view.ty(ty)? else {
            continue;
        };
        let Some((trait_, last_seg)) = resolve_trait_path_key(view, pid, scope.body_owner, module, ctx, alloc)? else {
            continue;
        };
        let mut after_self = Buffer::new_in(alloc);
        collect_positional_generic_args(
            view,
            last_seg.args,
            Some(trait_),
            1,
            view.path(pid)?.scope,
            module,
            ctx,
            scope,
            None,
            tys,
            &mut after_self,
            alloc,
        )?;
        let args = tys.intern_list(&after_self)?;
        out_clauses.push(PClause::ForFields { container, trait_, args });
    }
    Ok(())
}

fn lower_trait_bound_path<'n>(
    view: &ZirBodyView<'_>,
    subject: PTy,
    pid: PathIdx,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    out_clauses: &mut Buffer<'n, PClause>,
    alloc: Alloc<'n>,
) -> Result<(), Refused> {
    let Some((trait_, last_seg)) = resolve_trait_path_key(view, pid, scope.body_owner, module, ctx, alloc)? else {
        return Ok(());
    };
    let mut full_args = Buffer::new_in(alloc);
    full_args.push(subject);

    if last_seg.parenthesized {
        // `Fn(A, B) -> C` sugar: trait arg 1 is tuple `(A, B)`, associated `Output = C`.
        let mut inputs = Buffer::new_in(alloc);
        {
            let arg_rows = view.rows(last_seg.args)?;
            for &an in arg_rows {
                if let GenericArg::Type(t) = GenericArg::decode(an)? {
                    inputs.push(lower_component(view, t, module, ctx, scope, None, tys, alloc)?);
                }
            }
        }
        let tuple_list = tys.intern_list(&inputs)?;
        let tuple_ty = tys.intern(PNode::Tuple(tuple_list))?;
        full_args.push(tuple_ty);
        let trait_args = tys.intern_list(&full_args)?;
        // Parenthesized bounds also introduce shorthand projections such
        // as F::Output in the return type or another member's signature.
        let range = view.site(view.path_range(pid)?)?;
        push_bound(trait_, trait_args, ctx, scope, tys, out_clauses, range)?;

        let out_ty = match last_seg.ty {
            Some(ret) => lower_component(view, ret, module, ctx, scope, None, tys, alloc)?,
            None => {
                let unit = tys.intern_list(&[])?;
                tys.intern(PNode::Tuple(unit))?
            }
        };
        let fn_once_trait = ctx.lang_item(LangItem::FnOnce).unwrap_or(trait_);
        out_clauses.push(PClause::Projection {
            trait_: fn_once_trait,
            args: trait_args,
            name: Name::of("Output"),
            term: out_ty,
        });
        return Ok(());
    }

    collect_positional_generic_args(
        view,
        last_seg.args,
        Some(trait_),
        0,
        view.path(pid)?.scope,
        module,
        ctx,
        scope,
        None,
        tys,
        &mut full_args,
        alloc,
    )?;
    // Trait defaults omit Self in the declaration, but reference it at
    // parameter zero. In particular T: PartialEq means T: PartialEq<T>.
    if let Some((defaults, source)) = ctx.type_defaults(trait_) {
        while let Some(&Some(default)) = defaults.get(full_args.len() - 1) {
            let arg = match source {
                Some(table) => tys.copy_from(table, default, Some(&full_args))?,
                None => tys.subst(default, &full_args)?,
            };
            full_args.push(arg);
        }
    }
    let trait_args = tys.intern_list(&full_args)?;
    let range = view.site(view.path_range(pid)?)?;
    push_bound(trait_, trait_args, ctx, scope, tys, out_clauses, range)?;

    // Lower associated type bindings (`Trait<Item = T>`) and associated bounds (`Trait<Item: B>`).
    {
        let arg_rows = view.rows(last_seg.args)?;
        for &an in arg_rows {
            match GenericArg::decode(an)? {
                GenericArg::AssocType { name, args: gat_args, ty } => {
                    let assoc_name = Name::of(view.name_text(name)?);
                    let term = lower_component(view, ty, module, ctx, scope, None, tys, alloc)?;
                    let (trait_, base) = declaring_trait(trait_, trait_args, assoc_name, ctx, tys, range)?
                        .unwrap_or((trait_, trait_args));
                    let proj_args = append_gat_args(
                        view,
                        base,
                        gat_args,
                        ctx.assoc_type(trait_, assoc_name),
                        0,
                        view.path(pid)?.scope,
                        module,
                        ctx,
                        scope,
                        tys,
                        alloc,
                    )?;
                    out_clauses.push(PClause::Projection {
                        trait_,
                        args: proj_args,
                        name: assoc_name,
                        term,
                    });
                }
                GenericArg::AssocBound { name, args: gat_args, bounds } => {
                    let assoc_name = Name::of(view.name_text(name)?);
                    let (trait_, base) = declaring_trait(trait_, trait_args, assoc_name, ctx, tys, range)?
                        .unwrap_or((trait_, trait_args));
                    let proj_args = append_gat_args(
                        view,
                        base,
                        gat_args,
                        ctx.assoc_type(trait_, assoc_name),
                        0,
                        view.path(pid)?.scope,
                        module,
                        ctx,
                        scope,
                        tys,
                        alloc,
                    )?;
                    let alias_ty = tys.intern(PNode::Alias {
                        trait_,
                        name: assoc_name,
                        args: proj_args,
                    })?;
                    lower_bound_list(
                        view,
                        alias_ty,
                        bounds,
                        module,
                        ctx,
                        scope,
                        tys,
                        out_clauses,
                        alloc,
                    )?;
                }
                GenericArg::Type(_) | GenericArg::Const(_) | GenericArg::Lifetime(_)
                | GenericArg::AssocConst { .. } => {}
            }
        }
    }

    Ok(())
}

// Scoped to one traversal (one projection name and one type table). Include
// depth so a diamond never masks a recursion-limit diagnostic on a longer path.
// Allocate only once a traversal branches.
type TraversalMemo<'a, V> = Option<Map<(ItemKey, List, u32), V, FixedState, Alloc<'a>>>;

fn emit_trait_bound(
    scope: &mut ParamScope<'_>,
    tys: &PortableTys<'_>,
    out: &mut Buffer<'_, PClause>,
    trait_: ItemKey,
    args: List,
) -> Result<(), Refused> {
    out.push(PClause::Trait { trait_, args });
    if let Some(&subject) = tys.view().list(args)?.first() {
        let node = tys.view().node(subject)?;
        if let PNode::Param(index) = node {
            scope.push_trait_bound(index, trait_, args);
        } else if let PNode::Alias { .. } = node {
            let alloc = *scope.bounds.allocator();
            let group = scope.projection_bounds.entry(subject).or_insert_with(|| ParamBounds {
                traits: Buffer::new_in(alloc),
                preliminary: 0,
            });
            group.traits.push((trait_, args));
        }
    }
    Ok(())
}

/// Expand the alias's predicates in the caller's type table. In particular
/// `Thin` carries a projection equality, not just a bound on `Pointee`.
fn push_bound<'n>(
    trait_: ItemKey,
    args: List,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    out: &mut Buffer<'n, PClause>,
    range: blaze_surface::Range,
) -> Result<(), Refused> {
    if ctx.trait_alias(trait_).is_none() {
        return emit_trait_bound(scope, tys, out, trait_, args);
    }
    let scratch = blaze_own::HeapArena::with_chunk(1024);
    let mut memo = None;
    expand_bound(trait_, args, ctx, scope, tys, out, scratch.alloc(), range, 0, &mut memo)
}

fn expand_bound<'n, 's>(
    trait_: ItemKey,
    args: List,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    out: &mut Buffer<'n, PClause>,
    alloc: Alloc<'s>,
    range: blaze_surface::Range,
    depth: u32,
    memo: &mut TraversalMemo<'s, (usize, usize)>,
) -> Result<(), Refused> {
    let Some((arity, clauses, src)) = ctx.trait_alias(trait_) else {
        return emit_trait_bound(scope, tys, out, trait_, args);
    };
    if depth >= 128 {
        return Err(Refused::Form { what: "recursive trait alias", range });
    }
    if args.len != arity {
        return Err(Refused::Form { what: "wrong number of trait alias arguments", range });
    }
    let key = (trait_, args, depth);
    if let Some(&(start, end)) = memo.as_ref().and_then(|m| m.get(&key)) {
        // Replay all duplicates in source order, including the scope side effect.
        for i in start..end {
            let clause = *out.get(i).ok_or(Refused::Form { what: "invalid cached trait bound", range })?;
            if let PClause::Trait { trait_, args } = clause {
                emit_trait_bound(scope, tys, out, trait_, args)?;
            } else {
                out.push(clause);
            }
        }
        return Ok(());
    }
    if clauses.len() > 1 && memo.is_none() {
        *memo = Some(Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }));
    }
    let start = out.len();
    let actual = Buffer::from_slice_in(tys.view().list(args)?, alloc);
    for &clause in clauses {
        let ty = |tys: &mut PortableTys<'_>, t: PTy| match src {
            Some(src) => tys.copy_from(src, t, Some(&actual)),
            None => tys.subst(t, &actual),
        };
        let list = |tys: &mut PortableTys<'_>, l: List| -> Result<List, Refused> {
            let mut copied = Buffer::with_capacity_in(crate::index(l.len), alloc);
            match src {
                Some(src) => copied.extend_from_slice(src.list(l)?),
                None => copied.extend_from_slice(tys.view().list(l)?),
            }
            for item in copied.iter_mut() {
                *item = ty(tys, *item)?;
            }
            Ok(tys.intern_list(&copied)?)
        };
        match clause {
            PClause::Trait { trait_, args } => {
                let args = list(tys, args)?;
                expand_bound(trait_, args, ctx, scope, tys, out, alloc, range, depth + 1, memo)?;
            }
            PClause::Projection { trait_, args, name, term } => out.push(PClause::Projection {
                trait_, args: list(tys, args)?, name, term: ty(tys, term)?,
            }),
            PClause::Const { cond, args } => out.push(PClause::Const { cond, args: list(tys, args)? }),
            PClause::ForFields { container, trait_, args } => out.push(PClause::ForFields {
                container: ty(tys, container)?, trait_, args: list(tys, args)?,
            }),
            PClause::TypeOutlives { ty: t, region } => out.push(PClause::TypeOutlives { ty: ty(tys, t)?, region }),
            PClause::RowLacks { row, field } => out.push(PClause::RowLacks { row: ty(tys, row)?, field }),
            PClause::RegionOutlives { .. } => out.push(clause),
        }
    }
    if let Some(cache) = memo {
        cache.insert(key, (start, out.len()));
    }
    Ok(())
}

/// A projection is keyed by the declaring trait, even when accessed from
/// a subtrait. Substitute each edge (including reordered generic arguments)
/// before appending any arguments of the associated type itself.
fn declaring_trait<'n>(
    trait_: ItemKey,
    args: List,
    name: Name,
    ctx: &dyn LowerContext<'n>,
    tys: &mut PortableTys<'_>,
    range: blaze_surface::Range,
) -> Result<Option<(ItemKey, List)>, Refused> {
    if ctx.assoc_type(trait_, name).is_some() {
        return Ok(Some((trait_, args)));
    }
    let scratch = blaze_own::HeapArena::with_chunk(1024);
    let mut memo = None;
    search_supers(trait_, args, name, ctx, tys, scratch.alloc(), range, 0, &mut memo)
}

fn search_supers<'n, 's>(
    trait_: ItemKey,
    args: List,
    name: Name,
    ctx: &dyn LowerContext<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'s>,
    range: blaze_surface::Range,
    depth: u32,
    memo: &mut TraversalMemo<'s, Option<(ItemKey, List)>>,
) -> Result<Option<(ItemKey, List)>, Refused> {
    let Some((supers, source)) = ctx.direct_supers(trait_) else { return Ok(None) };
    if supers.is_empty() {
        return Ok(None);
    }
    if depth >= 128 {
        return Err(Refused::Form { what: "recursive supertrait projection", range });
    }
    let key = (trait_, args, depth);
    if let Some(&hit) = memo.as_ref().and_then(|m| m.get(&key)) {
        return Ok(hit);
    }
    if supers.len() > 1 && memo.is_none() {
        *memo = Some(Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }));
    }
    let actual = Buffer::from_slice_in(tys.view().list(args)?, alloc);
    let mut candidate = None;
    let mut applied = Buffer::new_in(alloc);
    for parent in supers {
        applied.clear();
        applied.push(*actual.first().ok_or(Refused::Form { what: "supertrait without Self", range })?);
        match source {
            Some(src) => applied.extend_from_slice(src.list(parent.args)?),
            None => applied.extend_from_slice(tys.view().list(parent.args)?),
        }
        for ty in applied.iter_mut().skip(1) {
            *ty = match source {
                Some(src) => tys.copy_from(src, *ty, Some(&actual))?,
                None => tys.subst(*ty, &actual)?,
            };
        }
        let args = tys.intern_list(&applied)?;
        let found = if ctx.assoc_type(parent.trait_, name).is_some() {
            Some((parent.trait_, args))
        } else {
            search_supers(parent.trait_, args, name, ctx, tys, alloc, range, depth + 1, memo)?
        };
        if let Some(found) = found {
            if candidate.is_some() && candidate != Some(found) {
                return Err(Refused::Form { what: "ambiguous supertrait projection", range });
            }
            candidate = Some(found);
        }
    }
    if let Some(cache) = memo {
        cache.insert(key, candidate);
    }
    Ok(candidate)
}

fn append_gat_args<'n>(
    view: &ZirBodyView<'_>,
    base: List,
    gat_args: List,
    declaration: Option<ItemKey>,
    offset: u32,
    block: Option<ScopeId>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<List, Refused> {
    let mut all = Buffer::new_in(alloc);
    all.extend_from_slice(tys.view().list(base)?);
    collect_positional_generic_args(
        view, gat_args, declaration, offset, block, module, ctx, scope, None, tys, &mut all, alloc,
    )?;
    Ok(tys.intern_list(&all)?)
}

/// Resolves a trait path `pid` to `(trait_item_key, final_segment)`.
pub fn resolve_trait_path_key<'n>(
    view: &ZirBodyView<'_>,
    pid: PathIdx,
    owner: Option<ItemKey>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    alloc: Alloc<'n>,
) -> Result<Option<(ItemKey, Segment)>, Refused> {
    let pr = view.path(pid)?;
    let seg_nodes = view.segments(pr)?;
    let mut seg_texts: Buffer<'_, &str> = Buffer::with_capacity_in(seg_nodes.len(), alloc);
    let mut last_seg = None;
    for &sn in seg_nodes {
        let seg = Segment::decode(sn)?;
        if seg.kind == SegKind::Ident {
            let Some(name) = seg.name else {
                return Err(Refused::Form {
                    what: "trait path segment without a name", range: view.site(view.path_range(pid)?)?,
                });
            };
            let text = view.name_text(name)?;
            if text != "$crate" {
                seg_texts.push(text);
            }
        }
        last_seg = Some(seg);
    }
    let Some(last_seg) = last_seg else { return Ok(None) };
    if seg_texts.is_empty() {
        return Ok(None);
    }
    let Some((site, kind)) = type_path_site(ctx, module, view, pid, pr) else { return Ok(None) };
    let written = Written { kind, segments: &seg_texts };
    let Ok(resolved) = ctx.path(owner.zip(pr.scope), site, Namespace::Types, written, alloc) else { return Ok(None) };
    let Some(def) = resolved.whole(seg_texts.len()) else { return Ok(None) };
    let key = to_tc_key(def.key);
    let is_trait = matches!(def.kind, DefKind::Trait)
        || matches!(ctx.items().get(&key).map(|i| i.detail), Some(ItemDetail::Trait | ItemDetail::TraitAlias));
    Ok(is_trait.then_some((key, last_seg)))
}

/// Collects positional `Type` and `Const` generic arguments from a `Segment` into `out`.
pub fn collect_positional_generic_args<'n>(
    view: &ZirBodyView<'_>,
    args: List,
    declaration: Option<ItemKey>,
    offset: u32,
    block: Option<ScopeId>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    mut impl_trait_clauses: Option<&mut Buffer<'n, PClause>>,
    tys: &mut PortableTys<'_>,
    out: &mut Buffer<'n, PTy>,
    alloc: Alloc<'n>,
) -> Result<(), Refused> {
    {
        let arg_rows = view.rows(args)?;
        for &an in arg_rows {
            // Lifetimes do not occupy slots. Object and for-fields bounds
            // omit Self from their stored arguments but not the declaration.
            let index = u32::try_from(out.len()).ok().and_then(|n| offset.checked_add(n))
                .ok_or(Refused::Form { what: "generic argument index overflow", range: Default::default() })?;
            let expected = declaration.and_then(|item| ctx.const_param_ty(item, index));
            match GenericArg::decode(an)? {
                GenericArg::Type(t) => {
                    if expected.is_some() {
                        if let TypeRef::Path(pid) = view.ty(t)? {
                            out.push(lower_path_type(
                                view, t, pid, module, ctx, scope, impl_trait_clauses.as_deref_mut(), tys, alloc, expected,
                            )?);
                            scope.check_generic_bound(view, t, None, ctx)?;
                            continue;
                        }
                    }
                    out.push(lower_type_ref(view, t, module, ctx, scope, impl_trait_clauses.as_deref_mut(), tys, alloc)?);
                    scope.check_generic_bound(view, t, declaration, ctx)?;
                }
                GenericArg::Const(c) => {
                    out.push(match expected {
                        Some(ty) => lower_const_argument(view, c, ty, block, module, ctx, scope, tys, alloc)?,
                        None if declaration.map_or(false, |item| ctx.defer_const_param(item, index)) =>
                            tys.intern(PNode::Error)?,
                        None => return Err(Refused::Form {
                            what: "const argument without a declared const parameter",
                            range: view.site(view.const_range(c)?)?,
                        }),
                    });
                }
                GenericArg::Lifetime(_) | GenericArg::AssocType { .. }
                | GenericArg::AssocConst { .. } | GenericArg::AssocBound { .. } => {}
            }
        }
    }
    Ok(())
}

/// A const argument is checked in the context of its parameter, even when
/// the RHS is an unsuffixed integer or a call with no explicit result type.
fn lower_const_argument<'n>(
    view: &ZirBodyView<'_>,
    c: ConstIdx,
    expected: PTy,
    block: Option<ScopeId>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let range = view.const_range(c)?;
    let text = view.text_at(range)?.trim();
    let inner = text.strip_prefix('{').and_then(|t| t.strip_suffix('}')).map_or(text, str::trim);
    let ty = match ctx.body_types() {
        Some(src) => tys.copy_from(src, expected, None)?,
        None => expected,
    };
    let node = tys.view().node(ty)?;
    let local = scope.body_owner.zip(block)
        .and_then(|(owner, id)| ctx.local_value(owner, id, Name::of(blaze_scope::task::unraw(inner))));
    if local.is_none() {
        if let Some(entry) = scope.lookup(Name::of(inner)).filter(|entry| entry.is_const) {
            let source = entry.const_ty.or_else(|| scope.body_owner.and_then(|owner| ctx.const_param_ty(owner, entry.index)));
            if source.map_or(false, |t| t != expected) {
                return Err(Refused::Form { what: "const parameter type mismatch", range: view.site(range)? });
            }
            return Ok(tys.intern(PNode::ConstParam(entry.index))?);
        }
        if matches!(node, PNode::Bool) && matches!(inner, "true" | "false") {
            return Ok(tys.intern(PNode::ConstValue { ty, bits: u128::from(inner == "true") })?);
        }
        // A head may need a literal before bodies can be evaluated. Preserve
        // explicit suffixes and leave mismatches and overflow to the checker.
        if let Some((bits, suffix)) = integer_literal(inner) {
            let ptr = if suffix.map_or(true, |prim| pnode_of_prim(prim) == node) {
                ctx.names().crate_of(module).and_then(|krate| {
                    ctx.names().krate(krate).cfg.atoms().iter()
                        .find(|(name, _)| *name == "target_pointer_width")
                        .and_then(|(_, value)| value.and_then(|v| v.parse::<u8>().ok()))
                })
            } else {
                None
            };
            if let Some(ptr) = ptr.filter(|p| *p > 0 && *p <= 128) {
                let width = match node {
                    PNode::Int(i) => Some(i.bit_width(ptr) - 1),
                    PNode::Uint(u) => Some(u.bit_width(ptr)),
                    PNode::Bool | PNode::Char | PNode::Float(..) | PNode::Str | PNode::Never | PNode::Tuple(..)
                    | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..)
                    | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                    | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                    | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                    | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => None,
                };
                if width.map_or(false, |w| w == 128 || bits < (1u128 << w)) {
                    return Ok(tys.intern(PNode::ConstValue { ty, bits })?);
                }
            }
        } else if matches!(node, PNode::Adt(..) | PNode::Uint(UintTy::Usize)) {
            let folded = lower_const_expr_arg(view, c, block, module, ctx, scope, tys, alloc)?;
            if matches!(tys.view().node(folded)?, PNode::ConstValue { ty: found, .. } if found == ty) {
                return Ok(folded);
            }
        }
    }
    deferred_const(view, c, block, ConstContext::Argument(expected), ctx, scope, tys)
}

/// Array lengths in a body inherit the type's lexical block.
fn lower_usize_expr<'n>(
    view: &ZirBodyView<'_>,
    c: ConstIdx,
    array: TypeId,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let range = view.const_range(c)?;
    let mut block = None;
    if let Some(owner) = scope.body_owner {
        let text = view.text_at(range)?.trim();
        let name = text.strip_prefix('{').and_then(|t| t.strip_suffix('}')).map_or(text, str::trim);
        // A constant declared in a block hides both a module constant and
        // a generic parameter. Check it before either fast path below.
        if parse_int_literal(name).is_none() {
            block = view.type_scope(array)?;
            if let Some(key) = block.and_then(|id| ctx.local_value(owner, id, Name::of(blaze_scope::task::unraw(name)))) {
                if !ctx.items().get(&key).map_or(false, |item| matches!(item.detail, ItemDetail::Const { .. })) {
                    return Err(Refused::Form { what: "array length names a non-constant item", range: view.site(range)? });
                }
                if let Some(value) = ctx.eval_const_u64(key) {
                    return Ok(tys.usize_value(value)?);
                }
                scope.pending_bound = Some(key);
                return Err(Refused::Form { what: "unevaluated local array length", range: view.site(range)? });
            }
        }
    }
    let ty = lower_const_expr_arg(view, c, block, module, ctx, scope, tys, alloc)?;
    if matches!(tys.view().node(ty)?, PNode::Error) {
        return deferred_const(view, c, block, ConstContext::ArrayLength, ctx, scope, tys);
    }
    Ok(ty)
}

fn deferred_const<'n>(
    view: &ZirBodyView<'_>,
    c: ConstIdx,
    block: Option<ScopeId>,
    expected: ConstContext,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
) -> Result<PTy, Refused> {
    let range = view.const_range(c)?;
    if let Some(owner) = scope.signature_owner.or(scope.body_owner)
        .filter(|_| scope.body_owner.is_some() || !range.in_expansion())
    {
        // Signature and body ZIR number their constants independently.
        let key = anon_const_key(owner, if scope.body_owner.is_some() { 13 } else { 9 }, c.0);
        if let ConstContext::Argument(expected) = expected {
            if let Some(bits) = ctx.eval_const_bits(key) {
                let ty = match ctx.body_types() {
                    Some(src) => tys.copy_from(src, expected, None)?,
                    None => expected,
                };
                return Ok(tys.intern(PNode::ConstValue { ty, bits })?);
            }
        } else if let Some(bits) = ctx.eval_const_u64(key) {
            return Ok(tys.usize_value(bits)?);
        }
        if !scope.pending_exprs.iter().any(
            |entry: &(ItemKey, BodyRange, Option<ScopeId>, ConstContext)| entry.0 == key,
        ) {
            scope.pending_exprs.push((key, range, block, expected));
        }
    }
    Ok(tys.intern(PNode::Error)?)
}

/// Folds lengths and unit variants only in an already known type context.
fn lower_const_expr_arg<'n>(
    view: &ZirBodyView<'_>,
    c: ConstIdx,
    block: Option<ScopeId>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let range = view.const_range(c)?;
    let source = view.text_at(range)?;
    let raw = source.trim();
    let trimmed = raw
        .strip_prefix('{')
        .and_then(|s| s.strip_suffix('}'))
        .map_or(raw, str::trim);

    if trimmed == "true" {
        let bool_ty = tys.intern(PNode::Bool)?;
        return Ok(tys.intern(PNode::ConstValue { ty: bool_ty, bits: 1 })?);
    }
    if trimmed == "false" {
        let bool_ty = tys.intern(PNode::Bool)?;
        return Ok(tys.intern(PNode::ConstValue { ty: bool_ty, bits: 0 })?);
    }
    if let Some(val) = parse_int_literal(trimmed).and_then(|v| u64::try_from(v).ok()) {
        return Ok(tys.usize_value(val)?);
    }
    if let Some(value) = literal_array_length(trimmed, module, ctx, alloc) {
        return Ok(tys.usize_value(value)?);
    }
    if trimmed.ends_with(')') {
        if let Some(bytes) = integer_size_bound(trimmed, block, module, ctx, scope, tys.view(), alloc) {
            return Ok(tys.usize_value(u64::from(bytes))?);
        }
    }
    // Check lexical const generic parameters in scope (`const N: usize`).
    if let Some(entry) = scope.lookup(Name::of(trimmed)).filter(|entry| entry.is_const) {
        return Ok(tys.intern(PNode::ConstParam(entry.index))?);
    }
    // Local siblings may still be waiting for registration. Leave a bare name
    // to the deferred expression instead of folding a shadowed module constant.
    if scope.signature_block.is_some() && !trimmed.contains("::") {
        return Ok(tys.intern(PNode::Error)?);
    }
    if let Some(key) = const_path(view, range, trimmed, module, ctx, alloc)? {
        if let Some((adt, index)) = ctx.unit_variant(key) {
            return Ok(tys.variant_value(adt, index)?);
        }
        if let Some(val) = signature_usize(ctx, key, None) {
            return Ok(tys.usize_value(val)?);
        }
    }
    Ok(tys.intern(PNode::Error)?)
}

pub(crate) fn const_path<'n>(
    view: &ZirBodyView<'_>,
    range: BodyRange,
    trimmed: &str,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    alloc: Alloc<'n>,
) -> Result<Option<ItemKey>, Refused> {
    let source = view.text_at(range)?;
    let mut segs = Buffer::new_in(alloc);
    if trimmed.starts_with("::") {
        segs.push("{{root}}");
    }
    for part in trimmed.split("::") {
        let p = part.trim();
        if !p.is_empty() {
            segs.push(p);
        }
    }
    let prefix = path_prefix(&segs);
    if prefix < segs.len() {
        // A braced const argument's first token may be the brace, not the path.
        let at = view.site(range)?;
        let offset = blaze_scope::expansion_origins::offset_in(source, trimmed)
            .ok_or(Refused::Form { what: "const path outside its argument", range: at })?;
        let mut mark = with alloc = alloc { view.marks_in(range) }?.iter()
            .find(|(start, _)| *start == offset).map(|&(_, mark)| mark);
        if mark.is_none() && !range.in_expansion() {
            if let Some(marks) = ctx.text_marks() {
                mark = marks.mark_of(trimmed).map_err(|_| Refused::Form {
                    what: "const path outside its expansion",
                    range: at,
                })?;
            }
        }
        let first = *segs.first().ok_or(Refused::Form { what: "empty const path", range: at })?;
        let Some((site, kind)) = path_site(ctx.names(), module, mark, first, prefix) else {
            return Err(Refused::Form {
                what: "const path without a valid expansion site",
                range: at,
            });
        };
        let segments = segs.get(prefix..).ok_or(Refused::Form { what: "invalid const path prefix", range: at })?;
        let written = Written { kind, segments };
        if let Ok(resolved) = ctx.path(None, site, Namespace::Values, written, alloc) {
            if resolved.consumed == written.segments.len() {
                return Ok(Some(to_tc_key(resolved.def.key)));
            }
        }
    }
    Ok(None)
}

/// An impl header can contain a closed array length before there is a world
/// to evaluate it in. In particular core recursively expands array lengths as
/// (N - 1) with N already substituted. Parse the expression with ZIR and use
/// the target's constant arithmetic. Anything needing names waits for the world.
fn literal_array_length<'n>(
    text: &str,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    alloc: Alloc<'n>,
) -> Option<u64> {
    use blaze_consteval::arith::{Plant, int_binop};
    use form::{BinOp, Expr, ExprId, IntSuffix, Lit};
    fn evaluate(view: &ZirBodyView<'_>, expr: ExprId, width: u32, depth: u32) -> Option<u128> {
        if depth >= 256 {
            return None;
        }
        match view.expr(expr).ok()? {
            Expr::Paren(inner) => evaluate(view, inner, width, depth + 1),
            Expr::Lit(Lit::Int(None | Some(IntSuffix::Uint(UintTy::Usize)))) => {
                let value = parse_int_literal(view.text_at(view.expr_range(expr).ok()?).ok()?)?;
                (value < (1u128 << width)).then_some(value)
            }
            Expr::Binary { op, lhs, rhs } if matches!(op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem |
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
            ) => {
                let a = evaluate(view, lhs, width, depth + 1)?;
                let b = evaluate(view, rhs, width, depth + 1)?;
                int_binop(op, a, b, width, false, (width, false), Plant::None).ok()
            }
            Expr::Missing | Expr::Lit(..) | Expr::Local { .. } | Expr::Path(..) | Expr::Block { .. }
            | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
            | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Yield { .. }
            | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. }
            | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. }
            | Expr::Ref { .. } | Expr::OutRef { .. } | Expr::Cast { .. } | Expr::Tuple { .. }
            | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Index { .. }
            | Expr::ReflectedField { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. }
            | Expr::MacroCall { .. } | Expr::Asm { .. } | Expr::OffsetOf { .. } | Expr::Underscore
            | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..) | Expr::Record { .. } | Expr::InlineFor { .. }
            | Expr::InferredVariant { .. } => None,
        }
    }
    let text = text.trim();
    if !matches!(text.as_bytes().first(), Some(b'(' | b'0'..=b'9')) {
        return None;
    }
    let names = ctx.names();
    let krate = names.crate_of(module)?;
    let cfg = &names.krate(krate).cfg;
    let width = cfg.atoms().iter().find(|(name, _)| *name == "target_pointer_width")?.1?.parse::<u32>().ok()?;
    if width == 0 || width > 64 { return None }
    let range = blaze_surface::Range { start: 0, end: u32::try_from(text.len()).ok()? };
    let body = blaze_zir::body::lower_anon_const(
        text, range, names.edition(krate), &mut crate::front::CrateCfg(cfg), &mut blaze_zir::body::NoModule, alloc,
    ).ok()?;
    let view = body.view();
    if view.diags().next().is_some() || view.unhandled().next().is_some() {
        return None;
    }
    u64::try_from(evaluate(&view, view.body()?.0, width, 0)?).ok()
}

/// A builtin can itself be imported under a different spelling. Only a module
/// or an absent binding permits falling back to the written name.
fn resolved_primitive(name: &str, resolution: Result<Resolved, PathError>) -> Option<Prim> {
    match resolution {
        Ok(found) => {
            let def = found.whole(1)?;
            if def.kind == DefKind::Module {
                return parse_prim(name);
            }
            let blaze_scope::Builtin::Named(builtin) = blaze_scope::builtin_of(def.key)? else {
                return None;
            };
            parse_prim(builtin)
        }
        Err(error) if error.why == Why::NotFound => parse_prim(name),
        Err(_) => None,
    }
}

#[cfg(test)]
#[test]
fn const_u8_does_not_shadow_primitive_u8() {
    let arena = blaze_own::HeapArena::new();
    let mut tys = PortableTys::new_in(arena.alloc());
    let mut scope = ParamScope::empty(arena.alloc());
    let name = Name::of("u8");
    let usize_ty = crate::must_ok(tys.intern(PNode::Uint(UintTy::Usize)), "intern usize");
    scope.push_entry(ParamEntry { name, index: 0, is_const: true, const_ty: Some(usize_ty) });
    assert!(crate::must_some(scope.lookup(name), "look up const parameter").is_const);
    assert!(scope.type_param(name).is_none());
    let absent = PathError { module: ScopeItemKey(ContentId([0; 32])), at: 0, why: Why::NotFound };
    assert!(matches!(resolved_primitive("u8", Err(absent)), Some(Prim::Uint(UintTy::U8))));

    let mut types = ParamScope::empty(arena.alloc());
    types.push_entry(ParamEntry { name, index: 0, is_const: false, const_ty: None::<PTy> });
    assert!(types.type_param(name).is_some());
}

/// Integer byte conversions declare their lengths with `size_of::<Self>()`.
/// Resolve the callee before folding so a shadowing function is never treated
/// as core's size query. Widths come from the target, including for usize.
fn integer_size_bound<'n>(
    source: &str,
    block: Option<ScopeId>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &ParamScope<'n>,
    types: PTys<'_>,
    alloc: Alloc<'n>,
) -> Option<u8> {
    use blaze_expand::TokenKind;
    let names = ctx.names();
    let module = block.and_then(|s: ScopeId| scope.body_modules.get(crate::index(s.0))).copied().unwrap_or(module);
    let local = scope.body_owner.zip(block);
    let krate = names.crate_of(module)?;
    let tokens = blaze_expand::lex(source, names.edition(krate), alloc).ok()?;
    let [callee, a, b, lt, arg, gt, open, close] = tokens.tokens() else { return None };
    if !matches!(a.kind, TokenKind::Punct { char: ':', .. })
        || !matches!(b.kind, TokenKind::Punct { char: ':', .. })
        || !matches!(lt.kind, TokenKind::Punct { char: '<', .. })
        || !matches!(gt.kind, TokenKind::Punct { char: '>', .. })
        || !matches!(open.kind, TokenKind::Open(blaze_expand::Delim::Paren))
        || !matches!(close.kind, TokenKind::Close(blaze_expand::Delim::Paren))
    {
        return None;
    }
    let written = Written { kind: PathKind::Plain, segments: &[tokens.text_of(callee)] };
    let Ok(callee_path) = ctx.path(local, module, Namespace::Values, written, alloc) else {
        return None;
    };
    let def = callee_path.whole(1)?;
    let item = ctx.items().get(&to_tc_key(def.key))?;
    if names.krate(item.krate).name != "core" || item.name != Some("size_of") {
        return None;
    }
    let node = match tokens.text_of(arg) {
        "Self" => types.node(scope.self_ty?).ok()?,
        text => {
            if scope.type_param(Name::of(text)).is_some() {
                return None;
            }
            let written = Written { kind: PathKind::Plain, segments: &[text] };
            let resolution = ctx.path(local, module, Namespace::Types, written, alloc);
            pnode_of_prim(resolved_primitive(text, resolution)?)
        }
    };
    let bits = names.krate(krate).cfg.atoms().iter()
        .find(|(name, _)| *name == "target_pointer_width")?.1?.parse::<u8>().ok()?;
    match node {
        PNode::Int(i) => Some(i.storage_bytes(bits)),
        PNode::Uint(u) => Some(u.storage_bytes(bits)),
        PNode::Bool | PNode::Char | PNode::Float(..) | PNode::Str | PNode::Never | PNode::Tuple(..)
        | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..)
        | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
        | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
        | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
        | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
        | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => None,
    }
}

/// Type heads can refer to free constants before any bodies have been checked.
/// Only fold a complete, single-token usize initializer here. Expressions need
/// the ordinary evaluator, even when the first token happens to be a number.
fn signature_usize(
    ctx: &dyn LowerContext<'_>,
    key: ItemKey,
    pending: Option<&mut Option<ItemKey>>,
) -> Option<u64> {
    let info = ctx.items().get(&key)?;
    if info.container.is_some() || !matches!(info.detail, ItemDetail::Const { .. }) {
        return None;
    }
    let krate = ctx.names().krate(info.krate);
    let extensions = ctx.extensions_for(info.krate, Some(info.scope_key))?;
    match usize_initializer(
        info.text, krate.edition, extensions, &mut crate::front::CrateCfg(&krate.cfg),
        || ctx.eval_const_u64(key),
    )? {
        UsizeInitializer::Value(value) => Some(value),
        UsizeInitializer::Pending => {
            if let Some(slot) = pending { *slot = Some(key); }
            None
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum UsizeInitializer {
    Value(u64),
    Pending,
}

fn usize_initializer(
    text: &str,
    edition: blaze_surface::Edition,
    extensions: edition::Extensions,
    cfg: &mut dyn blaze_zir::body::Cfg,
    evaluated: impl FnOnce() -> Option<u64>,
) -> Option<UsizeInitializer> {
    use blaze_zir::body::{NoModule, lower_body_with_extensions, lower_signature_with_extensions};
    use form::{Expr, IntSuffix, Lit};

    // Signature ZIR skips the initializer. Only inspect the body's root if
    // this declaration actually needs a literal before evaluation settles.
    let scratch = blaze_own::HeapArena::new();
    let signature = lower_signature_with_extensions(text, edition, extensions, cfg, scratch.alloc()).ok()?;
    let head_view = signature.view();
    let ty = TypeId(head_view.head_opt(head::TY)?);
    if head_view.cfg_out() || head_view.diags().next().is_some()
        || head_view.head_opt(head::FLAGS)? & sig::HAS_BODY == 0
        || head_view.text_at(head_view.type_range(ty).ok()?).ok()? != "usize"
    {
        return None;
    }
    if let Some(value) = evaluated() {
        return Some(UsizeInitializer::Value(value));
    }
    let body = lower_body_with_extensions(text, edition, extensions, cfg, &mut NoModule, scratch.alloc()).ok()?;
    let view = body.view();
    let (root, _) = view.body()?;
    if view.diags().next().is_some() || view.unhandled().next().is_some() {
        return Some(UsizeInitializer::Pending);
    }
    let Expr::Lit(Lit::Int(suffix)) = view.expr(root).ok()? else {
        return Some(UsizeInitializer::Pending);
    };
    if !matches!(suffix, None | Some(IntSuffix::Uint(UintTy::Usize))) {
        return None;
    }
    let literal = view.text_at(view.expr_range(root).ok()?).ok()?;
    Some(UsizeInitializer::Value(u64::try_from(parse_int_literal(literal)?).ok()?))
}

#[cfg(test)]
#[test]
fn usize_initializer_ignores_attribute_tokens_and_requires_a_complete_literal() {
    let arena = blaze_own::HeapArena::new();
    let cfg = blaze_scope::task::Cfg::from_atoms(&[], arena.alloc());
    let read = |text: &str| usize_initializer(
        text, blaze_surface::Edition::E2021, edition::Extensions::NONE,
        &mut crate::front::CrateCfg(&cfg), || None,
    );
    assert_eq!(read("#[attr(const N: usize = 88)] pub const N: usize = 3usize;"), Some(UsizeInitializer::Value(3)));
    assert_eq!(read("#[attr(const N: usize = 88)] const N: u32 = 3;"), None);
    assert_eq!(read("const N: usize = 3 + 4;"), Some(UsizeInitializer::Pending));
    assert_eq!(read("const N: usize = 3u8;"), None);
}

/// Portable components have no slot for a pointer bound. Restore the enclosing
/// position even when lowering fails and the caller defers the type.
pub(crate) fn lower_component<'n>(
    view: &ZirBodyView<'_>, tid: TypeId, module: ScopeItemKey, ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>, clauses: Option<&mut Buffer<'n, PClause>>,
    tys: &mut PortableTys<'_>, alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let outer = core::mem::replace(&mut scope.in_component, true);
    let result = lower_type_ref(view, tid, module, ctx, scope, clauses, tys, alloc);
    scope.in_component = outer;
    result
}

/// Lowers any ZIR `TypeRef` into `tys` using the active `ParamScope` and `LowerContext`.
///
/// If `impl_trait_clauses` is `Some`, argument-position `impl Trait` allocates an anonymous
/// generic parameter in `scope` and appends its bounds to `impl_trait_clauses`.
pub fn lower_type_ref<'n>(
    view: &ZirBodyView<'_>,
    tid: TypeId,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    mut impl_trait_clauses: Option<&mut Buffer<'n, PClause>>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let tref = view.ty(tid)?;
    let node = match tref {
        TypeRef::Never => PNode::Never,
        TypeRef::Infer => PNode::Infer,
        TypeRef::Ref { mutbl, inner, .. } => {
            let inner_ty =
                lower_component(view, inner, module, ctx, scope, impl_trait_clauses, tys, alloc)?;
            PNode::Ref(mutbl, inner_ty)
        }
        TypeRef::OutRef { inner, .. } => {
            let inner_ty =
                lower_component(view, inner, module, ctx, scope, impl_trait_clauses, tys, alloc)?;
            PNode::OutRef(inner_ty)
        }
        TypeRef::Ptr { mutbl, inner } => {
            let inner_ty =
                lower_component(view, inner, module, ctx, scope, impl_trait_clauses, tys, alloc)?;
            PNode::Ptr(mutbl, inner_ty)
        }
        TypeRef::Slice(inner) => {
            let inner_ty =
                lower_component(view, inner, module, ctx, scope, impl_trait_clauses, tys, alloc)?;
            PNode::Slice(inner_ty)
        }
        TypeRef::Tuple(list) => {
            let ids = view.ids(list)?;
            let mut elems = Buffer::with_capacity_in(ids.len(), alloc);
            for &id in ids {
                elems.push(lower_component(
                    view,
                    TypeId(id),
                    module,
                    ctx,
                    scope,
                    impl_trait_clauses.as_deref_mut(),
                    tys,
                    alloc,
                )?);
            }
            let interned = tys.intern_list(&elems)?;
            PNode::Tuple(interned)
        }
        TypeRef::Array { elem, len } => {
            let elem_ty =
                lower_component(view, elem, module, ctx, scope, impl_trait_clauses, tys, alloc)?;
            let len_ty = lower_usize_expr(view, len, tid, module, ctx, scope, tys, alloc)?;
            PNode::Array(elem_ty, len_ty)
        }
        TypeRef::FnPtr { params, ret, abi, unsafety, extern_, variadic, pure, effects } => {
            let annotated = pure || effects.is_some();
            if annotated {
                scope.check_pointer_bound(view, tid)?;
            }
            if annotated && !scope.pointer_bounds.contains_key(&tid.0) {
                let krate = ctx.names().crate_of(module).ok_or(Refused::Form {
                    what: "missing crate for pointer effects", range: view.site(view.type_range(tid)?)?,
                })?;
                let explicit = ctx.names().krate(krate).implicit.std.blaze_edition()
                    .is_some_and(edition::BlazeEdition::forces_explicit_effects);
                let row = match scope.effect_marks.as_mut() {
                    Some(marks) => marks.pointer(view, explicit, pure, effects)?,
                    None => crate::effects::pointer(view, explicit, pure, effects)?,
                };
                if let Some(bound) = row {
                    scope.pointer_bounds.insert(tid.0, bound);
                }
            }
            let mut list = Buffer::new_in(alloc);
            for &pnode in view.rows(params)? {
                let param = Param::decode(pnode)?;
                if !param.variadic {
                    let Some(pt) = param.ty else {
                        return Err(Refused::Form {
                            what: "function pointer parameter without a type",
                            range: view.site(view.type_range(tid)?)?,
                        });
                    };
                    list.push(lower_component(view, pt, module, ctx, scope, None, tys, alloc)?);
                }
            }
            let ret_ty = match ret {
                Some(rt) => lower_component(view, rt, module, ctx, scope, None, tys, alloc)?,
                None => {
                    let unit = tys.intern_list(&[])?;
                    tys.intern(PNode::Tuple(unit))?
                }
            };
            list.push(ret_ty);
            let interned = tys.intern_list(&list)?;
            let header = FnPtrHeader {
                abi: signature_abi(view, extern_, abi, alloc)?,
                safety: if unsafety { Safety::Unsafe } else { Safety::Safe },
                c_variadic: variadic,
            };
            PNode::FnPtr(interned, header)
        }
        TypeRef::Path(pid) => {
            return lower_path_type(view, tid, pid, module, ctx, scope, impl_trait_clauses, tys, alloc, None::<PTy>);
        }
        TypeRef::Dyn(bounds) => {
            return lower_dyn_type(view, bounds, module, ctx, scope, tys, alloc);
        }
        TypeRef::Impl(bounds) => {
            if let Some(clauses) = impl_trait_clauses {
                let idx = scope.reserve_param();
                let param_ty = tys.intern(PNode::Param(idx))?;
                let sizing = written_size(view, bounds, module, ctx, alloc)?;
                if let Some(sized) = sizing.implied(ctx, ctx.lang_item(LangItem::Sized)) {
                    let args = tys.intern_list(&[param_ty])?;
                    clauses.push(PClause::Trait { trait_: sized, args });
                }
                lower_bound_list(view, param_ty, bounds, module, ctx, scope, tys, clauses, alloc)?;
                return Ok(param_ty);
            }
            let Some(owner) = scope.return_owner else {
                return Err(Refused::Form {
                    what: "impl Trait outside a function binder",
                    range: view.site(view.type_range(tid)?)?,
                });
            };
            let (slot, opaque) = reserve_return_opaque(owner, scope, tys, alloc)?;
            let mut clauses = Buffer::new_in(alloc);
            lower_bound_list(view, opaque, bounds, module, ctx, scope, tys, &mut clauses, alloc)?;
            let sizing = written_size(view, bounds, module, ctx, alloc)?;
            if let Some(sized) = sizing.implied(ctx, ctx.lang_item(LangItem::Sized)) {
                let args = tys.intern_list(&[opaque])?;
                clauses.push(PClause::Trait { trait_: sized, args });
            }
            let Some((_, bounds)) = scope.return_bounds.get_mut(slot) else {
                return Err(Refused::Form {
                    what: "missing impl Trait return bounds",
                    range: view.site(view.type_range(tid)?)?,
                });
            };
            *bounds = clauses;
            return Ok(opaque);
        }
        TypeRef::InRegion { ty: inner, .. } | TypeRef::For { inner, .. }
        | TypeRef::Refined { base: inner, .. } => {
            let ty = lower_type_ref(view, inner, module, ctx, scope, impl_trait_clauses, tys, alloc)?;
            if !scope.pointer_bounds.is_empty() {
                if let Some(&bound) = scope.pointer_bounds.get(&inner.0) {
                    scope.pointer_bounds.insert(tid.0, bound);
                }
            }
            return Ok(ty);
        }
        TypeRef::Pat { base, pat } => {
            let base_ty = lower_component(view, base, module, ctx, scope, impl_trait_clauses, tys, alloc)?;
            let range = view.site(view.type_range(tid)?)?;
            let mut written = Text::from_str_in(view.text_at(view.type_range(base)?)?, alloc);
            written.push_str(" is ");
            match pat {
                form::TyPat::NotNull => written.push_str("!null"),
                form::TyPat::Of(p) => written.push_str(view.text_at(view.pat_range(p)?)?),
                form::TyPat::In(c) => {
                    written.push_str("in ");
                    written.push_str(view.text_at(view.const_range(c)?)?);
                }
            }
            let pattern = parse_pattern_type(written.as_str(), range)?;
            let names = ctx.names();
            let krate = names.crate_of(module).ok_or(Refused::Form {
                what: "pattern type outside a known crate", range,
            })?;
            let width = names.krate(krate).cfg.atoms().iter()
                .find(|(name, _)| *name == "target_pointer_width")
                .and_then(|(_, value)| value.and_then(|v| v.parse::<u32>().ok()))
                .ok_or(Refused::Form { what: "missing pattern type target pointer width", range })?;
            return pattern_type(tys, base_ty, &pattern, width, range, &mut |path| {
                let mut segments = Buffer::new_in(alloc);
                for part in path.split("::") {
                    segments.push(part.trim());
                }
                // Inherent integer bounds are not items in the value namespace.
                // Respect a type or module that shadows the primitive name.
                if segments.len() == 2 {
                    let owner = Written { kind: PathKind::Plain, segments: &segments[..1] };
                    if let Some(def) = names.path(module, Namespace::Types, owner, alloc).ok().and_then(|r| r.whole(1))
                        && let Some(blaze_scope::Builtin::Named(name)) = blaze_scope::builtin_of(def.key)
                        && let Some(prim) = parse_prim(name)
                        && let Some(bits) = integer_limit(prim, segments[1], width)
                    {
                        return Ok(bits);
                    }
                }
                let prefix = path_prefix(&segments);
                let refusal = || Refused::Form { what: "unresolved pattern bound", range };
                let first = segments.first().copied().ok_or_else(refusal)?;
                let (site, kind) = path_site(names, module, None, first, prefix)
                    .ok_or_else(refusal)?;
                let written = Written { kind, segments: segments.get(prefix..).ok_or_else(refusal)? };
                let resolved = names.path(site, Namespace::Values, written, alloc)
                    .map_err(|_| refusal())?;
                let key = to_tc_key(resolved.whole(written.segments.len()).ok_or_else(refusal)?.key);
                if let Some(v) = ctx.eval_const_bits(key) {
                    return Ok(v);
                }
                scope.pending_bound = Some(key);
                Err(Refused::Form { what: "unevaluated pattern type constant", range })
            });
        }
        TypeRef::Macro(_) => {
            // Signatures are unexpanded. Lower the call in its defining module, with
            // the item's token marks. Type ids in the expansion belong to that view.
            let span = view.type_range(tid)?;
            let range = view.site(span)?;
            let refusal = |what| Refused::Form { what, range };
            let text = view.text_at(span)?;
            let names = ctx.names();
            let krate = names.crate_of(module).ok_or(refusal("type macro outside a known crate"))?;
            let scoped = blaze_scope::body_macros::Scoped { names, module, prepared: None };
            let owner = scope.macro_owner.or_else(|| {
                scope.body_owner.or(scope.signature_owner)
                    .and_then(|key| ctx.items().get(&key).map(|info| info.scope_key))
            });
            let held = crate::scope::held_scope(&scoped, owner)
                .map_err(|_| refusal("type macro scope not read"))?;
            let lookup: &dyn blaze_zir::body::by_name::MacroNames<'_> = match &held {
                Some(body) => body,
                None => &scoped,
            };
            let caller = names.krate(krate);
            let host = TypeHost { names, caller, alloc };
            let mut expand = blaze_zir::body::by_name::ByName::with_names(lookup, host, alloc);
            let mut cfg = crate::front::CrateCfg(&caller.cfg);
            let edition = caller.edition;
            let extensions = ctx.extensions_for(krate, owner)
                .ok_or_else(|| refusal("missing language extensions for type macro"))?;
            let lowered = match ctx.text_marks() {
                Some(marks) => {
                    let marked = blaze_zir::body::mark_site::ItemMarks::of(text, marks)
                        .map_err(|_| refusal("type macro outside its marked text"))?;
                    blaze_zir::body::lower_type_text_expanding_marked_with_extensions(
                        marked, edition, extensions, &mut cfg, &mut expand, alloc,
                    )
                }
                None => blaze_zir::body::lower_type_text_expanding_with_extensions(
                    text, edition, extensions, &mut cfg, &mut expand, alloc,
                ),
            }.map_err(|_| refusal("invalid type macro input"))?;
            let expanded = lowered.view();
            if expand.findings().iter().any(|finding| matches!(
                &finding.why,
                blaze_zir::body::by_name::NotExpanded::NoMacro(
                    blaze_zir::body::by_name::NoMacro::Names(blaze_zir::body::expand::MacroLookupError::Need(_)),
                )
            )) {
                return Err(refusal("type macro scope not read"));
            }
            if !expand.findings().is_empty() || !expanded.diags.is_empty() || !expanded.unhandled.is_empty() {
                return Err(refusal("type macro expansion failed"));
            }
            // The expanding feed already handled nested calls within its budget.
            // Never restart that budget for a macro left in the resulting type.
            for i in 0..expanded.types.len() {
                let index = u32::try_from(i).map_err(|_| refusal("expanded type index overflow"))?;
                if matches!(expanded.ty(TypeId(index))?, TypeRef::Macro(_)) {
                    return Err(refusal("unexpanded macro in an expanded type"));
                }
            }
            let root = expanded.type_root().ok_or(refusal("type macro produced no type"))?;
            // Keep lexical parameters and pending work in the enclosing scope, but
            // isolate all TypeIds, including those reached through alias arguments.
            let mut bounds = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
            core::mem::swap(&mut scope.pointer_bounds, &mut bounds);
            let result = lower_type_ref(&expanded, root, module, ctx, scope, impl_trait_clauses, tys, alloc);
            // Restore the caller's map even if lowering failed.
            core::mem::swap(&mut scope.pointer_bounds, &mut bounds);
            let ty = result?;
            if !bounds.is_empty() {
                if let Some(&bound) = bounds.get(&root.0) {
                    scope.pointer_bounds.insert(tid.0, bound);
                }
            }
            return Ok(ty);
        }
        // Even unsupported structural types must report nested contracts
        // before their shape is replaced by the portable error node.
        TypeRef::Record(fields) => {
            for &row in view.rows(fields)? {
                let field = form::Field::decode(row)?;
                if !field.omitted {
                    lower_component(view, field.ty, module, ctx, scope, None, tys, alloc)?;
                }
            }
            PNode::Error
        }
        TypeRef::Union(members) => {
            for &id in view.ids(members)? {
                lower_component(view, TypeId(id), module, ctx, scope, None, tys, alloc)?;
            }
            PNode::Error
        }
        TypeRef::Error => PNode::Error,
    };
    Ok(tys.intern(node)?)
}

/// Signature lowering has the caller's cfg and edition but no file or environment capabilities.
struct TypeHost<'n, 'a> {
    names: &'n Names<'n>,
    caller: &'n CrateNames<'n>,
    alloc: Alloc<'a>,
}

impl ExpandCx for TypeHost<'_, '_> {
    fn blaze_edition(&self) -> Option<blaze_expand::BlazeEdition> {
        self.caller.implicit.std.blaze_edition()
    }

    fn allows_library_macros(&self, krate: CrateItemKey) -> bool {
        self.names.allows_library_macros(krate)
    }

    fn cfg(&self, predicate: &TokenStream<'_>) -> Result<bool, HostError> {
        blaze_zir::body::cfg_outcome(predicate, &mut crate::front::CrateCfg(&self.caller.cfg), self.alloc)
    }

    fn cfg_version_enabled(&self) -> bool {
        self.caller.cfg.cfg_version_enabled()
    }

    fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
        Err(HostError { ask: HostAsk::Env, why: HostWhy::Refused })
    }

    fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
        Err(HostError { ask: HostAsk::Include, why: HostWhy::Refused })
    }

    fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
        Err(HostError { ask: HostAsk::Place, why: HostWhy::Refused })
    }

    fn run_proc_macro<'a>(
        &self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>,
    ) -> Result<Produced<'a>, HostError> {
        Err(HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused })
    }
}

fn lower_dyn_type<'n>(
    view: &ZirBodyView<'_>,
    bounds: List,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let mut preds = Buffer::new_in(alloc);
    let mut has_principal = false;
    {
        let rows = view.rows(bounds)?;
        for &node in rows {
            let Bound::Trait { ty, mods, .. } = Bound::decode(node)? else {
                continue;
            };
            if mods.maybe || mods.negative {
                continue;
            }
            let TypeRef::Path(pid) = view.ty(ty)? else {
                continue;
            };
            let Some((trait_, last_seg)) = resolve_trait_path_key(view, pid, scope.body_owner, module, ctx, alloc)?
            else {
                continue;
            };
            if ctx.trait_is_auto(trait_) {
                preds.push(tys.intern(PNode::ExAuto(trait_))?);
                continue;
            }
            if !has_principal {
                has_principal = true;
                let mut after_self = Buffer::new_in(alloc);
                if last_seg.parenthesized {
                    let mut inputs = Buffer::new_in(alloc);
                    {
                        let arg_rows = view.rows(last_seg.args)?;
                        for &an in arg_rows {
                            if let GenericArg::Type(t) = GenericArg::decode(an)? {
                                inputs.push(lower_component(
                                    view, t, module, ctx, scope, None, tys, alloc,
                                )?);
                            }
                        }
                    }
                    let tup = tys.intern_list(&inputs)?;
                    let tup_ty = tys.intern(PNode::Tuple(tup))?;
                    after_self.push(tup_ty);
                    let list = tys.intern_list(&after_self)?;
                    preds.push(tys.intern(PNode::ExTrait(trait_, list))?);
                    let out_ty = match last_seg.ty {
                        Some(ret) => lower_component(view, ret, module, ctx, scope, None, tys, alloc)?,
                        None => {
                            let u = tys.intern_list(&[])?;
                            tys.intern(PNode::Tuple(u))?
                        }
                    };
                    let fn_once = ctx.lang_item(LangItem::FnOnce).unwrap_or(trait_);
                    preds.push(tys.intern(PNode::ExProj {
                        trait_: fn_once,
                        name: Name::of("Output"),
                        args: list,
                        term: out_ty,
                    })?);
                } else {
                    collect_positional_generic_args(
                        view,
                        last_seg.args,
                        Some(trait_),
                        1,
                        view.path(pid)?.scope,
                        module,
                        ctx,
                        scope,
                        None,
                        tys,
                        &mut after_self,
                        alloc,
                    )?;
                    let list = tys.intern_list(&after_self)?;
                    preds.push(tys.intern(PNode::ExTrait(trait_, list))?);
                    {
                        let arg_rows = view.rows(last_seg.args)?;
                        for &an in arg_rows {
                            if let GenericArg::AssocType { name, args: gat_args, ty } = GenericArg::decode(an)?
                            {
                                let assoc_name = Name::of(view.name_text(name)?);
                                let term =
                                    lower_component(view, ty, module, ctx, scope, None, tys, alloc)?;
                                let proj_args = append_gat_args(
                                    view,
                                    list,
                                    gat_args,
                                    ctx.assoc_type(trait_, assoc_name),
                                    1,
                                    view.path(pid)?.scope,
                                    module,
                                    ctx,
                                    scope,
                                    tys,
                                    alloc,
                                )?;
                                preds.push(tys.intern(PNode::ExProj {
                                    trait_,
                                    name: assoc_name,
                                    args: proj_args,
                                    term,
                                })?);
                            }
                        }
                    }
                }
            }
        }
    }
    if preds.is_empty() {
        return Ok(tys.intern(PNode::Error)?);
    }
    Ok(tys.dynamic(&preds)?)
}

/// Each segment projects from the preceding result. A qualified trait applies
/// only to the first step, then the projection's own bounds determine the next.
fn lower_projections<'n>(
    view: &ZirBodyView<'_>,
    pid: PathIdx,
    first: Segment,
    mut subject: PTy,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    mut impl_trait_clauses: Option<&mut Buffer<'n, PClause>>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let pr = view.path(pid)?;
    let range = view.site(view.path_range(pid)?)?;
    let segments = view.segments(pr)?;
    let mut all_args: Buffer<'n, PTy> = Buffer::new_in(alloc);
    for (index, &node) in segments.iter().enumerate().skip(1) {
        let seg = Segment::decode(node)?;
        let id = seg.name.ok_or(Refused::Form { what: "missing associated type name", range })?;
        let name = Name::of(view.name_text(id)?);
        all_args.clear();
        let mut candidate: Option<(ItemKey, List)> = None;
        if let Some(tr_ty) = first.trait_.filter(|_: &TypeId| index == 1) {
            let TypeRef::Path(tr_pid) = view.ty(tr_ty)? else {
                return Err(Refused::Form { what: "expected trait path in projection", range });
            };
            let (trait_, tr_seg) = resolve_trait_path_key(view, tr_pid, scope.body_owner, module, ctx, alloc)?
                .ok_or(Refused::Form { what: "unresolved trait in projection", range })?;
            all_args.push(subject);
            collect_positional_generic_args(
                view, tr_seg.args, Some(trait_), 0, pr.scope, module, ctx, scope,
                impl_trait_clauses.as_deref_mut(), tys, &mut all_args, alloc,
            )?;
            let args = tys.intern_list(&all_args)?;
            candidate = declaring_trait(trait_, args, name, ctx, tys, range)?;
        } else {
            // The enclosing trait also binds Self, even without a written
            // where-clause. Do not use that binding for an unrelated T in
            // a blanket impl whose Self happens to be T.
            let mut self_head = first.kind == SegKind::SelfTy;
            if let Some(anchor) = first.ty.filter(|_: &TypeId| index == 1 && first.kind == SegKind::Anchor) {
                if let TypeRef::Path(anchor_pid) = view.ty(anchor)? {
                    if let [head] = view.segments(view.path(anchor_pid)?)? {
                        self_head = Segment::decode(*head)?.kind == SegKind::SelfTy;
                    }
                }
            }
            let mut indexing_self: Option<(ItemKey, List)> = None;
            if index == 1 && self_head {
                if let Some(trait_) = scope.self_trait.or_else(|| scope.self_impl.map(|(key, _)| key)) {
                    if let Some((_, rest)) = scope.self_impl {
                        all_args.push(subject);
                        all_args.extend_from_slice(tys.view().list(rest)?);
                    } else {
                        let count = if scope.parent_count == 0 { scope.total_count() } else { scope.parent_count };
                        for i in 0..count {
                            all_args.push(tys.intern(scope.identity_param(i))?);
                        }
                    }
                    let args = tys.intern_list(&all_args)?;
                    candidate = declaring_trait(trait_, args, name, ctx, tys, range)?;
                    if first.kind == SegKind::SelfTy && segments.len() == 2 {
                        // Plain Self::Assoc can occur while indexing this trait.
                        indexing_self = Some((trait_, args));
                    }
                }
            }
            let bounds = if let PNode::Param(i) = tys.view().node(subject)? {
                scope.bounds.get(crate::index(i))
            } else {
                scope.projection_bounds.get(&subject)
            };
            if let Some(group) = bounds {
                for &(trait_, args) in group.traits.iter() {
                    if let Some(found) = declaring_trait(trait_, args, name, ctx, tys, range)? {
                        if candidate.is_some() && candidate != Some(found) {
                            return Err(Refused::Form { what: "ambiguous associated type", range });
                        }
                        candidate = Some(found);
                    }
                }
            }
            candidate = candidate.or(indexing_self);
        }
        let Some((trait_, base)) = candidate else {
            // The preliminary predicate pass can encounter U::Item before U's
            // bound. Only plain, single-step shorthand participates in recovery.
            if first.kind != SegKind::Anchor && segments.len() == 2 {
                return Ok(tys.intern(PNode::Error)?);
            }
            return Err(Refused::Form { what: "unresolved associated type", range });
        };
        all_args.clear();
        all_args.extend_from_slice(tys.view().list(base)?);
        collect_positional_generic_args(
            view, seg.args, ctx.assoc_type(trait_, name), 0, pr.scope, module, ctx, scope,
            impl_trait_clauses.as_deref_mut(), tys, &mut all_args, alloc,
        )?;
        let args = tys.intern_list(&all_args)?;
        subject = tys.intern(PNode::Alias { trait_, name, args })?;
    }
    Ok(subject)
}

fn lower_path_type<'n>(
    view: &ZirBodyView<'_>,
    tid: TypeId,
    pid: PathIdx,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    scope: &mut ParamScope<'n>,
    mut impl_trait_clauses: Option<&mut Buffer<'n, PClause>>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
    expected_const: Option<PTy>,
) -> Result<PTy, Refused> {
    let pr = view.path(pid)?;
    // A local type alias or use can occur inside a nested generic argument.
    let module = pr.scope.and_then(|s| scope.body_modules.get(crate::index(s.0))).copied().unwrap_or(module);
    let seg_nodes = view.segments(pr)?;
    let Some(&head) = seg_nodes.first() else {
        return Ok(tys.intern(PNode::Error)?);
    };
    let first_seg = Segment::decode(head)?;

    // A qualified path or leading Self supplies the projection's subject.
    if first_seg.kind == SegKind::Anchor || first_seg.kind == SegKind::SelfTy {
        let subject = if first_seg.kind == SegKind::Anchor {
            let Some(anchor) = first_seg.ty else {
                return Err(Refused::Form { what: "missing projection anchor", range: view.site(view.path_range(pid)?)? });
            };
            lower_component(view, anchor, module, ctx, scope, None, tys, alloc)?
        } else if let Some(self_ty) = scope.self_ty {
            self_ty
        } else {
            return Ok(tys.intern(PNode::Error)?);
        };
        if seg_nodes.len() == 1 {
            if first_seg.trait_.is_some() {
                return Err(Refused::Form { what: "missing associated type", range: view.site(view.path_range(pid)?)? });
            }
            return Ok(subject);
        }
        return lower_projections(view, pid, first_seg, subject, module, ctx, scope, impl_trait_clauses, tys, alloc);
    }

    // Collect plain segment names and decoded segments.
    let mut seg_texts: Buffer<'_, &str> = Buffer::with_capacity_in(seg_nodes.len(), alloc);
    let mut decoded_segs: Buffer<'_, Segment> = Buffer::with_capacity_in(seg_nodes.len(), alloc);
    for &sn in seg_nodes {
        let seg = Segment::decode(sn)?;
        if seg.kind == SegKind::Ident {
            let Some(name) = seg.name else {
                return Err(Refused::Form {
                    what: "type path segment without a name", range: view.site(view.path_range(pid)?)?,
                });
            };
            let text = view.name_text(name)?;
            if text != "$crate" {
                seg_texts.push(text);
            }
        }
        decoded_segs.push(seg);
    }

    // A bare argument like Array<N> parses as a type path even in a declared const slot.
    let single = if !pr.absolute && decoded_segs.len() == 1 && first_seg.kind == SegKind::Ident {
        seg_texts.first().copied()
    } else {
        None
    };
    if let (Some(name), Some(_)) = (single, expected_const) {
        if let Some(param) = scope.lookup(Name::of(name)).filter(|p: &ParamEntry| p.is_const) {
            return Ok(tys.intern(PNode::ConstParam(param.index))?);
        }
    }

    // 3. Lexical generic parameters precede module bindings and builtins.
    if let Some(param) = scope.head_param(view, pr, first_seg, ctx)? {
        if seg_nodes.len() > 1 {
            let subject = tys.intern(PNode::Param(param.index))?;
            return lower_projections(view, pid, first_seg, subject, module, ctx, scope, impl_trait_clauses, tys, alloc);
        }
        if single.is_some() {
            return Ok(tys.intern(PNode::Param(param.index))?);
        }
    }

    // 4. Module path resolution via `blaze-scope::resolve::Names`.
    if seg_texts.is_empty() {
        return Ok(tys.intern(PNode::Error)?);
    }
    let Some((site, kind)) = type_path_site(ctx, module, view, pid, pr) else {
        return Err(Refused::Form {
            what: "type path without a valid expansion site",
            range: view.site(view.path_range(pid)?)?,
        });
    };
    let written = Written { kind, segments: &seg_texts };
    let resolution = ctx.path(scope.body_owner.zip(pr.scope), site, Namespace::Types, written, alloc);
    if let Some(name) = single {
        if let Some(prim) = resolved_primitive(name, resolution) {
            return Ok(tys.intern(pnode_of_prim(prim))?);
        }
    }
    let Ok(resolved) = resolution else {
        if matches!(resolution, Err(error) if error.why == Why::Ambiguous) {
            return Err(Refused::Form {
                what: "ambiguous type path", range: view.site(view.path_range(pid)?)?,
            });
        }
        // Rust parses a bare identifier in angle brackets as a type. If it
        // names only a value, recover its const kind before checking arguments.
        // Body turbofish arguments arrive individually, without the outer
        // declaration. signature_usize checks the resolved constant's type.
        if single.is_some() {
            let def = ctx.path(scope.body_owner.zip(pr.scope), site, Namespace::Values, written, alloc)
                .ok().and_then(|value| value.whole(1));
            if let Some(def) = def {
                let expects_usize = expected_const.map_or(false, |ty: PTy| {
                    matches!(ctx.body_types().unwrap_or_else(|| tys.view()).node(ty), Ok(PNode::Uint(UintTy::Usize)))
                });
                let pending = if expects_usize || scope.body_owner.is_some() {
                    Some(&mut scope.pending_bound)
                } else {
                    None
                };
                if let Some(bits) = signature_usize(ctx, to_tc_key(def.key), pending) {
                    return Ok(tys.usize_value(bits)?);
                }
            }
        }
        return Ok(tys.intern(PNode::Error)?);
    };
    // The scope walker stops at an associated item. Never substitute the prefix
    // ADT for a projection that the signature lowerer did not handle above.
    let Some(def) = resolved.whole(seg_texts.len()) else {
        return Ok(tys.intern(PNode::Error)?);
    };
    let tc_key = to_tc_key(def.key);

    let last_seg = decoded_segs.last().copied().unwrap_or(first_seg);
    let mut lowered_args = Buffer::new_in(alloc);
    collect_positional_generic_args(
        view,
        last_seg.args,
        Some(tc_key),
        0,
        pr.scope,
        module,
        ctx,
        scope,
        impl_trait_clauses.as_deref_mut(),
        tys,
        &mut lowered_args,
        alloc,
    )?;

    // Defaults may refer to earlier arguments. Substitute each in declaration order
    // before creating an ADT node or expanding an alias.
    let written_args = lowered_args.len();
    let default_info = ctx.type_defaults(tc_key);
    if let Some((defaults, source)) = default_info {
        while let Some(&Some(default)) = defaults.get(lowered_args.len()) {
            let arg = match source {
                Some(table) => tys.copy_from(table, default, Some(&lowered_args))?,
                None => tys.subst(default, &lowered_args)?,
            };
            lowered_args.push(arg);
        }
    }

    // Expand type aliases eagerly when already lowered.
    if let Some((alias_generics, alias_ty, alias_tys_opt, mut bound)) = ctx.items().get(&tc_key)
        .filter(|info| info.detail == ItemDetail::TypeAlias)
        .and_then(|_| ctx.type_alias_body(tc_key))
    {
        let subst_slice: Option<&[PTy]> = if lowered_args.len() == crate::index(alias_generics) {
            Some(lowered_args.as_slice())
        } else if alias_generics == 0 {
            Some(&[])
        } else {
            None
        };
        if let Some(args_slice) = subst_slice {
            // The declaration supplies the bound only if the selected
            // parameter ultimately comes from a concrete default.
            if written_args != 0 && (bound.is_some() || !scope.pointer_bounds.is_empty()) {
                let table = alias_tys_opt.unwrap_or_else(|| tys.view());
                let defaults = default_info.map(|(rows, _)| rows).unwrap_or_default();
                bound = scope.substitution_bound(
                    view, table, alias_ty, defaults, Some(last_seg.args), written_args, bound,
                )?;
            }
            if let Some(row) = bound {
                scope.check_pointer_bound(view, tid)?;
                scope.pointer_bounds.insert(tid.0, row);
            }
            let expanded = match alias_tys_opt {
                Some(src_tys) => tys.copy_from(src_tys, alias_ty, Some(args_slice)),
                None => tys.subst(alias_ty, args_slice),
            };
            return Ok(expanded?);
        }
    }

    let args_list = tys.intern_list(&lowered_args)?;
    Ok(tys.intern(PNode::Adt(tc_key, args_list))?)
}

/// Number of path segments represented by the scope resolver's `PathKind`.
pub(crate) fn path_prefix(segments: &[&str]) -> usize {
    match segments.first().copied() {
        Some("{{root}}" | "crate" | "$crate" | "self") => 1,
        Some("super") => segments.iter().take_while(|&&seg| seg == "super").count(),
        Some(_) | None => 0,
    }
}

/// Resolve the first token in the same hygiene context for type and value paths.
/// Opaque marks with a crate but no module (e.g. derives) refer to its root.
pub(crate) fn path_site(
    names: &Names<'_>,
    module: ScopeItemKey,
    mark: Option<TextMark>,
    first: &str,
    supers: usize,
) -> Option<(ScopeItemKey, PathKind)> {
    let kind = match first {
        "{{root}}" => PathKind::Abs,
        "crate" | "$crate" => PathKind::Crate,
        "self" => PathKind::SelfMod,
        "super" => PathKind::Super(u8::try_from(supers).ok()?),
        _ => PathKind::Plain,
    };
    match site_of(mark, first, kind == PathKind::Abs, module) {
        Ok(site) => Some((site.module, site.dollar_crate.map_or(kind, PathKind::DollarCrate))),
        Err(SiteRefused::UnmarkedDollarCrate) => None,
        Err(SiteRefused::OpaqueWithoutModule { krate }) => {
            let c = names.crates().iter().find(|c| c.key == krate)?;
            Some((c.root, kind))
        }
    }
}

fn type_path_site(
    ctx: &dyn LowerContext<'_>,
    module: ScopeItemKey,
    view: &ZirBodyView<'_>,
    pid: PathIdx,
    pr: form::PathRef,
) -> Option<(ScopeItemKey, PathKind)> {
    let rows = view.segments(pr).ok()?;
    let mut supers = 0;
    let first = if pr.absolute {
        "{{root}}"
    } else {
        let head = Segment::decode(*rows.first()?).ok()?;
        match head.kind {
            SegKind::Crate => "crate",
            SegKind::DollarCrate => "$crate",
            SegKind::SelfMod => "self",
            SegKind::Super => {
                for &row in rows {
                    if Segment::decode(row).ok()?.kind != SegKind::Super {
                        break;
                    }
                    supers += 1;
                }
                "super"
            }
            SegKind::Ident => view.name_text(head.name?).ok()?,
            SegKind::SelfTy | SegKind::Anchor => "",
        }
    };
    let mut mark = view.mark_of_path(pid).ok()?;
    if mark.is_none() {
        if let Some(marks) = ctx.text_marks() {
            let range = view.path_range(pid).ok()?;
            if !range.in_expansion() {
                mark = marks.mark_of(view.text_at(range).ok()?).ok()?;
            }
        }
    }
    path_site(ctx.names(), module, mark, first, supers)
}

/// Resolved identities used to classify explicit method receivers.
#[derive(Clone, Copy, Default)]
pub struct ReceiverItems {
    pub pin: Option<ItemKey>,
    pub owned_box: Option<ItemKey>,
    pub rc: Option<ItemKey>,
    pub arc: Option<ItemKey>,
    pub global_alloc: Option<ItemKey>,
}

/// Lowers `Param` list of a function or method (including `self`, `&self`, `&mut self`,
/// `self: Box<Self>`, and trailing `using` capability parameters).
pub fn lower_fn_params<'n>(
    view: &ZirBodyView<'_>,
    module: ScopeItemKey,
    ctx: &dyn LowerContext<'n>,
    receivers: ReceiverItems,
    scope: &mut ParamScope<'n>,
    predicates: &mut Buffer<'n, PClause>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<(Buffer<'n, PTy>, Buffer<'n, UsingParam>, bool, Receiver, ConstUsingCaps, Buffer<'n, (u32, EffectSet)>), Refused> {
    let mut pointers = Buffer::new_in(alloc);
    let mut inputs = Buffer::new_in(alloc);
    let mut using_params = Buffer::new_in(alloc);
    let mut using_caps = ConstUsingCaps::EMPTY;
    let mut self_param = false;
    let mut receiver = Receiver::Absent;

    {
        let param_rows = view.rows(view.list(head::PARAMS))?;
        for (pi, &node) in param_rows.iter().enumerate() {
            let param = Param::decode(node)?;
            if param.variadic {
                continue;
            }
            let missing_type = || Refused::Form { what: "a parameter with no type", range: Default::default() };
            if pi == 0 && param.self_kind != SelfKind::No {
                self_param = true;
                let base_self = match scope.self_ty {
                    Some(s) => s,
                    None => tys.intern(PNode::Param(0))?,
                };
                let ty = match param.self_kind {
                    SelfKind::Value => {
                        receiver = Receiver::Value;
                        base_self
                    }
                    SelfKind::Ref(Mutbl::Not) => {
                        receiver = Receiver::Ref;
                        tys.intern(PNode::Ref(Mutbl::Not, base_self))?
                    }
                    SelfKind::Ref(Mutbl::Mut) => {
                        receiver = Receiver::RefMut;
                        tys.intern(PNode::Ref(Mutbl::Mut, base_self))?
                    }
                    SelfKind::Typed => {
                        let typed = match param.ty {
                            Some(tid) => lower_component(
                                view,
                                tid,
                                module,
                                ctx,
                                scope,
                                Some(predicates),
                                tys,
                                alloc,
                            )?,
                            None => return Err(missing_type()),
                        };
                        receiver = typed_receiver(tys.view(), typed, base_self, receivers)?;
                        typed
                    }
                    SelfKind::No => base_self,
                };
                inputs.push(ty);
                continue;
            }

            let tid = param.ty.ok_or_else(missing_type)?;
            let ty = lower_type_ref(view, tid, module, ctx, scope, Some(predicates), tys, alloc)?;
            let param_index = u32::try_from(inputs.len()).map_err(|_| Refused::Form {
                what: "function parameter index overflow", range: Default::default(),
            })?;
            inputs.push(ty);
            if !scope.pointer_bounds.is_empty() && matches!(tys.view().get(ty), Some(PNode::FnPtr(..))) {
                if let Some(&bound) = scope.pointer_bounds.get(&tid.0) {
                    pointers.push((param_index, bound));
                }
            }
            if param.is_using {
                let (name, cap) = match param.using_name {
                    Some(n) => {
                        let spelling = blaze_scope::task::unraw(view.name_text(n)?);
                        (Name(view.name(n)?), ConstUsingCaps::from_cap_name(spelling))
                    }
                    None => (Name(0), ConstUsingCaps::OTHER_HOST),
                };
                using_caps = using_caps.union(cap);
                let mutbl = if param.using_mut { Mutbl::Mut } else { Mutbl::Not };
                using_params.push(UsingParam { name, mutbl, param_index });
            }
        }
    }

    Ok((inputs, using_params, self_param, receiver, using_caps, pointers))
}

/// Recognize a single borrowing or owning pointer to Self under any Pin layers.
fn typed_receiver(
    tys: PTys<'_>,
    mut ty: PTy,
    self_ty: PTy,
    receivers: ReceiverItems,
) -> Result<Receiver, Refused> {
    let mut pinned = false;
    loop {
        if ty == self_ty {
            return Ok(if pinned { Receiver::Other } else { Receiver::Value });
        }
        match tys.node(ty)? {
            PNode::Adt(item, args) if Some(item) == receivers.pin => {
                let [inner] = tys.list(args)? else { return Ok(Receiver::Other) };
                pinned = true;
                ty = *inner;
            }
            PNode::Adt(item, args) => {
                let owner = if Some(item) == receivers.owned_box {
                    Receiver::Box
                } else if Some(item) == receivers.rc {
                    Receiver::Rc
                } else if Some(item) == receivers.arc {
                    Receiver::Arc
                } else {
                    return Ok(Receiver::Other);
                };
                let args = tys.list(args)?;
                if args.first().copied() != Some(self_ty) {
                    return Ok(Receiver::Other);
                }
                if let [_, allocator] = args {
                    let PNode::Adt(global, _) = tys.node(*allocator)? else {
                        return Ok(Receiver::Other);
                    };
                    if Some(global) != receivers.global_alloc {
                        return Ok(Receiver::Other);
                    }
                } else if args.len() != 1 {
                    return Ok(Receiver::Other);
                }
                return Ok(if pinned { Receiver::PinOfPointer } else { owner });
            }
            PNode::Ref(mutbl, inner) if inner == self_ty => {
                return Ok(match (pinned, mutbl) {
                    (true, Mutbl::Mut) | (true, Mutbl::Not) => Receiver::PinOfPointer,
                    (false, Mutbl::Mut) => Receiver::RefMut,
                    (false, Mutbl::Not) => Receiver::Ref,
                });
            }
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
            | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
            | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
            | PNode::Foreign(..) => return Ok(Receiver::Other),
        }
    }
}

/// In a projection only the direct Self in the subject position is exempt.
/// Trait and associated-type arguments are still part of the signature.
fn signature_names_self(tys: PTys<'_>, inputs: &[PTy], output: PTy) -> Result<bool, Refused> {
    let scratch = blaze_own::HeapArena::new();
    let alloc = scratch.alloc();
    let mut work = Buffer::from_slice_in(inputs, alloc);
    work.push(output);
    let mut seen: Map<PTy, (), FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
    while let Some(ty) = work.pop() {
        if seen.insert(ty, ()).is_some() {
            continue;
        }
        let node = tys.node(ty)?;
        match node {
            PNode::Param(0) => return Ok(true),
            PNode::Alias { args, .. } => {
                let mut args = tys.list(args)?;
                if let Some((&subject, rest)) = args.split_first() {
                    if tys.node(subject)? == PNode::Param(0) {
                        args = rest;
                    }
                }
                work.extend_from_slice(args);
            }
            PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Adt(..)
            | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Coroutine { .. }
            | PNode::Opaque(..) | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::Ref(..)
            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Slice(..) | PNode::ConstValue { .. }
            | PNode::Array(..) | PNode::Future(..) | PNode::Pat(..) | PNode::ExProj { .. } => {
                tys.children_of(node, &mut work)?;
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::Param(_) | PNode::ConstParam(_)
            | PNode::Infer | PNode::Error | PNode::ExAuto(_) | PNode::Foreign(_) => {}
        }
    }
    Ok(false)
}

/// Builds `MemberFacts` for a trait method for `TraitMembers::Known` dyn-compatibility checks.
pub fn trait_fn_member_facts(
    name: Name,
    receiver: Receiver,
    own_non_lifetime_params: u32,
    flags: u32,
    opaque_return: bool,
    inputs: &[PTy],
    output: PTy,
    clauses: &[PClause],
    sized_trait: Option<ItemKey>,
    tys: PTys<'_>,
) -> MemberFacts {
    let rest = if receiver == Receiver::Absent { inputs } else { inputs.get(1..).unwrap_or(&[]) };
    let self_outside_receiver = match signature_names_self(tys, rest, output) {
        Ok(found) => found,
        Err(_) => {
            return MemberFacts {
                name,
                shape: MemberShape::Unread(blaze_typeck::dyn_compat::Unread::SignatureType),
            };
        }
    };
    let where_self_sized = sized_trait.map_or(false, |sized: ItemKey| {
        clauses.iter().any(|c: &PClause| match *c {
            PClause::Trait { trait_, args } if trait_ == sized => {
                tys.list(args).ok().and_then(|a| a.first().copied())
                    .and_then(|t| tys.node(t).ok())
                    == Some(PNode::Param(0))
            }
            PClause::Trait { .. } | PClause::Projection { .. } | PClause::Const { .. }
            | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
            | PClause::ForFields { .. } | PClause::RowLacks { .. } => false,
        })
    });
    MemberFacts {
        name,
        shape: MemberShape::Fn(FnFacts {
            receiver,
            own_non_lifetime_params,
            where_self_sized,
            is_async: (flags & sig::ASYNC) != 0,
            opaque_return,
            self_outside_receiver,
        }),
    }
}

#[cfg(test)]
#[test]
fn typed_receivers_require_one_pointer_to_self_under_pin() {
    let arena = blaze_own::HeapArena::new();
    let mut tys = PortableTys::new_in(arena.alloc());
    let items = ReceiverItems {
        pin: Some(ItemKey(1)),
        owned_box: Some(ItemKey(2)),
        rc: Some(ItemKey(3)),
        arc: Some(ItemKey(4)),
        global_alloc: Some(ItemKey(5)),
    };
    let this = crate::must_ok(tys.intern(PNode::Param(0)), "intern Self");
    let borrowed = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, this)), "intern &Self");
    let one = crate::must_ok(tys.intern_list(&[this]), "intern Self argument");
    let boxed = crate::must_ok(tys.intern(PNode::Adt(ItemKey(2), one)), "intern Box<Self>");
    let boxed_arg = crate::must_ok(tys.intern_list(&[boxed]), "intern boxed argument");
    let pinned = crate::must_ok(tys.intern(PNode::Adt(ItemKey(1), boxed_arg)), "intern Pin<Box<Self>>");
    let pinned_self = crate::must_ok(tys.intern(PNode::Adt(ItemKey(1), one)), "intern Pin<Self>");
    let empty = crate::must_ok(tys.intern_list(&[]), "intern empty arguments");
    let global = crate::must_ok(tys.intern(PNode::Adt(ItemKey(5), empty)), "intern Global");
    let explicit = crate::must_ok(tys.intern_list(&[this, global]), "intern Self and Global");
    let rc = crate::must_ok(tys.intern(PNode::Adt(ItemKey(3), explicit)), "intern Rc<Self, Global>");
    let arc = crate::must_ok(tys.intern(PNode::Adt(ItemKey(4), one)), "intern Arc<Self>");
    let custom = crate::must_ok(tys.intern_list(&[this, boxed]), "intern custom allocator arguments");
    let custom_box = crate::must_ok(tys.intern(PNode::Adt(ItemKey(2), custom)), "intern custom Box");
    let classify = |ty: PTy| {
        crate::must_ok(typed_receiver(tys.view(), ty, this, items), "classify typed receiver")
    };
    assert_eq!(classify(this), Receiver::Value);
    assert_eq!(classify(borrowed), Receiver::Ref);
    assert_eq!(classify(boxed), Receiver::Box);
    assert_eq!(classify(pinned), Receiver::PinOfPointer);
    assert_eq!(classify(pinned_self), Receiver::Other);
    assert_eq!(classify(rc), Receiver::Rc);
    assert_eq!(classify(arc), Receiver::Arc);
    assert_eq!(classify(custom_box), Receiver::Other);
}

#[cfg(test)]
#[test]
fn method_self_exemption_is_limited_to_receiver_and_projection_subject() {
    let arena = blaze_own::HeapArena::new();
    let mut tys = PortableTys::new_in(arena.alloc());
    let this = crate::must_ok(tys.intern(PNode::Param(0)), "intern Self");
    let borrowed = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, this)), "intern &Self");
    let name = Name::of("Assoc");
    let args = crate::must_ok(tys.intern_list(&[this]), "intern projection subject");
    let projection = crate::must_ok(
        tys.intern(PNode::Alias { trait_: ItemKey(1), name, args }),
        "intern Self::Assoc",
    );
    let args = crate::must_ok(tys.intern_list(&[this, borrowed]), "intern GAT arguments");
    let gat = crate::must_ok(
        tys.intern(PNode::Alias { trait_: ItemKey(1), name, args }),
        "intern Self::Assoc<&Self>",
    );
    let mut shared = projection;
    for _ in 0..32 {
        let pair = crate::must_ok(tys.intern_list(&[shared, shared]), "intern shared elements");
        shared = crate::must_ok(tys.intern(PNode::Tuple(pair)), "intern shared tuple");
    }
    let outside = |receiver: Receiver, inputs: &[PTy], output: PTy| {
        let member = trait_fn_member_facts(
            Name::of("method"), receiver, 0, 0, false, inputs, output, &[], None, tys.view(),
        );
        let MemberShape::Fn(facts) = member.shape else { panic!("expected method facts") };
        facts.self_outside_receiver
    };
    assert!(!outside(Receiver::Ref, &[borrowed, projection], projection));
    assert!(!outside(Receiver::Ref, &[borrowed], shared));
    assert!(outside(Receiver::Ref, &[borrowed, borrowed], projection));
    assert!(outside(Receiver::Ref, &[borrowed], this));
    assert!(outside(Receiver::Ref, &[borrowed], gat));
    assert!(outside(Receiver::Absent, &[this], projection));
}

/// Parses `TraitFlags` from a trait item's ZIR signature flags and attributes.
pub fn parse_trait_flags(view: &ZirBodyView<'_>, flags: u32) -> Result<TraitFlags, Refused> {
    let mut bits = 0u32;
    if (flags & sig::AUTO) != 0 {
        bits |= TraitFlags::AUTO | TraitFlags::COINDUCTIVE;
    }
    if (flags & sig::UNSAFE) != 0 {
        bits |= TraitFlags::UNSAFE;
    }
    if (flags & sig::CONST) != 0 {
        bits |= TraitFlags::CONST;
    }
    for &node in view.rows(view.list(head::ATTRS))? {
        let attr = view.attr(node)?;
        match view.text_at(attr.path)?.trim() {
            "marker" => bits |= TraitFlags::MARKER,
            "fundamental" => bits |= TraitFlags::FUNDAMENTAL,
            "rustc_coinductive" => bits |= TraitFlags::COINDUCTIVE,
            "const_trait" | "rustc_const_trait" => bits |= TraitFlags::CONST,
            "blaze::drop_with" | "drop_with" => bits |= TraitFlags::DROP_WITH,
            "blaze::coherent" => bits |= TraitFlags::COHERENT,
            _ => {}
        }
    }
    Ok(TraitFlags(bits))
}

/// Keep the full checker ABI identity even when the backend cannot emit it.
pub(crate) fn abi_literal(token: &str, alloc: Alloc<'_>) -> Option<Abi> {
    if let Some(name) = strip_plain_string_quotes(token).filter(|name| !name.contains('\\')) {
        return Abi::of_name(name);
    }
    let mut name = Text::new_in(alloc);
    if !blaze_expand::decode_str_literal(token, |ch| name.push(ch)) {
        return None;
    }
    Abi::of_name(name.as_str())
}

/// Parses function ABI from ZIR signature flags and ABI string.
pub(crate) fn parse_fn_abi(view: &ZirBodyView<'_>, flags: u32, alloc: Alloc<'_>) -> Result<Abi, Refused> {
    signature_abi(view, (flags & sig::EXTERN) != 0, view.abi(), alloc)
}

fn signature_abi(
    view: &ZirBodyView<'_>,
    extern_: bool,
    abi: Option<BodyRange>,
    alloc: Alloc<'_>,
) -> Result<Abi, Refused> {
    let Some(range) = abi else {
        return Ok(if extern_ { Abi::C } else { Abi::Rust });
    };
    let token = view.text_at(range)?;
    match abi_literal(token, alloc) {
        Some(abi) => Ok(abi),
        None => Err(Refused::Form { what: "invalid explicit ABI (E0703)", range: view.site(range)? }),
    }
}

#[derive(Clone, Copy)]
pub struct ConstUnstable<'n> {
    pub feature: &'n str,
    pub implied_by: Option<&'n str>,
}

/// A const trait or impl supplies both constness and default stability.
#[derive(Clone, Copy)]
pub struct ConstContainer<'n> {
    unstable: Option<ConstUnstable<'n>>,
}

impl<'n> ConstContainer<'n> {
    pub fn read(
        view: &ZirBodyView<'_>,
        flags: u32,
        edition: parser::Edition,
        bump: blaze_own::Bump<'n>,
    ) -> Result<Option<Self>, Refused> {
        if flags & sig::CONST == 0 {
            return Ok(None);
        }
        let mut unstable = None;
        for &row in view.rows(view.list(head::ATTRS))? {
            let attr = view.attr(row)?;
            if view.text_at(attr.path)?.trim() == "rustc_const_unstable" {
                unstable = Some(const_unstable(view, attr.args, edition, bump)?);
            }
        }
        Ok(Some(Self { unstable }))
    }
}

/// Parse only the selected attribute's arguments. Like front2, accept arbitrary
/// string values for reasons but require plain strings for feature names.
fn const_unstable<'n>(
    view: &ZirBodyView<'_>,
    args: BodyRange,
    edition: parser::Edition,
    bump: blaze_own::Bump<'n>,
) -> Result<ConstUnstable<'n>, Refused> {
    use parser::SyntaxKind as K;
    let range = view.site(args)?;
    let bad = || Refused::Form { what: "malformed rustc_const_unstable", range };
    let lex = parser::LexedStr::new(edition, view.text_at(args)?);
    let mut tokens = (0..lex.len()).filter(|&i| !lex.kind(i).is_trivia()).peekable();
    let parens = tokens.peek().is_some_and(|&i| lex.kind(i) == K::L_PAREN);
    if parens {
        tokens.next().ok_or_else(bad)?;
    }
    let mut feature = None;
    let mut implied_by = None;
    loop {
        let Some(i) = tokens.next() else {
            if parens { return Err(bad()); }
            break;
        };
        if parens && lex.kind(i) == K::R_PAREN {
            if tokens.next().is_some() { return Err(bad()); }
            break;
        }
        if lex.kind(i) != K::IDENT || lex.error(i).is_some() {
            return Err(bad());
        }
        let key = lex.text(i);
        let mut value = None;
        if tokens.peek().is_some_and(|&j| lex.kind(j) == K::EQ) {
            tokens.next().ok_or_else(bad)?;
            let j = tokens.next().filter(|&j| lex.kind(j) == K::STRING && lex.error(j).is_none())
                .ok_or_else(bad)?;
            value = Some(lex.text(j));
        }
        if matches!(key, "feature" | "implied_by") {
            let name = value.and_then(|v| v.strip_prefix('"')).and_then(|v| v.strip_suffix('"'))
                .filter(|s| !s.contains(['\\', '\r'])).ok_or_else(bad)?;
            let stored: &'n str = bump.alloc_str(name);
            if key == "feature" { feature = Some(stored); } else { implied_by = Some(stored); }
        }
        match tokens.peek() {
            Some(&j) if lex.kind(j) == K::COMMA => { tokens.next().ok_or_else(bad)?; }
            Some(&j) if parens && lex.kind(j) == K::R_PAREN => {}
            None if !parens => {}
            Some(_) | None => return Err(bad()),
        }
    }
    let feature = feature.ok_or(Refused::Form { what: "missing const feature (E0546)", range })?;
    Ok(ConstUnstable { feature, implied_by })
}

pub struct ConstStability<'n> {
    pub stable: bool,
    pub unstable: Option<ConstUnstable<'n>>,
    pub allowed: Buffer<'n, Name>,
}

impl<'n> ConstStability<'n> {
    pub fn unmarked(alloc: Alloc<'n>) -> Self {
        Self { stable: false, unstable: None, allowed: Buffer::new_in(alloc) }
    }
}

/// Function and static declaration attributes.
pub struct ParsedFnMeta<'a, 'n> {
    pub stability: ConstStability<'n>,
    pub no_mangle: bool,
    pub internal_symbol: bool,
    pub thread_local: bool,
    pub extern_weak: bool,
    /// Active attribute after cfg_attr selection. Value macros resolve at
    /// the declaring item's site, not in the call site's namespace.
    pub symbol: Option<(&'a str, &'a str)>,
    pub is_intrinsic: bool,
    pub is_nounwind: bool,
    pub is_track_caller: bool,
    pub is_const: bool,
    pub fn_attrs: FnAttrs,
    pub type_attrs: TypeAttrs,
}

/// Decode linkage, storage and function flags in one walk of the active attributes.
pub fn parse_fn_meta<'a, 'n>(
    view: &ZirBodyView<'a>,
    flags: u32,
    scratch: Alloc<'_>,
    edition: parser::Edition,
    bump: blaze_own::Bump<'n>,
    parent: Option<ConstContainer<'n>>,
) -> Result<ParsedFnMeta<'a, 'n>, Refused> {
    let mut stability = ConstStability::unmarked(bump.alloc());
    let mut internal_symbol = false;
    let mut thread_local = false;
    let mut extern_weak = false;
    let mut no_mangle = false;
    let mut symbol = None;
    let mut is_intrinsic = false;
    let mut is_nounwind = false;
    let mut is_track_caller = false;
    let mut fn_attrs = FnAttrs::default();
    let mut type_attrs = TypeAttrs::default();
    if (flags & sig::CONST) != 0 || parent.is_some() {
        type_attrs.0 |= TypeAttrs::CONST_BODY;
    }
    if (flags & sig::PURE) != 0 {
        type_attrs.0 |= TypeAttrs::PURE;
    }

    for &node in view.rows(view.list(head::ATTRS))? {
        let attr = view.attr(node)?;
        let path = view.text_at(attr.path)?.trim();
        let args_text = view.text_at(attr.args)?;
        match path {
            "rustc_std_internal_symbol" => internal_symbol = true,
            "thread_local" => thread_local = true,
            "linkage" => {
                let mut name = Text::new_in(scratch);
                if attr.meta != blaze_zir::body::AttrMeta::KeyValue
                    || !blaze_expand::decode_str_literal(args_text.trim(), |ch| name.push(ch))
                {
                    return Err(Refused::Form { what: "invalid linkage", range: view.site(attr.args)? });
                }
                match name.as_str() {
                    "extern_weak" => extern_weak = true,
                    "external" => {}
                    _ => return Err(Refused::Form { what: "unsupported linkage", range: view.site(attr.args)? }),
                }
            }
            candidate if candidate.split_once("::").is_some_and(|(tool, mark)| {
                tool.trim() == "blaze" && mark.trim() == "pure"
            }) => type_attrs.0 |= TypeAttrs::PURE,
            "no_mangle" => no_mangle = true,
            "export_name" | "link_name" => {
                let rhs = args_text.trim().trim_start_matches('=').trim();
                symbol = Some((path, rhs));
            }
            "rustc_const_unstable" => {
                stability.unstable = Some(const_unstable(view, attr.args, edition, bump)?);
            }
            "rustc_const_stable" | "rustc_const_stable_indirect" | "rustc_intrinsic_const_stable_indirect" => {
                stability.stable = true;
            }
            "rustc_non_const_trait_method" => type_attrs.0 &= !TypeAttrs::CONST_BODY,
            "rustc_allow_const_fn_unstable" if attr.meta == blaze_zir::body::AttrMeta::Tokens => {
                let lex = parser::LexedStr::new(edition, args_text);
                for i in 0..lex.len() {
                    if lex.kind(i) == parser::SyntaxKind::IDENT && lex.error(i).is_none() {
                        let name = Name::of(lex.text(i));
                        if !stability.allowed.contains(&name) {
                            stability.allowed.push(name);
                        }
                    }
                }
            }
            "rustc_intrinsic" => {
                is_intrinsic = true;
                type_attrs.0 |= TypeAttrs::INTRINSIC;
            }
            "rustc_nounwind" => {
                is_nounwind = true;
                fn_attrs.0 |= FnAttrs::NOUNWIND;
            }
            "rustc_promotable" => type_attrs.0 |= TypeAttrs::PROMOTABLE,
            "rustc_comptime" => type_attrs.0 |= TypeAttrs::CONST_BODY,
            "rustc_do_not_const_check" => type_attrs.0 |= TypeAttrs::DO_NOT_CONST_CHECK,
            "track_caller" => is_track_caller = true,
            "cold" => fn_attrs.0 |= FnAttrs::COLD,
            "naked" => fn_attrs.0 |= FnAttrs::NAKED,
            "inline" => {
                let inner = args_text.trim().trim_start_matches('(').trim_end_matches(')').trim();
                let mode = match inner {
                    "always" => Inline::Always,
                    "never" => Inline::Never,
                    _ => Inline::Hint,
                };
                fn_attrs = fn_attrs.with_inline(mode);
            }
            "target_feature" => type_attrs.0 |= TypeAttrs::TARGET_FEATURE,
            _ => {}
        }
    }

    if type_attrs.is_const_body() && !stability.stable && stability.unstable.is_none() {
        stability.unstable = parent.and_then(|p| p.unstable);
    }
    Ok(ParsedFnMeta {
        stability,
        internal_symbol,
        thread_local,
        extern_weak,
        no_mangle,
        symbol,
        is_intrinsic,
        is_nounwind,
        is_track_caller,
        is_const: type_attrs.is_const_body(),
        fn_attrs,
        type_attrs,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnsupportedRepr(&'static str);

impl core::fmt::Display for UnsupportedRepr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "unsupported #[repr] attribute ({})", self.0)
    }
}

enum ReprPart {
    Rust,
    C,
    Transparent,
    Simd,
    Soa,
    Integer(IntRepr),
    Packed(u8),
    Align(u8),
    Wire(u16),
}

impl ReprPart {
    fn parse(part: &str) -> Result<Self, UnsupportedRepr> {
        if let Some((key, rest)) = part.split_once('(') {
            let arg = rest.strip_suffix(')').ok_or(UnsupportedRepr("missing closing parenthesis"))?.trim();
            let alignment = || {
                parse_int_literal(arg)
                    .filter(|n| n.is_power_of_two() && *n <= 1 << 29)
                    .and_then(|n| u8::try_from(n.trailing_zeros()).ok())
                    .ok_or(UnsupportedRepr("expected a power of two in 1..=2^29"))
            };
            return match key.trim() {
                "align" => Ok(Self::Align(alignment()?)),
                "packed" => Ok(Self::Packed(alignment()?)),
                "wire" => arg.strip_prefix('v')
                    .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                    .and_then(|s| s.parse::<u16>().ok())
                    .filter(|v| *v != 0)
                    .map(Self::Wire)
                    .ok_or(UnsupportedRepr("expected wire(vN) with N in 1..=65535")),
                _unknown => Err(UnsupportedRepr("unknown representation with arguments")),
            };
        }
        Ok(match part {
            "Rust" => Self::Rust,
            "C" => Self::C,
            "transparent" => Self::Transparent,
            "simd" => Self::Simd,
            "soa" => Self::Soa,
            "packed" => Self::Packed(0),
            "wire" => return Err(UnsupportedRepr("wire requires a version")),
            "" => return Err(UnsupportedRepr("empty representation")),
            name => match parse_prim(name) {
                Some(Prim::Int(i)) => Self::Integer(IntRepr::Signed(i)),
                Some(Prim::Uint(u)) => Self::Integer(IntRepr::Unsigned(u)),
                Some(Prim::Bool | Prim::Char | Prim::Str | Prim::Float(_)) | None => {
                    return Err(UnsupportedRepr("unknown representation"));
                }
            },
        })
    }
}

fn parse_repr(args: &str, repr: &mut ReprAttrs) -> Result<(), UnsupportedRepr> {
    let inner = args.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')'))
        .ok_or(UnsupportedRepr("expected a parenthesized list"))?.trim();
    // No argument accepts a nested list. A comma inside an argument leaves an
    // unclosed part, which ReprPart::parse rejects.
    for part in inner.strip_suffix(',').unwrap_or(inner).split(',') {
        match ReprPart::parse(part.trim())? {
            ReprPart::Rust => {}
            ReprPart::C => repr.c = true,
            ReprPart::Transparent => repr.transparent = true,
            ReprPart::Simd => repr.simd = true,
            ReprPart::Soa => repr.soa = true,
            ReprPart::Integer(int) => {
                if let Some(prev) = repr.int {
                    if prev != int {
                        return Err(UnsupportedRepr("conflicting integer representations"));
                    }
                }
                repr.int = Some(int);
            }
            ReprPart::Packed(log2) => {
                if repr.align.is_some() {
                    return Err(UnsupportedRepr("packed and align cannot be combined"));
                }
                repr.packed = Some(match repr.packed {
                    Some(prev) => if prev < log2 { prev } else { log2 },
                    None => log2,
                });
            }
            ReprPart::Align(log2) => {
                if repr.packed.is_some() {
                    return Err(UnsupportedRepr("packed and align cannot be combined"));
                }
                repr.align = Some(match repr.align {
                    Some(prev) => if prev > log2 { prev } else { log2 },
                    None => log2,
                });
            }
            ReprPart::Wire(version) => {
                if let Some(prev) = repr.wire_version {
                    if prev != version {
                        return Err(UnsupportedRepr("conflicting wire versions"));
                    }
                }
                repr.wire_version = Some(version);
            }
        }
    }
    Ok(())
}

/// Parses `#[repr(..)]`, `#[non_exhaustive]`, `#[fundamental]`, `#[lang = "unsafe_cell"]`, and
/// `#[rustc_layout_scalar_valid_range_*]` attributes on an ADT.
pub fn parse_adt_attrs(
    view: &ZirBodyView<'_>,
    is_enum: bool,
) -> Result<(ReprAttrs, ValidRange, TypeAttrs), UnsupportedRepr> {
    let mut repr = ReprAttrs::RUST;
    let mut valid = ValidRange::default();
    let mut attrs = TypeAttrs::default();

    if let Ok(rows) = view.rows(view.list(head::ATTRS)) {
        for &node in rows {
            let Ok(attr) = view.attr(node) else {
                continue;
            };
            let Ok(path) = view.text_at(attr.path) else {
                continue;
            };
            let args = view.text_at(attr.args).ok().unwrap_or("");
            match path {
                "repr" => parse_repr(args, &mut repr)?,
                "non_exhaustive" => attrs.0 |= TypeAttrs::NON_EXHAUSTIVE,
                "fundamental" => attrs.0 |= TypeAttrs::FUNDAMENTAL,
                "lang" => {
                    let rhs = args.trim().trim_start_matches('=').trim();
                    if matches!(strip_plain_string_quotes(rhs), Some("unsafe_cell" | "unsafe_pinned"))
                    {
                        repr.hide_niche = true;
                        attrs.0 |= TypeAttrs::INTERIOR_MUT;
                    }
                }
                "rustc_layout_scalar_valid_range_start" => {
                    let inner = args.trim().trim_start_matches('(').trim_end_matches(')').trim();
                    if let Some(v) = parse_int_literal(inner) {
                        valid.start = Some(v);
                        attrs.0 |= TypeAttrs::SCALAR_VALID_RANGE_RESTRICTED;
                        if v > 0 {
                            attrs.0 |= TypeAttrs::SCALAR_VALID_RANGE_NONZERO;
                        }
                    }
                }
                "rustc_layout_scalar_valid_range_end" => {
                    let inner = args.trim().trim_start_matches('(').trim_end_matches(')').trim();
                    if let Some(v) = parse_int_literal(inner) {
                        valid.end = Some(v);
                        attrs.0 |= TypeAttrs::SCALAR_VALID_RANGE_RESTRICTED;
                    }
                }
                _ => {}
            }
        }
    }

    Ok((repr, valid, repr_type_attrs(repr, attrs, is_enum)))
}

fn repr_type_attrs(repr: ReprAttrs, mut attrs: TypeAttrs, is_enum: bool) -> TypeAttrs {
    if repr.c {
        attrs.0 |= TypeAttrs::REPR_C;
    }
    if repr.transparent {
        attrs.0 |= TypeAttrs::REPR_TRANSPARENT;
    }
    if repr.simd {
        attrs.0 |= TypeAttrs::SIMD;
    }
    if repr.soa {
        attrs.0 |= TypeAttrs::SOA;
    }
    if repr.wire_version.is_some() {
        attrs.0 |= TypeAttrs::WIRE;
    }
    if is_enum {
        let discr = match repr.int {
            Some(IntRepr::Signed(i)) => DiscrRepr::Int(i),
            Some(IntRepr::Unsigned(u)) => DiscrRepr::Uint(u),
            None => DiscrRepr::Int(IntTy::Isize),
        };
        attrs = attrs.with_discr(discr);
    }

    attrs.with_repr_align_log2(repr.align).with_repr_packed_log2(repr.packed)
}

#[cfg(test)]
#[test]
fn repr_layout_and_type_attrs_agree() {
    let parse = |args, is_enum| {
        let mut repr = ReprAttrs::RUST;
        crate::must_ok(parse_repr(args, &mut repr), "supported repr");
        (repr, repr_type_attrs(repr, TypeAttrs::default(), is_enum))
    };
    for (args, version) in [("(wire(v1),)", 1), ("(wire(v65535))", 65535)] {
        let (repr, attrs) = parse(args, false);
        assert_eq!(repr.wire_version, Some(version));
        assert_ne!(attrs.0 & TypeAttrs::WIRE, 0);
    }
    let (repr, attrs) = parse("(wire ( v42 ), align ( 16 ))", false);
    assert_eq!(repr.wire_version, Some(42));
    assert_ne!(attrs.0 & TypeAttrs::WIRE, 0);
    assert_eq!(repr.align, Some(4));
    assert_eq!(attrs.repr_min_align(), 16);
    for args in ["(align(0x10))", "(align(1_6))"] {
        let (repr, attrs) = parse(args, false);
        assert_eq!(repr.align, Some(4));
        assert_eq!(attrs.repr_min_align(), 16);
    }
    let (repr, attrs) = parse("(Rust, packed)", false);
    assert_eq!(repr, ReprAttrs { packed: Some(0), ..ReprAttrs::RUST });
    assert_ne!(attrs.0 & TypeAttrs::PACKED, 0);
    assert_eq!(attrs.repr_packed_max_align(), Some(1));
    let (repr, attrs) = parse("(C, packed(4))", false);
    assert!(repr.c && repr.packed == Some(2));
    let flags = TypeAttrs::REPR_C | TypeAttrs::PACKED;
    assert_eq!(attrs.0 & flags, flags);
    assert_eq!(attrs.repr_packed_max_align(), Some(4));
    let (repr, attrs) = parse("(soa)", false);
    assert!(repr.soa && attrs.0 & TypeAttrs::SOA != 0);
    let (repr, attrs) = parse("(transparent)", false);
    assert!(repr.transparent && attrs.0 & TypeAttrs::REPR_TRANSPARENT != 0);
    let (repr, attrs) = parse("(simd)", false);
    assert!(repr.simd && attrs.0 & TypeAttrs::SIMD != 0);
    let (repr, attrs) = parse("(align(16), align(4))", false);
    assert_eq!(repr.align, Some(4));
    assert_eq!(attrs.repr_min_align(), 16);
    let (repr, attrs) = parse("(packed(4), packed(2))", false);
    assert_eq!(repr.packed, Some(1));
    assert_eq!(attrs.repr_packed_max_align(), Some(2));
    let (repr, attrs) = parse("(u16)", true);
    assert_eq!(repr.int, Some(IntRepr::Unsigned(UintTy::U16)));
    assert_eq!(attrs.discr(), DiscrRepr::Uint(UintTy::U16));
}

#[cfg(test)]
#[test]
fn malformed_repr_is_refused() {
    for args in [
        "", "C", "()", "(,)", "(,C)", "(C,,)", "(C, ,packed)", "(bogus)", "(C,bogus)",
        "(wire)", "(wire(v0))", "(wire(42))", "(wire(v+2))", "(wire(v65536))",
        "(wire(v1),wire(v2))", "(u8, u16)", "(packed, align(8))", "(align(8), packed(2))",
        "(align(3))", "(packed(0))", "(align(1073741824))",
        "(align(4,8))", "(packed(4)", "(align(16)))", "(C)(packed)", "(wire(v1)junk)",
    ] {
        let mut repr = ReprAttrs::RUST;
        assert!(parse_repr(args, &mut repr).is_err(), "accepted {args}");
    }
    let mut repr = ReprAttrs::RUST;
    crate::must_ok(parse_repr("(wire(v1))", &mut repr), "first version");
    assert!(parse_repr("(wire(v2))", &mut repr).is_err());
}

/// The target bit pattern of an integer limit, including pointer-sized integers.
fn integer_limit(prim: Prim, name: &str, pointer_bits: u32) -> Option<u128> {
    let ptr = u8::try_from(pointer_bits).ok()?;
    let (bits, signed) = match prim {
        Prim::Int(i) => (i.bit_width(ptr), true),
        Prim::Uint(u) => (u.bit_width(ptr), false),
        _ => return None,
    };
    if bits == 0 || bits > 128 {
        return None;
    }
    let high = 1u128 << (bits - 1);
    match (signed, name) {
        (false, "MIN") => Some(0),
        (false, "MAX") => Some(high | (high - 1)),
        (true, "MIN") => Some(high),
        (true, "MAX") => Some(high - 1),
        _ => None,
    }
}

/// Parses a Rust primitive type name.
pub fn parse_prim(name: &str) -> Option<Prim> {
    Some(match name {
        "bool" => Prim::Bool,
        "char" => Prim::Char,
        "str" => Prim::Str,
        "i8" => Prim::Int(IntTy::I8),
        "i16" => Prim::Int(IntTy::I16),
        "i32" => Prim::Int(IntTy::I32),
        "i64" => Prim::Int(IntTy::I64),
        "i128" => Prim::Int(IntTy::I128),
        "isize" => Prim::Int(IntTy::Isize),
        "u8" => Prim::Uint(UintTy::U8),
        "u16" => Prim::Uint(UintTy::U16),
        "u32" => Prim::Uint(UintTy::U32),
        "u64" => Prim::Uint(UintTy::U64),
        "u128" => Prim::Uint(UintTy::U128),
        "usize" => Prim::Uint(UintTy::Usize),
        "f16" => Prim::Float(FloatTy::F16),
        "f32" => Prim::Float(FloatTy::F32),
        "f64" => Prim::Float(FloatTy::F64),
        "f128" => Prim::Float(FloatTy::F128),
        _ => return None,
    })
}

/// Maps a `Prim` to its portable `PNode`.
pub fn pnode_of_prim(prim: Prim) -> PNode {
    match prim {
        Prim::Bool => PNode::Bool,
        Prim::Char => PNode::Char,
        Prim::Str => PNode::Str,
        Prim::Int(i) => PNode::Int(i),
        Prim::Uint(u) => PNode::Uint(u),
        Prim::Float(f) => PNode::Float(f),
    }
}

/// AIR's integer operand hook also supplies the bits of character and byte literals.
pub(crate) fn parse_scalar_literal(raw: &str) -> Option<u128> {
    let text = raw.trim();
    if let Some(rest) = text.strip_prefix("b'") {
        let byte = parser::unescape::unescape_byte(rest.strip_suffix('\'')?).ok()?;
        return Some(u128::from(byte));
    }
    if let Some(rest) = text.strip_prefix('\'') {
        let ch = parser::unescape::unescape_char(rest.strip_suffix('\'')?).ok()?;
        return Some(u128::from(u32::from(ch)));
    }
    parse_int_literal(text)
}

/// Parses a decimal, hex, octal, or binary integer literal (with optional underscores and suffix).
pub fn parse_int_literal(raw: &str) -> Option<u128> {
    integer_literal(raw).map(|(bits, _)| bits)
}

fn integer_literal(raw: &str) -> Option<(u128, Option<Prim>)> {
    let trimmed = raw.trim();
    let (radix, body) = if let Some(rest) =
        trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X"))
    {
        (16u32, rest)
    } else if let Some(rest) = trimmed.strip_prefix("0o").or_else(|| trimmed.strip_prefix("0O")) {
        (8u32, rest)
    } else if let Some(rest) = trimmed.strip_prefix("0b").or_else(|| trimmed.strip_prefix("0B")) {
        (2u32, rest)
    } else {
        (10u32, trimmed)
    };
    let mut acc: u128 = 0;
    let mut saw_digit = false;
    let mut suffix = None;
    for (offset, b) in body.bytes().enumerate() {
        // Raw const arguments can be identifiers such as `_1`.
        if b == b'_' && saw_digit {
            continue;
        }
        let digit = match b {
            b'0'..=b'9' => u32::from(b - b'0'),
            b'a'..=b'f' if radix == 16 => u32::from(b - b'a') + 10,
            b'A'..=b'F' if radix == 16 => u32::from(b - b'A') + 10,
            b'i' | b'u' => {
                suffix = parse_prim(body.get(offset..)?);
                if !matches!(suffix, Some(Prim::Int(_) | Prim::Uint(_))) {
                    return None;
                }
                break;
            }
            _ => return None,
        };
        if digit >= radix {
            return None;
        }
        saw_digit = true;
        acc = acc.checked_mul(u128::from(radix))?.checked_add(u128::from(digit))?;
    }
    saw_digit.then_some((acc, suffix))
}

/// Parse at the checked width, including unsuffixed literals inferred as f32.
pub(crate) fn parse_float_bits(raw: &str, ty: PNode, scratch: Alloc<'_>) -> Option<u128> {
    let trimmed = raw.trim();
    let (num, single) = match ty {
        PNode::Float(FloatTy::F32) => (trimmed.strip_suffix("f32").unwrap_or(trimmed), true),
        PNode::Float(FloatTy::F64) => (trimmed.strip_suffix("f64").unwrap_or(trimmed), false),
        PNode::Float(FloatTy::F16 | FloatTy::F128) | PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..)
        | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
        | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
        | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
        | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
        | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
        | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return None,
    };
    let mut digits = Text::new_in(scratch);
    let cleaned = if num.contains('_') {
        for ch in num.chars() {
            if ch != '_' {
                digits.push(ch);
            }
        }
        digits.as_str()
    } else {
        num
    };
    // Use the fast path for short f64 literals. Convert longer literals and
    // all f32 values directly so narrowing from f64 cannot round twice.
    if !single && cleaned.len() < 128 {
        return Some(u128::from(cleaned.parse::<f64>().ok()?.to_bits()));
    }
    let bits = with alloc = scratch { decimal_bits(cleaned.as_bytes(), single) }?;
    Some(u128::from(bits))
}

/// Digits are least significant first. The value is the integer they spell
/// times 10^(point - len). Halving is multiplication by five and a point shift.
fn scale_decimal(digits: &mut cap::Vec<u8>, point: &mut i64, halve: bool) using alloc: Alloc<'_> {
    let factor = if halve { 5u8 } else { 2u8 };
    if halve {
        *point -= 1;
    }
    let mut carry = 0u8;
    for d in digits.iter_mut() {
        let n = *d * factor + carry;
        *d = n % 10;
        carry = n / 10;
    }
    if carry != 0 {
        digits.push(carry);
        *point += 1;
    }
}

fn decimal_bits(text: &[u8], single: bool) -> Option<u64> using alloc: Alloc<'_> {
    let (fraction, max_exp) = if single { (23u32, 127i32) } else { (52u32, 1023i32) };
    let min_exp = 1 - max_exp;
    let infinity = u64::try_from(max_exp * 2 + 1).ok()? << fraction;
    let mut digits = LinearGuard::new(cap::Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut point = 0i64;
    let mut dot = false;
    let mut saw_digit = false;
    let mut sticky = false;
    let mut i = 0usize;
    while let Some(&b) = text.get(i) {
        i += 1;
        match b {
            b'.' if !dot => dot = true,
            b'0'..=b'9' => {
                saw_digit = true;
                if !dot {
                    point += 1;
                }
                if digits.is_empty() && b == b'0' {
                    point -= 1;
                } else if digits.len() < 800 {
                    // Even a fractional f64 midpoint needs at most 768 digits:
                    // removing its denominator gives at most (2^54 - 1) * 5^1075.
                    digits.push(b - b'0');
                } else if b != b'0' {
                    sticky = true;
                }
            }
            b'e' | b'E' => {
                let sign = *text.get(i)?;
                let negative = sign == b'-';
                if negative || sign == b'+' {
                    i += 1;
                }
                if i == text.len() {
                    return None;
                }
                let mut exponent = 0i64;
                while let Some(&b) = text.get(i) {
                    if !b.is_ascii_digit() {
                        return None;
                    }
                    // Body text offsets are u32. No larger exponent can cancel.
                    if exponent < (1i64 << 33) {
                        exponent = exponent * 10 + i64::from(b - b'0');
                    }
                    i += 1;
                }
                point += if negative { -exponent } else { exponent };
            }
            _ => return None,
        }
    }
    if !saw_digit {
        return None;
    }
    if digits.is_empty() || point < -323 {
        return Some(0);
    }
    if point > 309 {
        return Some(infinity);
    }
    digits.reverse();
    let mut exp = 0i32;
    while point > 1 || (point == 1 && *digits.last()? >= 2) {
        if exp == max_exp {
            return Some(infinity);
        }
        scale_decimal(&mut digits, &mut point, true);
        exp += 1;
    }
    while point < 1 && exp > min_exp {
        scale_decimal(&mut digits, &mut point, false);
        exp -= 1;
    }

    // Extract the implicit bit, fraction and one guard bit. At min_exp
    // the implicit bit can be zero, giving a subnormal without a second round.
    let mut bits = 0u64;
    for _ in 0..(fraction + 2) {
        bits <<= 1;
        if digits.is_empty() {
            continue;
        }
        if point == 1 {
            bits |= 1;
            let _ = digits.pop();
            point -= 1;
            while digits.last().copied() == Some(0) {
                let _ = digits.pop();
                point -= 1;
            }
        }
        scale_decimal(&mut digits, &mut point, false);
    }
    let mut significand = bits >> 1;
    if bits & 1 != 0 && (sticky || !digits.is_empty() || significand & 1 != 0) {
        significand += 1;
    }
    // Add the implicit bit into the exponent, including any rounding carry.
    let biased = u64::try_from(exp - min_exp).ok()?;
    Some((biased << fraction) + significand)
}

#[cfg(test)]
#[test]
fn checked_float_width_rounds_once() {
    let arena = blaze_own::HeapArena::new();
    let a = arena.alloc();
    let narrow = PNode::Float(FloatTy::F32);
    let wide = PNode::Float(FloatTy::F64);
    assert_eq!(parse_float_bits("1.5", narrow, a), Some(0x3fc00000));
    assert_eq!(parse_float_bits("1.5_f64", wide, a), Some(0x3ff8000000000000));
    assert_eq!(parse_float_bits("1.000000059604644775390625", narrow, a), Some(0x3f800000));
    assert_eq!(parse_float_bits("1.000000059604644775390626", narrow, a), Some(0x3f800001));
    assert_eq!(parse_float_bits("16777219.0", narrow, a), Some(0x4b800002));
    let mut above = Text::from_str_in("1.000000059604644775390625", a);
    for _ in 0..800 {
        above.push('0');
    }
    above.push('1');
    assert_eq!(parse_float_bits(above.as_str(), narrow, a), Some(0x3f800001));
    assert_eq!(parse_float_bits("1e-45_f32", narrow, a), Some(1));
    assert_eq!(parse_float_bits("1e-46", narrow, a), Some(0));
    assert_eq!(parse_float_bits("3.5e38", narrow, a), Some(0x7f800000));
    let mut long = Text::from_str_in("5", a);
    for _ in 0..130 {
        long.push('0');
    }
    long.push_str("e-454");
    assert_eq!(parse_float_bits(long.as_str(), wide, a), Some(1));
}

/// Strips outer double quotes from a plain string literal.
pub fn strip_plain_string_quotes(raw: &str) -> Option<&str> {
    raw.trim().strip_prefix('"')?.strip_suffix('"')
}

/// Maps every `blaze_typeck::LangItem` to its canonical `#[lang = ".."]` attribute name.
pub fn lang_item_attr_name(item: LangItem) -> Option<&'static str> {
    Some(match item {
        LangItem::Sized => "sized",
        LangItem::MetaSized => "meta_sized",
        LangItem::PointeeSized => "pointee_sized",
        LangItem::Copy => "copy",
        LangItem::Clone => "clone",
        LangItem::Send => "send",
        LangItem::Sync => "sync",
        LangItem::Unpin => "unpin",
        LangItem::Freeze => "freeze",
        LangItem::Drop => "drop",
        LangItem::Destruct => "destruct",
        LangItem::Deref => "deref",
        LangItem::DerefMut => "deref_mut",
        LangItem::Add => "add",
        LangItem::Sub => "sub",
        LangItem::Mul => "mul",
        LangItem::Div => "div",
        LangItem::Rem => "rem",
        LangItem::BitAnd => "bitand",
        LangItem::BitOr => "bitor",
        LangItem::BitXor => "bitxor",
        LangItem::Shl => "shl",
        LangItem::Shr => "shr",
        LangItem::AddAssign => "add_assign",
        LangItem::SubAssign => "sub_assign",
        LangItem::MulAssign => "mul_assign",
        LangItem::DivAssign => "div_assign",
        LangItem::RemAssign => "rem_assign",
        LangItem::BitAndAssign => "bitand_assign",
        LangItem::BitOrAssign => "bitor_assign",
        LangItem::BitXorAssign => "bitxor_assign",
        LangItem::ShlAssign => "shl_assign",
        LangItem::ShrAssign => "shr_assign",
        LangItem::Neg => "neg",
        LangItem::Not => "not",
        LangItem::PartialEq => "eq",
        LangItem::PartialOrd => "partial_ord",
        LangItem::Index => "index",
        LangItem::IndexMut => "index_mut",
        LangItem::FnOnce => "fn_once",
        LangItem::FnMut => "fn_mut",
        LangItem::Fn => "fn",
        LangItem::FnOnceOutput => "fn_once_output",
        LangItem::AsyncFn => "async_fn",
        LangItem::AsyncFnMut => "async_fn_mut",
        LangItem::AsyncFnOnce => "async_fn_once",
        LangItem::AsyncFnOnceOutput => "async_fn_once_output",
        LangItem::CallOnceFuture => "call_once_future",
        LangItem::CallRefFuture => "call_ref_future",
        LangItem::Tuple => "tuple_trait",
        LangItem::Unsize => "unsize",
        LangItem::CoerceUnsized => "coerce_unsized",
        LangItem::DispatchFromDyn => "dispatch_from_dyn",
        LangItem::FnPtrTrait => "fn_ptr_trait",
        LangItem::Pointee => "pointee_trait",
        LangItem::Metadata => "metadata_type",
        LangItem::DynMetadata => "dyn_metadata",
        LangItem::DiscriminantKind => "discriminant_kind",
        LangItem::Discriminant => "discriminant_type",
        LangItem::PhantomData => "phantom_data",
        LangItem::OwnedBox => "owned_box",
        LangItem::CStr => "CStr",
        LangItem::ManuallyDrop => "manually_drop",
        LangItem::Future => "future_trait",
        LangItem::IntoFuture => return None,
        LangItem::FutureOutput => "future_output",
        LangItem::FormatArguments => "format_arguments",
        LangItem::FmtDisplay => return None,
        LangItem::FmtDebug => "blaze_debug",
        LangItem::FmtLowerHex => return None,
        LangItem::FmtUpperHex => return None,
        LangItem::FmtOctal => return None,
        LangItem::FmtBinary => return None,
        LangItem::FmtLowerExp => return None,
        LangItem::FmtUpperExp => return None,
        LangItem::FmtPointer => return None,
        LangItem::PanicBoundsCheck => "panic_bounds_check",
        LangItem::IntoIterIntoIter => "into_iter",
        LangItem::IteratorNext => "next",
        LangItem::OptionSome => "Some",
        LangItem::OptionNone => "None",
        LangItem::TryTraitBranch => "branch",
        LangItem::TryTraitFromResidual => "from_residual",
        LangItem::TryTraitFromOutput => "from_output",
        LangItem::ControlFlowContinue => "Continue",
        LangItem::ControlFlowBreak => "Break",
        LangItem::Range => "Range",
        LangItem::RangeFrom => "RangeFrom",
        LangItem::RangeTo => "RangeTo",
        LangItem::RangeFull => "RangeFull",
        LangItem::RangeInclusiveNew => "range_inclusive_new",
        LangItem::RangeToInclusive => "RangeToInclusive",
        LangItem::IntoFutureIntoFuture => "into_future",
        LangItem::FuturePoll => "poll",
        LangItem::PinNewUnchecked => "new_unchecked",
        LangItem::GetContext => "get_context",
        LangItem::PollReady => "Ready",
        LangItem::PollPending => "Pending",
        // Pinned core gives the method the lowercase name and the trait the uppercase one.
        LangItem::From => "From",
        LangItem::Enum => "blaze_enum",
        LangItem::UnitEnum => "blaze_unit_enum",
        LangItem::TryAsDyn => "try_as_dyn",
        LangItem::VaList => "va_list",
        LangItem::Request => "blaze_request",
        LangItem::GpuUniform => "blaze_gpu_uniform",
        LangItem::GpuSubgroupUniform => "blaze_gpu_subgroup_uniform",
        LangItem::GpuVarying => "blaze_gpu_varying",
        LangItem::Soa => "blaze_soa",
        LangItem::DropWith => "blaze_drop_with",
        LangItem::Provide => "blaze_provide",
        LangItem::MemForget => return None,
        LangItem::Eq => "blaze_eq",
        LangItem::Hash => "blaze_hash",
    })
}

/// Core-path-backed lang items (items marked by `#[rustc_diagnostic_item]` or path in `core`
/// rather than `#[lang = ".."]`).
pub const CORE_LANG_PATHS: &[(LangItem, &[&str])] = &[
    (LangItem::Send, &["marker", "Send"]),
    (LangItem::IntoFuture, &["future", "IntoFuture"]),
    (LangItem::FmtDisplay, &["fmt", "Display"]),
    (LangItem::FmtDebug, &["fmt", "Debug"]),
    (LangItem::FmtLowerHex, &["fmt", "LowerHex"]),
    (LangItem::FmtUpperHex, &["fmt", "UpperHex"]),
    (LangItem::FmtOctal, &["fmt", "Octal"]),
    (LangItem::FmtBinary, &["fmt", "Binary"]),
    (LangItem::FmtLowerExp, &["fmt", "LowerExp"]),
    (LangItem::FmtUpperExp, &["fmt", "UpperExp"]),
    (LangItem::FmtPointer, &["fmt", "Pointer"]),
    (LangItem::From, &["convert", "From"]),
    (LangItem::Eq, &["cmp", "Eq"]),
    (LangItem::Hash, &["hash", "Hash"]),
    (LangItem::MemForget, &["mem", "forget"]),
];
