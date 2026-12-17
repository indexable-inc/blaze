//! Keep the fixture's erased type table and supply the region columns that accompany real heads.

use blaze_own::testing::{TestHeap, heap};

use super::clauses;
use crate::fixture::Fx;
use crate::ids::{ItemKey, LangItem, List, Mutbl, Name, PathIdx, ScopeId};
use crate::portable::{PNode, PTy, PTys, PortableTys};
use crate::region_facts::{ColView, HeadRegionRead};
use crate::regions::{Arity, Count, Region, RegionCol};
use crate::world::{
    Adt, AssocItem, AssocParent, ClosureFacts, ConstHolds, ConstParams, Def, Fetch, FnSig, Hidden,
    ImplHeader, Predicates, Seal, Shape, TraitDef, TypeAttrs, World,
};

struct NoLifetimeArgs;

impl Arity for NoLifetimeArgs {
    fn adt_lifetimes(&self, _: ItemKey) -> Count { Count::Known(0) }
    fn trait_lifetimes(&self, _: ItemKey) -> Count { Count::Known(0) }
    fn opaque_captures(&self, _: ItemKey) -> Count { Count::NotKnown }
    fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Count { Count::NotKnown }
}

enum Head {
    From(RegionCol<TestHeap>, RegionCol<TestHeap>),
    Blanket(u32, RegionCol<TestHeap>),
}

impl HeadRegionRead for Head {
    fn arity(&self) -> &dyn Arity { &NoLifetimeArgs }

    fn impl_header(&self) -> Option<(ColView<'_>, Option<ColView<'_>>)> {
        match self {
            Head::From(ty, tr) => Some((ColView::of(ty), Some(ColView::of(tr)))),
            Head::Blanket(..) => None,
        }
    }

    fn clause_count(&self) -> usize { usize::from(matches!(self, Head::Blanket(..))) }

    fn clause(&self, idx: usize) -> Option<(u32, u32, ColView<'_>)> {
        match self {
            Head::Blanket(binders, col) if idx == 0 => Some((0, *binders, ColView::of(col))),
            Head::Blanket(..) | Head::From(..) => None,
        }
    }
}

struct WithRegions<const N: usize> {
    fx: Fx,
    heads: [(ItemKey, Head); N],
}

impl<const N: usize> World for WithRegions<N> {
    fn predicates(&self, seal: Seal, item: ItemKey) -> Fetch<Predicates<'_>> {
        let mut predicates = self.fx.predicates(seal, item)?;
        let row = self.heads.iter().find(|(key, h)| *key == item && matches!(h, Head::Blanket(..)));
        if let Some((_, head)) = row {
            predicates.regions = Some(head);
        }
        Ok(predicates)
    }

    fn impl_header(&self, seal: Seal, item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
        let Some(mut header) = self.fx.impl_header(seal, item)? else { return Ok(None) };
        let row = self.heads.iter().find(|(key, h)| *key == item && matches!(h, Head::From(..)));
        if let Some((_, head)) = row {
            header.regions = Some(head);
        }
        Ok(Some(header))
    }

    fn fn_sig(&self, seal: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
        World::fn_sig(&self.fx, seal, item)
    }

    fn adt(&self, seal: Seal, item: ItemKey) -> Fetch<Option<Adt<'_>>> {
        World::adt(&self.fx, seal, item)
    }

    fn impls_of(&self, seal: Seal, tr: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
        World::impls_of(&self.fx, seal, tr, shape)
    }

    fn inherent(&self, seal: Seal, shape: Shape, name: Name) -> Fetch<&[AssocItem]> {
        World::inherent(&self.fx, seal, shape, name)
    }

    fn assoc_item(&self, seal: Seal, container: ItemKey, name: Name) -> Fetch<Option<AssocItem>> {
        World::assoc_item(&self.fx, seal, container, name)
    }

    fn traits_in_scope(&self, seal: Seal, scope: ScopeId) -> Fetch<&[ItemKey]> {
        World::traits_in_scope(&self.fx, seal, scope)
    }

    fn resolve_path(&self, seal: Seal, scope: ScopeId, path: PathIdx, segments: &[Name]) -> Fetch<crate::path_miss::PathAnswer> {
        World::resolve_path(&self.fx, seal, scope, path, segments)
    }

    fn lang_item(&self, seal: Seal, item: LangItem) -> Fetch<Option<ItemKey>> {
        World::lang_item(&self.fx, seal, item)
    }

    fn lang_path(&self, seal: Seal, item: LangItem) -> Fetch<Option<Def>> {
        World::lang_path(&self.fx, seal, item)
    }

    fn const_value(&self, seal: Seal, item: ItemKey) -> Fetch<Option<u64>> {
        World::const_value(&self.fx, seal, item)
    }

    fn opaque_hidden(&self, seal: Seal, item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
        World::opaque_hidden(&self.fx, seal, item)
    }

    fn closure(&self, seal: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<ClosureFacts<'_>>> {
        World::closure(&self.fx, seal, owner, ordinal)
    }

    fn attrs(&self, seal: Seal, item: ItemKey) -> Fetch<TypeAttrs> {
        World::attrs(&self.fx, seal, item)
    }

    fn trait_def(&self, seal: Seal, tr: ItemKey) -> Fetch<Option<TraitDef<'_>>> {
        World::trait_def(&self.fx, seal, tr)
    }

    fn assoc_parent(&self, seal: Seal, item: ItemKey) -> Fetch<Option<AssocParent>> {
        World::assoc_parent(&self.fx, seal, item)
    }

    fn const_holds(&self, seal: Seal, cond: ItemKey, args: &[PTy], types: PTys<'_>) -> Fetch<ConstHolds> {
        World::const_holds(&self.fx, seal, cond, args, types)
    }

    fn const_params(&self, seal: Seal, item: ItemKey) -> Fetch<ConstParams<'_>> {
        World::const_params(&self.fx, seal, item)
    }
}

fn conversion_bounds(fx: &mut Fx, from: ItemKey, param: PTy, text: PTy) -> (Head, Head) {
    let args = fx.list(&[param, text]);
    let tr = fx.ty(PNode::ExTrait(from, args));
    let requirement = |binders, slots: &[Region]| {
        Head::Blanket(binders, RegionCol::lay(&fx.t.view(), tr, &NoLifetimeArgs, slots, TestHeap).expect("one reference"))
    };
    (requirement(1, &[Region::Late { binder: 0, var: 0 }]), requirement(0, &[Region::Static]))
}

#[test]
fn only_the_higher_ranked_conversion_implies_the_other_bound() {
    let mut fx = Fx::new();
    let from = fx.tr("From", 2, clauses(&[]), &[]);
    let parse = fx.tr("Parse", 1, clauses(&[]), &[]);
    let str_ty = fx.ty(PNode::Str);
    let text = fx.r(Mutbl::Not, str_ty);
    let param = fx.param(0);
    let bound = fx.bound(from, &[param, text]);
    let a = fx.imp("impl<T: From<&'static str>> Parse for T", 1, param, Some((parse, &[])), &[], clauses(&[bound]));
    let b = fx.imp("impl<T: for<'s> From<&'s str>> Parse for T", 1, param, Some((parse, &[])), &[], clauses(&[bound]));
    let (ranked, static_only) = conversion_bounds(&mut fx, from, param, text);
    fx.finish();
    let world = WithRegions { fx, heads: [(a, static_only), (b, ranked)] };
    let alloc = heap().alloc();
    let mut reads = crate::world::Reads::new_in(&world, alloc);
    let mut cx = crate::infer::InferCtx::post_analysis_in(alloc);
    assert_eq!(crate::specialize::specializes(&mut cx, &mut reads, a, b, parse), Ok(false));
    assert_eq!(crate::specialize::specializes(&mut cx, &mut reads, b, a, parse), Ok(true));
}

#[test]
fn ground_selection_requires_conversion_for_every_lifetime() {
    let mut fx = Fx::new();
    let from = fx.tr("From", 2, clauses(&[]), &[]);
    let parse = fx.tr("Parse", 1, clauses(&[]), &[]);
    let bytes = fx.strukt("Bytes", 0, &[]);
    let owned = fx.strukt("Owned", 0, &[]);
    let str_ty = fx.ty(PNode::Str);
    let text = fx.r(Mutbl::Not, str_ty);
    let param = fx.param(0);
    let bound = fx.bound(from, &[param, text]);
    let blanket = fx.imp("impl<T: for<'s> From<&'s str>> Parse for T", 1, param, Some((parse, &[])), &[], clauses(&[bound]));

    let mut conversion = |label: &str, key: ItemKey, region: Region| {
        let ty = Fx::adt(&mut fx, key, &[]);
        let imp = fx.imp(label, 0, ty, Some((from, &[text])), &[], clauses(&[]));
        let args = fx.list(&[ty, text]);
        let tr = fx.ty(PNode::ExTrait(from, args));
        let table = fx.t.view();
        let self_col = RegionCol::lay(&table, ty, &NoLifetimeArgs, &[], TestHeap).expect("unit struct");
        let trait_col = RegionCol::lay(&table, tr, &NoLifetimeArgs, &[region], TestHeap).expect("one reference");
        (imp, Head::From(self_col, trait_col))
    };
    let bytes_impl = conversion("impl From<&'static str> for Bytes", bytes, Region::Static);
    let owned_impl = conversion("impl<'a> From<&'a str> for Owned", owned, Region::Param(0));
    let (ranked, static_only) = conversion_bounds(&mut fx, from, param, text);
    // A column for bare T lacks the trait reference's argument slots.
    let short = Head::Blanket(1, RegionCol::lay(&fx.t.view(), param, &NoLifetimeArgs, &[], TestHeap).expect("bare T"));
    fx.finish();
    let mut world = WithRegions { fx, heads: [(blanket, ranked), bytes_impl, owned_impl] };
    let alloc = heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    for (key, expected) in [(bytes, None), (owned, Some(blanket))] {
        let ty = ground.intern(PNode::Adt(key, List::EMPTY)).expect("ground type");
        let selected = crate::instance::select_impl(&world, parse, &[ty], &mut ground, alloc).expect("decided");
        assert_eq!(selected.map(|(imp, _)| imp), expected);
    }
    let ty = ground.intern(PNode::Adt(bytes, List::EMPTY)).expect("Bytes");
    world.heads[0] = (blanket, static_only);
    let selected = crate::instance::select_impl(&world, parse, &[ty], &mut ground, alloc).expect("decided");
    assert_eq!(selected.map(|(imp, _)| imp), Some(blanket));

    world.heads[0] = (blanket, short);
    assert!(matches!(
        crate::instance::select_impl(&world, parse, &[ty], &mut ground, alloc),
        Err(crate::instance::ResolveError::Check(crate::error::CheckError::Malformed(crate::error::Malformed::RegionColumn { .. })))
    ));
}
