//! The flow-lower fixtures' region facts (D148, flow.md "Lifetimes are produced once and carried
//! beside the types"): each head a test needs is DECLARED by hand, its lifetime parameters and
//! its region column as the head lowering lays them, never read from a text. One shared builder
//! ([`Decls`]) for every test file of the crate (NEVER COMPILED when written, 2026-11-19, lane
//! LT1 of wave-1119).
//!
//! THE NUMBERING (blaze-typeck regions.rs `Numbering`, blaze-ladder front2 heads.rs): `Param(i)`
//! is the container's lifetimes first, then the item's own in DECLARATION order, then one per
//! elided input lifetime. A column's slots are in its type's pre-order, list children in order,
//! each node counted by `region_arity`: a reference and a trait object one own slot, an ADT its
//! lifetime count, an opaque type its captures, a projection its alias lifetimes, a clause's
//! trait (`ExTrait`) the trait's, a fn pointer and every other node none. A fn's column is laid
//! over `fn(inputs..) -> output`, whose root has no slot: child `k` is input `k`, the last child
//! the output. A lifetime a fn-pointer TYPE binds (`f: fn(&S)`) is `Late { binder, var }`,
//! `binder` the binding node's index among the binders of the laid type in pre-order: the
//! signature's root fn pointer is binder 0, so a fn's first fn-pointer parameter binds binder 1
//! (heads.rs `a_fn_pointer_argument_binds_its_own_lifetimes`). Late-bound
//! ([`FnHead::late`]): an own lifetime the inputs use and no bound names, and every elided
//! input lifetime (heads.rs, the end of the signature's lowering).
//!
//! THE TABLE: a column holds `PTy`s, and the lowering reads them in the CHECKED record's table
//! (`Checked::types`, lib.rs `sig_declared`: `self.node(sig.regions().col.ty(), ..)`), a fresh
//! table the type check exports, never the world's (`Fx::t`). So a head is declared over the
//! world's types and laid after the type check ([`Decls::lay`]): each declared type is imported
//! into the record's table first (interned by structure, so the record's own `&S` and the
//! imported one are one `PTy`), and the column is laid over the import.
//!
//! [`run`] is the one runner: check the body, lay the heads into its record, lower it under the
//! test's facts with these regions ([`WithRegions`]), and check the flow.

use std::boxed::Box;
use std::format;
use std::string::String;
use std::vec;

use blaze_flow::record::check;
use blaze_own::Alloc;
use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::region_facts::{ClauseRegions, ClauseView, ColView, HeadRegions, Outlives, ParamsView, RegionFacts, RegionsUnread, SigRegions, UnreadWhy};
use blaze_typeck::regions::{Arity, Count, LifetimeParams, Region, RegionCol};
use blaze_typeck::{BodyView, Checked, ExprId, FnPtrHeader, InferCtx, ItemKey, List, Name, Needs, Outcome, PNode, PTy, PTys, PortableTys};

use crate::lower::{AdtFacts, CallBounds, CalleeFacts, Facts, FieldLead, FieldRegion, Plant, Refusal, Requirement, Shape, Ties, Variance};

/// The fixtures' allocator: the test heap.
pub(crate) fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// `'0`, `'1` of a head's numbering.
pub(crate) const P0: Region = Region::Param(0);
pub(crate) const P1: Region = Region::Param(1);

/// One fn's head as a test declares it: `lifetimes` parameters (container, own, elided, in that
/// order), which of them are late-bound, the declared `'long: 'short` among them, and the column
/// `slots` laid over `fn(inputs..) -> output` (types of the world's table).
#[derive(Clone, Copy, Debug)]
pub(crate) struct FnHead<'d> {
    pub(crate) lifetimes: u32,
    pub(crate) late: &'d [u32],
    pub(crate) outlives: &'d [(Region, Region)],
    pub(crate) inputs: &'d [PTy],
    pub(crate) output: PTy,
    pub(crate) slots: &'d [Region],
}

struct FnDecl {
    item: ItemKey,
    lifetimes: u32,
    late: vec::Vec<u32>,
    outlives: vec::Vec<Outlives>,
    inputs: vec::Vec<PTy>,
    output: PTy,
    slots: vec::Vec<Region>,
    written: Option<(PTy, vec::Vec<Region>)>,
}

/// The heads of one test, declared over the world's types; laid by [`Decls::lay`]. Also the
/// counts the one region counter reads ([`Arity`]): an ADT not declared has no lifetime (as
/// tests.rs `Plain`'s `AdtFacts::lifetimes`; a test whose `Facts::adt` says otherwise declares
/// it with [`Decls::adt`], the two must agree); an opaque type, a trait or an associated type
/// not declared is not known, and a column over it is refused by `RegionCol::lay` (the test
/// panics naming it).
#[derive(Default)]
pub(crate) struct Decls {
    fns: vec::Vec<FnDecl>,
    refused: vec::Vec<ItemKey>,
    adts: vec::Vec<(ItemKey, u32)>,
    opaques: vec::Vec<(ItemKey, u32)>,
    aliases: vec::Vec<(ItemKey, Name, u32)>,
    /// An opaque type's own head: `(opaque, lifetimes, nth, binders, ty, slots)`, one row per
    /// clause ([`Decls::opaque_clause`]).
    opaque_clauses: vec::Vec<(ItemKey, u32, u32, u32, PTy, vec::Vec<Region>)>,
}

fn region_outlives(pairs: &[(Region, Region)]) -> vec::Vec<Outlives> {
    pairs.iter().map(|&(long, short)| Outlives::Region { long, short }).collect()
}

impl Decls {
    pub(crate) fn new() -> Decls {
        Decls::default()
    }

    /// Fn `item`'s head.
    pub(crate) fn func(&mut self, item: ItemKey, head: FnHead<'_>) {
        self.fns.push(FnDecl {
            item,
            lifetimes: head.lifetimes,
            late: head.late.to_vec(),
            outlives: region_outlives(head.outlives),
            inputs: head.inputs.to_vec(),
            output: head.output,
            slots: head.slots.to_vec(),
            written: None,
        });
    }

    fn fn_mut(&mut self, item: ItemKey) -> &mut FnDecl {
        match self.fns.iter_mut().find(|f| f.item == item) {
            Some(f) => f,
            None => panic!("{item:?} has no declared head"),
        }
    }

    /// An async fn `item`'s WRITTEN return type `ty` and its column (the future's output).
    pub(crate) fn written_output(&mut self, item: ItemKey, ty: PTy, slots: &[Region]) {
        self.fn_mut(item).written = Some((ty, slots.to_vec()));
    }

    /// `item`'s head was refused (E0106 is one): its regions are `HeadRefused`.
    pub(crate) fn refuse(&mut self, item: ItemKey) {
        self.refused.push(item);
    }

    /// ADT `adt` declares `n` lifetimes.
    pub(crate) fn adt(&mut self, adt: ItemKey, n: u32) {
        self.adts.push((adt, n));
    }

    /// Opaque type `opaque` captures `n` lifetimes.
    pub(crate) fn opaque(&mut self, opaque: ItemKey, n: u32) {
        self.opaques.push((opaque, n));
    }

    /// Clause `nth` of opaque type `opaque`'s own head, as blaze-ladder heads.rs `opaque_filed`
    /// files it: in its fn's numbering (`lifetimes` the fn's count), its column `slots` over
    /// `ty` (the clause's `ExTrait` or `ExProj`, `Self` the opaque).
    pub(crate) fn opaque_clause(&mut self, opaque: ItemKey, lifetimes: u32, nth: u32, binders: u32, ty: PTy, slots: &[Region]) {
        self.opaque_clauses.push((opaque, lifetimes, nth, binders, ty, slots.to_vec()));
    }

    /// `<_ as trait_>::name` has `n` lifetimes (the trait's, then a GAT's own).
    pub(crate) fn alias(&mut self, trait_: ItemKey, name: &str, n: u32) {
        self.aliases.push((trait_, Name::of(name), n));
    }

    /// Every declared head laid into `into` (the checked record's table, `Checked::types`), its
    /// types imported from `from` (the world's, `Fx::t`). A column that does not fit its type is
    /// a broken fixture: it panics naming the item.
    pub(crate) fn lay(&self, from: PTys<'_>, into: &mut PortableTys<'_>) -> Regions {
        let a = alloc();
        let mut heads: vec::Vec<(ItemKey, &'static HeadRegions<Alloc<'static>>, &'static [ClauseView<'static>])> = vec::Vec::new();
        let params_of = move |item: ItemKey, count: u32, late: &[u32], outlives: &[Outlives]| {
            let mut params = LifetimeParams::new_in(count, a);
            for &i in late {
                params.set_late(i).unwrap_or_else(|e| panic!("{item:?}'s late lifetime {i}: {e:?}"));
            }
            for o in outlives {
                if let Outlives::Region { long, short } = *o {
                    params.add_outlives(long, short).unwrap_or_else(|e| panic!("{item:?}'s outlives {o:?}: {e:?}"));
                }
            }
            params
        };
        for f in self.fns.iter() {
            let mut io: vec::Vec<PTy> = f.inputs.iter().map(|&t| import(from, t, into)).collect();
            io.push(import(from, f.output, into));
            let io = into.intern_list(&io).unwrap_or_else(|e| panic!("{:?}'s inputs: {e:?}", f.item));
            let root = into.intern(PNode::FnPtr(io, FnPtrHeader::RUST)).unwrap_or_else(|e| panic!("{:?}'s signature: {e:?}", f.item));
            let mut head = HeadRegions::new_in(params_of(f.item, f.lifetimes, &f.late, &f.outlives), a);
            head.outlives.extend_from_slice(&f.outlives);
            head.sig = Some(self.col(into, root, &f.slots, f.item));
            if let Some((ty, slots)) = &f.written {
                let t = import(from, *ty, into);
                head.written_output = Some(self.col(into, t, slots, f.item));
            }
            heads.push(leak(f.item, head));
        }
        // An opaque type with a declared clause: one head per opaque, in its fn's
        // numbering.
        let mut opaques: vec::Vec<(ItemKey, u32)> = vec::Vec::new();
        let declared = self.opaque_clauses.iter().map(|r| (r.0, r.1));
        for (opaque, lifetimes) in declared {
            if !opaques.iter().any(|r| r.0 == opaque) {
                opaques.push((opaque, lifetimes));
            }
        }
        for (opaque, lifetimes) in opaques {
            let mut head = HeadRegions::new_in(params_of(opaque, lifetimes, &[], &[]), a);
            for (_, _, nth, binders, ty, slots) in self.opaque_clauses.iter().filter(|r| r.0 == opaque) {
                let t = import(from, *ty, into);
                head.clauses.push(ClauseRegions { nth: *nth, binders: *binders, col: self.col(into, t, slots, opaque) });
            }
            heads.push(leak(opaque, head));
        }
        for &(opaque, captures) in self.opaques.iter() {
            if !self.refused.contains(&opaque) && !heads.iter().any(|r| r.0 == opaque) {
                let head = HeadRegions::new_in(params_of(opaque, captures, &[], &[]), a);
                heads.push(leak(opaque, head));
            }
        }
        Regions { heads, refused: self.refused.clone(), opaques: self.opaques.clone(), aliases: self.aliases.clone() }
    }

    fn col(&self, into: &PortableTys<'_>, ty: PTy, slots: &[Region], item: ItemKey) -> RegionCol<Alloc<'static>> {
        RegionCol::lay(into.view(), ty, self, slots, alloc()).unwrap_or_else(|e| panic!("{item:?}'s column {slots:?} does not fit its type: {e:?}"))
    }
}

impl Arity for Decls {
    fn adt_lifetimes(&self, adt: ItemKey) -> Count {
        Count::Known(self.adts.iter().find(|r| r.0 == adt).map_or(0, |r| r.1))
    }
    fn opaque_captures(&self, opaque: ItemKey) -> Count {
        self.opaques.iter().find(|r| r.0 == opaque).map_or(Count::NotKnown, |r| Count::Known(r.1))
    }
    fn alias_lifetimes(&self, trait_: ItemKey, name: Name) -> Count {
        self.aliases.iter().find(|r| r.0 == trait_ && r.1 == name).map_or(Count::NotKnown, |r| Count::Known(r.2))
    }
    fn trait_lifetimes(&self, _: ItemKey) -> Count {
        Count::NotKnown
    }
}

/// A laid head kept for the rest of the test process: its clause views borrow its columns, so
/// both live as long as the views handed out (`RegionFacts::clauses` returns a slice of views).
fn leak(item: ItemKey, head: HeadRegions<Alloc<'static>>) -> (ItemKey, &'static HeadRegions<Alloc<'static>>, &'static [ClauseView<'static>]) {
    let head: &'static HeadRegions<Alloc<'static>> = Box::leak(Box::new(head));
    let views: vec::Vec<ClauseView<'static>> = head.clauses.iter().map(|c| ClauseView::of_in(c, &head.outlives)).collect();
    (item, head, Box::leak(views.into_boxed_slice()))
}

/// `t` of the table `from`, interned in `into` node by node (children first, as a table holds
/// them): the same type in the other table.
fn import(from: PTys<'_>, t: PTy, into: &mut PortableTys<'_>) -> PTy {
    let node = from.node(t).unwrap_or_else(|e| panic!("{t:?} is no type of the world's table: {e:?}"));
    let n = match node {
        PNode::Bool
        | PNode::Char
        | PNode::Int(_)
        | PNode::Uint(_)
        | PNode::Float(_)
        | PNode::Str
        | PNode::Never
        | PNode::Param(_)
        | PNode::Infer
        | PNode::Error
        | PNode::ConstParam(_)
        | PNode::ExAuto(_)
        | PNode::Foreign(_) => node,
        PNode::Tuple(l) => PNode::Tuple(import_list(from, l, into)),
        PNode::Record(s, l) => PNode::Record(s, import_list(from, l, into)),
        PNode::Union(l) => PNode::Union(import_list(from, l, into)),
        PNode::Ref(m, c) => PNode::Ref(m, import(from, c, into)),
        PNode::OutRef(c) => PNode::OutRef(import(from, c, into)),
        PNode::Ptr(m, c) => PNode::Ptr(m, import(from, c, into)),
        PNode::Array(elem, len) => {
            let elem = import(from, elem, into);
            PNode::Array(elem, import(from, len, into))
        }
        PNode::Slice(c) => PNode::Slice(import(from, c, into)),
        PNode::Pat(base, ranges) => {
            let base = import(from, base, into);
            PNode::Pat(base, import_list(from, ranges, into))
        }
        PNode::Adt(k, l) => PNode::Adt(k, import_list(from, l, into)),
        PNode::FnDef(k, l) => PNode::FnDef(k, import_list(from, l, into)),
        PNode::FnPtr(l, h) => PNode::FnPtr(import_list(from, l, into), h),
        PNode::Closure { owner, ordinal, args } => PNode::Closure { owner, ordinal, args: import_list(from, args, into) },
        PNode::Future(e, output, interior) => {
            let output = import(from, output, into);
            PNode::Future(e, output, import(from, interior, into))
        }
        PNode::Coroutine { owner, ordinal, args } => PNode::Coroutine { owner, ordinal, args: import_list(from, args, into) },
        PNode::Alias { trait_, name, args } => PNode::Alias { trait_, name, args: import_list(from, args, into) },
        PNode::Opaque(k, l) => PNode::Opaque(k, import_list(from, l, into)),
        PNode::ConstValue { ty, bits } => PNode::ConstValue { ty: import(from, ty, into), bits },
        // The predicates as the world's table holds them: already in `dynamic`'s one form.
        PNode::Dynamic(l) => PNode::Dynamic(import_list(from, l, into)),
        PNode::ExTrait(k, l) => PNode::ExTrait(k, import_list(from, l, into)),
        PNode::ExProj { trait_, name, args, term } => {
            let args = import_list(from, args, into);
            PNode::ExProj { trait_, name, args, term: import(from, term, into) }
        }
    };
    into.intern(n).unwrap_or_else(|e| panic!("{n:?} was not interned: {e:?}"))
}

fn import_list(from: PTys<'_>, l: List, into: &mut PortableTys<'_>) -> List {
    let kids = from.list(l).unwrap_or_else(|e| panic!("{l:?} is no list of the world's table: {e:?}"));
    let kids: vec::Vec<PTy> = kids.iter().map(|&c| import(from, c, into)).collect();
    into.intern_list(&kids).unwrap_or_else(|e| panic!("{kids:?} was not interned: {e:?}"))
}

/// The laid heads of one test ([`Decls::lay`]): what `Facts::regions` answers under [`run`].
pub(crate) struct Regions {
    heads: vec::Vec<(ItemKey, &'static HeadRegions<Alloc<'static>>, &'static [ClauseView<'static>])>,
    refused: vec::Vec<ItemKey>,
    opaques: vec::Vec<(ItemKey, u32)>,
    /// The declared alias counts the one call rule reads, the same the columns were laid by.
    aliases: vec::Vec<(ItemKey, Name, u32)>,
}

impl Regions {
    fn head(&self, item: ItemKey) -> Result<(&HeadRegions<Alloc<'static>>, &[ClauseView<'static>]), RegionsUnread> {
        if self.refused.contains(&item) {
            return Err(RegionsUnread { item, why: UnreadWhy::HeadRefused });
        }
        match self.heads.iter().find(|r| r.0 == item) {
            Some(&(_, head, clauses)) => Ok((head, clauses)),
            None => Err(RegionsUnread { item, why: UnreadWhy::NoHead }),
        }
    }
}

impl RegionFacts for Regions {
    fn sig(&self, item: ItemKey) -> Result<SigRegions<'_>, RegionsUnread> {
        let (head, _) = self.head(item)?;
        head.sig_view().ok_or(RegionsUnread { item, why: UnreadWhy::NoHead })
    }
    fn clauses(&self, item: ItemKey) -> Result<&[ClauseView<'_>], RegionsUnread> {
        Ok(self.head(item)?.1)
    }
    fn outlives(&self, item: ItemKey) -> Result<&[Outlives], RegionsUnread> {
        Ok(&self.head(item)?.0.outlives)
    }
    fn field(&self, adt: ItemKey, _: u32, _: u32) -> Result<ColView<'_>, RegionsUnread> {
        self.head(adt)?;
        Err(RegionsUnread { item: adt, why: UnreadWhy::NoHead })
    }
    fn impl_header(&self, impl_: ItemKey) -> Result<(ColView<'_>, Option<ColView<'_>>), RegionsUnread> {
        self.head(impl_)?;
        Err(RegionsUnread { item: impl_, why: UnreadWhy::NoHead })
    }
    fn opaque_captures(&self, opaque: ItemKey) -> Result<u32, RegionsUnread> {
        self.opaques.iter().find(|r| r.0 == opaque).map(|r| r.1).ok_or(RegionsUnread { item: opaque, why: UnreadWhy::NoHead })
    }
    fn lifetime_params(&self, item: ItemKey) -> Result<ParamsView<'_>, RegionsUnread> {
        Ok(ParamsView::of(&self.head(item)?.0.params))
    }
    fn impl_assoc(&self, impl_: ItemKey, _: Name) -> Result<ColView<'_>, RegionsUnread> {
        self.head(impl_)?;
        Err(RegionsUnread { item: impl_, why: UnreadWhy::NoHead })
    }
}

/// A test's facts with the laid [`Regions`]: every fact the test's own answers, the regions
/// these. `Facts::sig` is not answered here: its one definition reads `regions`.
pub(crate) struct WithRegions<'f, F: Facts> {
    pub(crate) base: &'f F,
    pub(crate) regions: &'f Regions,
}

impl<F: Facts> Facts for WithRegions<'_, F> {
    // Every other fact not known here, written out: `Facts` has no default answer.
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> {
        None
    }
    fn adt(&self, adt: ItemKey) -> Option<AdtFacts> {
        self.base.adt(adt)
    }
    fn callee(&self, item: ItemKey) -> Option<CalleeFacts> {
        self.base.callee(item)
    }
    fn callee_param_view(&self, callee: ItemKey, param: u16) -> Option<blaze_typeck::FieldView> {
        self.base.callee_param_view(callee, param)
    }
    fn regions(&self) -> &dyn RegionFacts {
        self.regions
    }
    fn adt_variances(&self, adt: ItemKey) -> Option<&[Variance]> {
        self.base.adt_variances(adt)
    }
    fn fn_binders(&self) -> bool {
        self.base.fn_binders()
    }
    fn closure_bodies_checked(&self) -> bool {
        self.base.closure_bodies_checked()
    }
    fn closure_requirements(&self, closure: ExprId) -> &[Requirement] {
        self.base.closure_requirements(closure)
    }
    fn async_bodies_checked(&self) -> bool {
        self.base.async_bodies_checked()
    }
    fn const_block_bodies_checked(&self) -> bool {
        self.base.const_block_bodies_checked()
    }
    fn is_future(&self, ty: PTy) -> Option<bool> {
        self.base.is_future(ty)
    }
    fn shape(&self, item: ItemKey) -> Option<Shape<'_>> {
        self.base.shape(item)
    }
    fn object_trait_lifetimes(&self, trait_: ItemKey) -> Option<bool> {
        self.base.object_trait_lifetimes(trait_)
    }
    fn call_bounds(&self, item: ItemKey) -> Option<CallBounds<'_>> {
        self.base.call_bounds(item)
    }
    fn is_fn_trait(&self, trait_: ItemKey) -> bool {
        self.base.is_fn_trait(trait_)
    }
    fn is_future_trait(&self, trait_: ItemKey) -> bool {
        self.base.is_future_trait(trait_)
    }
    fn is_into_future_trait(&self, trait_: ItemKey) -> bool {
        self.base.is_into_future_trait(trait_)
    }
    fn is_try_as_dyn_trait(&self, trait_: ItemKey) -> bool {
        self.base.is_try_as_dyn_trait(trait_)
    }
    fn deref_impl(&self, adt: ItemKey) -> Option<ItemKey> {
        self.base.deref_impl(adt)
    }
    fn owner_trait_impl(&self, trait_: ItemKey) -> Option<crate::lower::OwnerTraitImpl> {
        self.base.owner_trait_impl(trait_)
    }
    fn is_zero_slot_builtin_assoc(&self, trait_: ItemKey, name: Name) -> bool {
        self.base.is_zero_slot_builtin_assoc(trait_, name)
    }
    fn drop_lifetimes(&self, adt: ItemKey) -> Option<&[bool]> {
        self.base.drop_lifetimes(adt)
    }
    fn alias_copy(&self, alias: PTy) -> bool {
        self.base.alias_copy(alias)
    }
    fn ties(&self, item: ItemKey) -> Option<Ties<'_>> {
        self.base.ties(item)
    }
    fn field(&self, adt: ItemKey, variant: u32, name: Name) -> Option<u32> {
        self.base.field(adt, variant, name)
    }
    fn field_param(&self, adt: ItemKey, variant: u32, field: u32) -> Option<u32> {
        self.base.field_param(adt, variant, field)
    }
    fn field_lead(&self, adt: ItemKey, variant: u32, field: u32) -> Option<FieldLead> {
        self.base.field_lead(adt, variant, field)
    }
    fn field_regions(&self, adt: ItemKey, variant: u32, field: u32) -> Option<&[FieldRegion]> {
        self.base.field_regions(adt, variant, field)
    }
    fn copy_args(&self, adt: ItemKey) -> Option<&[bool]> {
        self.base.copy_args(adt)
    }
    fn inst_is_copy(&self, ty: PTy) -> Option<crate::lower::InstCopy<'_>> {
        self.base.inst_is_copy(ty)
    }
    fn drop_args(&self, adt: ItemKey) -> Option<&[bool]> {
        self.base.drop_args(adt)
    }
    fn inst_needs_drop(&self, ty: PTy) -> Option<bool> {
        self.base.inst_needs_drop(ty)
    }
    fn drop_strict(&self, adt: ItemKey) -> Option<&[bool]> {
        self.base.drop_strict(adt)
    }
    fn is_auto_trait(&self, trait_: ItemKey) -> bool {
        self.base.is_auto_trait(trait_)
    }
    fn assoc_item(&self, trait_: ItemKey, name: Name) -> Option<ItemKey> {
        self.base.assoc_item(trait_, name)
    }
    fn rpitit_opaque(&self, opaque: ItemKey) -> Option<crate::lower::RpititOpaque> {
        self.base.rpitit_opaque(opaque)
    }
    fn impl_fn(&self, imp: ItemKey, fn_name: Name) -> Option<ItemKey> {
        self.base.impl_fn(imp, fn_name)
    }
    fn field_count(&self, adt: ItemKey, variant: u32) -> Option<u32> {
        self.base.field_count(adt, variant)
    }
    fn param_copy(&self, index: u32) -> bool {
        self.base.param_copy(index)
    }
    // Forwarded: a wrapper that answers a default here hides the base's answer (temp_scope_tests
    // `a_constant_initializers_temporary_is_static` set `constant_initializer` and the lowering
    // never saw it; blaze-ladder borrows_nested.rs forwards both for the same reason).
    fn constant_initializer(&self) -> bool {
        self.base.constant_initializer()
    }
    fn implied_bounds(&self) -> Option<(&[(u32, Region)], &[(Region, Region)])> {
        self.base.implied_bounds()
    }
    fn trait_lifetimes(&self, trait_: ItemKey) -> Option<u32> {
        match self.regions.traits.iter().find(|r| r.0 == trait_) {
            Some(r) => Some(r.1),
            None => self.base.trait_lifetimes(trait_),
        }
    }
    fn alias_lifetimes(&self, trait_: ItemKey, name: Name) -> Option<u32> {
        match self.regions.aliases.iter().find(|r| r.0 == trait_ && r.1 == name) {
            Some(r) => Some(r.2),
            None => self.base.alias_lifetimes(trait_, name),
        }
    }
    fn trait_relates_nothing(&self, trait_: ItemKey) -> bool {
        self.base.trait_relates_nothing(trait_)
    }
}

/// What one run gives a test: the findings, one line each (`move <kind> at <place> span
/// <lo>..<hi>`, `borrow <finding>`), the lowering's counts and the flow's text.
#[derive(Debug)]
pub(crate) struct Run {
    pub(crate) lines: vec::Vec<String>,
    pub(crate) stats: Stats,
    pub(crate) flow: String,
    pub(crate) coarse: Option<Refusal>,
}

/// `view` checked by the real type checker, which must find it clean.
pub(crate) fn checked(fx: &Fx, view: &BodyView<'_>) -> Checked<'static> {
    let a = alloc();
    let mut cx = InferCtx::new_in(a);
    match blaze_typeck::check(view, fx, &mut cx, &Needs::new_in(a), a) {
        Ok(Outcome::Done(c)) => {
            assert!(c.diags.is_empty(), "the fixture type-checks clean: {:?}", c.diags);
            c
        }
        Ok(Outcome::Need(n)) => panic!("the world missed {:?}", n.questions),
        Err(e) => panic!("{e:?}"),
    }
}

/// `view`, checked as `c`, lowered under `facts` with `decls` laid into `c`'s table, and its flow
/// checked; or the lowering's refusal.
pub(crate) fn lower<F: Facts>(fx: &Fx, view: &BodyView<'_>, c: &mut Checked<'static>, facts: &F, decls: &Decls, plant: Plant) -> Result<Run, Refusal> {
    let regions = decls.lay(fx.t.view(), &mut c.types);
    let with = WithRegions { base: facts, regions: &regions };
    let lowered = crate::lower::lower_planted(view, c, &with, plant, alloc())?;
    let mut flow = String::new();
    lowered.flow.print(&mut flow).expect("print");
    let rec = check(&lowered.flow, alloc()).expect("bounded");
    // STRICT RELATIONS REFUSE ONLY ON A FINDING (`Lowered::coarse`), as blaze-ladder's
    // borrows.rs applies it: a region finding (any borrow finding; a move reads no region)
    // under a stricter relation refuses the body by that relation's name.
    if let Some(coarse) = lowered.coarse
        && !rec.borrows.is_empty()
    {
        return Err(coarse);
    }
    let mut lines = vec::Vec::new();
    for m in rec.moves.iter() {
        lines.push(format!("move {:?} at {:?} span {}..{}", m.kind, m.at, m.span.lo, m.span.hi));
    }
    for f in rec.borrows.iter() {
        lines.push(format!("borrow {f:?}"));
    }
    Ok(Run { lines, stats: lowered.stats, flow, coarse: lowered.coarse })
}

/// `view` checked, lowered under `facts` and `decls`' heads, and its flow checked ([`lower`]).
pub(crate) fn run<F: Facts>(fx: &Fx, view: &BodyView<'_>, facts: &F, decls: &Decls, plant: Plant) -> Result<Run, Refusal> {
    let mut c = checked(fx, view);
    lower(fx, view, &mut c, facts, decls, plant)
}

/// The findings of `root`, the body of `owner`, under `facts` and `decls`' heads ([`run`]).
pub(crate) fn findings<F: Facts>(fx: &Fx, b: &Bb, owner: ItemKey, root: ExprId, facts: &F, decls: &Decls, plant: Plant) -> Result<vec::Vec<String>, Refusal> {
    run(fx, &b.view(owner, root), facts, decls, plant).map(|r| r.lines)
}

/// The fixture itself, each part with a planted control (rule 23).
mod checks {
    use blaze_typeck::Mutbl;

    use super::*;

    /// `fn pick<'a, 'b>(x: &'a S, y: &'b S) -> &'a S`: its column is laid in the CHECKED table
    /// and reads back as declared, the root's children over the record's own `&S`; its
    /// lifetimes as declared (both late). CONTROL: a column one slot short is refused by the
    /// lay (`RegionCol::lay`'s checked length), never laid.
    #[test]
    fn a_declared_head_is_laid_in_the_record_table() {
        let mut fx = Fx::new();
        let s = fx.strukt("S", 0, &[]);
        let st = fx.adt(s, &[]);
        let rs = fx.r(Mutbl::Not, st);
        let pick = fx.func("pick", 0, &[rs, rs], rs, vec::Vec::new());
        fx.finish();
        let mut decls = Decls::new();
        decls.func(pick, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rs, rs], output: rs, slots: &[P0, P1, P0] });
        let mut into = PortableTys::new_in(alloc());
        // A node of the record's own before the import: the two tables' numberings differ.
        let _ = into.intern(PNode::Bool);
        let regions = decls.lay(fx.t.view(), &mut into);
        let sig = regions.sig(pick).expect("laid");
        assert_eq!(sig.col.as_slice(), &[P0, P1, P0]);
        assert_eq!((sig.params.count(), sig.params.is_late(0).ok(), sig.params.is_late(1).ok()), (2, Some(true), Some(true)));
        let PNode::FnPtr(l, _) = into.view().node(sig.col.ty()).expect("in the record's table") else { panic!("not a signature") };
        let kids = into.view().list(l).expect("a list");
        assert!(matches!(into.view().node(kids[0]), Ok(PNode::Ref(Mutbl::Not, _))), "{kids:?}");
        // An item with no declared head: `NoHead`, never a guess.
        assert_eq!(regions.sig(s).map(|r| r.col.len()), Err(RegionsUnread { item: s, why: UnreadWhy::NoHead }));
        std::println!("a_declared_head_is_laid_in_the_record_table: {:?}", sig.col);
        let mut short = Decls::new();
        short.func(pick, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rs, rs], output: rs, slots: &[P0, P1] });
        let mut into = PortableTys::new_in(alloc());
        let control = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| short.lay(fx.t.view(), &mut into).heads.len()));
        assert!(control.is_err(), "CONTROL: a column one slot short was laid");
    }

    /// A refused head answers `HeadRefused`, an undeclared one `NoHead`. CONTROL: the same item
    /// declared and not refused answers its column.
    #[test]
    fn a_refused_head_is_refused_by_name() {
        let mut fx = Fx::new();
        let s = fx.strukt("S", 0, &[]);
        let st = fx.adt(s, &[]);
        let rs = fx.r(Mutbl::Not, st);
        let u8_ = fx.u8();
        let mk_ref = fx.func("mk_ref", 0, &[u8_], rs, vec::Vec::new());
        let other = fx.func("other", 0, &[u8_], u8_, vec::Vec::new());
        fx.finish();
        let mut decls = Decls::new();
        decls.refuse(mk_ref);
        let regions = decls.lay(fx.t.view(), &mut PortableTys::new_in(alloc()));
        assert_eq!(regions.sig(mk_ref).map(|s| s.col.len()), Err(RegionsUnread { item: mk_ref, why: UnreadWhy::HeadRefused }));
        assert_eq!(regions.sig(other).map(|s| s.col.len()), Err(RegionsUnread { item: other, why: UnreadWhy::NoHead }));
        let mut control = Decls::new();
        control.func(mk_ref, FnHead { lifetimes: 1, late: &[], outlives: &[], inputs: &[u8_], output: rs, slots: &[P0] });
        let regions = control.lay(fx.t.view(), &mut PortableTys::new_in(alloc()));
        assert_eq!(regions.sig(mk_ref).map(|s| s.col.len()), Ok(1), "CONTROL: a declared head is laid");
        std::println!("a_refused_head_is_refused_by_name: ok");
    }
}
