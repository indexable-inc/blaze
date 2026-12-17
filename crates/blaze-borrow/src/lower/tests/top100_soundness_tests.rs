//! Positive and negative Stage A Flow soundness tests for Wave 14B Top-100 crates.io fixes:
//! 1. `[Unified/DerefTarget]`: forwarding `Deref::Target` projections (`Pin<P>::Target = P::Target`)
//!    over `&T` / `&mut T` and nested `Deref` ADTs (`Pin<Box<T, Alloc>>`), with exact variance.
//! 2. `Form::Bound` (`InstCopy::Unknown`): single-move bodies (`block-buffer::set`, `digest::finalize`)
//!    pass cleanly while double-use, move-while-borrowed, and move-behind-ref still refuse `Form::Bound`.
//! 3. `Malformed { why: ValueArgs }`: `#[rustc_legacy_const_generics]` zero-slot scalar const args
//!    (`memchr::vector::movemask`, `hashbrown::control::group::neon`) strip soundly while preserving
//!    borrow checking on remaining args and refusing real arity mismatches or explicit turbofish.
//! 4. `ParamOutlivesUnread { param: 0 }` + implied alias outlives (`lock_api::wait_while_until`,
//!    `lock_api::wait_while`, `digest::output_size`): ADT-field implied outlives through owner
//!    `ExProj` equalities and transitive supertrait `'static` on associated items, with strict
//!    negative controls for unproven `'static` / unrelated lifetimes.

use blaze_own::{Alloc, LinearGuard, cap::Vec};
use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{ItemKey, LangItem, Mutbl, Name, PNode, PTy};

use crate::lower::{
    AdtFacts, CallBounds, CalleeFacts, Facts, FieldLead, FieldRegion, Form, InstCopy, MalformedWhy,
    NoRegions, OneRuleWhy, Plant, Refusal, Region, RegionFacts, Requirement, Shape, Ties, Variance,
};
use super::region_fixture::{self, Decls, FnHead, ImplHead, P0, P1, P2, Run, alloc as test_alloc};

const P3: Region = Region::Param(3);

/// One shared `Facts` implementation across all four Wave 14B test suites so `Lower<Top100World, _>`
/// monomorphizes once.
struct Top100World {
    adts: Vec<(ItemKey, AdtFacts)>,
    deref_impls: Vec<(ItemKey, ItemKey)>,
    copy_args_none: Vec<ItemKey>,
    inst_copy: Option<InstCopy<'static>>,
    inst_drop: Option<bool>,
    field_counts: Vec<(ItemKey, u32)>,
    variant_field_counts: Vec<(ItemKey, u32, u32)>,
    assoc_items: Vec<(ItemKey, Name, ItemKey)>,
    implied_params: Vec<(u32, Region)>,
    implied_regions: Vec<(Region, Region)>,
    give_implied: bool,
    variances: Vec<(ItemKey, &'static [Variance])>,
    c_variadics: Vec<ItemKey>,
    oti: Option<crate::lower::OwnerTraitImpl>,
    fn_traits: Vec<ItemKey>,
    owner_trait_impls: Vec<crate::lower::OwnerTraitImpl>,
    trait_lts: Vec<(ItemKey, u32)>,
    alias_lts: Vec<(ItemKey, Name, u32)>,
    drop_args: Vec<(ItemKey, &'static [bool])>,
    drop_strict: Vec<(ItemKey, &'static [bool])>,
    from_trait: Option<ItemKey>,
}

impl Top100World {
    fn guarded() -> LinearGuard<Self, fn(Self)> {
        LinearGuard::new(
            Self {
                adts: Vec::new(),
                deref_impls: Vec::new(),
                copy_args_none: Vec::new(),
                inst_copy: None,
                inst_drop: None,
                field_counts: Vec::new(),
                variant_field_counts: Vec::new(),
                assoc_items: Vec::new(),
                implied_params: Vec::new(),
                implied_regions: Vec::new(),
                give_implied: false,
                variances: Vec::new(),
                c_variadics: Vec::new(),
                oti: None,
                fn_traits: Vec::new(),
                owner_trait_impls: Vec::new(),
                trait_lts: Vec::new(),
                alias_lts: Vec::new(),
                drop_args: Vec::new(),
                drop_strict: Vec::new(),
                from_trait: None,
            },
            |world| {
                with alloc = test_alloc() { world.free(); }
            },
        )
    }

    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.adts.free();
        self.deref_impls.free();
        self.copy_args_none.free();
        self.field_counts.free();
        self.variant_field_counts.free();
        self.assoc_items.free();
        self.implied_params.free();
        self.implied_regions.free();
        self.variances.free();
        self.c_variadics.free();
        self.fn_traits.free();
        self.owner_trait_impls.free();
        self.trait_lts.free();
        self.alias_lts.free();
        self.drop_args.free();
        self.drop_strict.free();
    }
}

impl crate::lower::LowerFacts for Top100World {
    fn from_trait(&self) -> Option<ItemKey> {
        self.from_trait
    }
}

impl Facts for Top100World {
    fn regions(&self) -> &dyn RegionFacts {
        &NoRegions
    }
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> {
        None
    }
    fn adt_variances(&self, adt: ItemKey) -> Option<&[Variance]> {
        self.variances.iter().find(|&&(k, _)| k == adt).map(|&(_, vs)| vs)
    }
    fn implied_bounds(&self) -> Option<(&[(u32, Region)], &[(Region, Region)])> {
        self.give_implied.then_some((&self.implied_params, &self.implied_regions))
    }
    fn constant_initializer(&self) -> bool {
        false
    }
    fn fn_binders(&self) -> bool {
        true
    }
    fn closure_bodies_checked(&self) -> bool {
        false
    }
    fn closure_requirements(&self, _: blaze_typeck::ExprId) -> &[Requirement] {
        &[]
    }
    fn async_bodies_checked(&self) -> bool {
        false
    }
    fn is_future(&self, _: PTy) -> Option<bool> {
        None
    }
    fn shape(&self, _: ItemKey) -> Option<Shape<'_>> {
        None
    }
    fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> {
        None
    }
    fn call_bounds(&self, _: ItemKey) -> Option<CallBounds<'_>> {
        None
    }
    fn trait_lifetimes(&self, trait_: ItemKey) -> Option<u32> {
        self.trait_lts.iter().find(|&&(t, _)| t == trait_).map(|&(_, n)| n)
    }
    fn alias_lifetimes(&self, trait_: ItemKey, name: Name) -> Option<u32> {
        self.alias_lts.iter().find(|&&(t, n, _)| t == trait_ && n == name).map(|&(_, _, c)| c)
    }
    fn ties(&self, _: ItemKey) -> Option<Ties<'_>> {
        None
    }
    fn is_fn_trait(&self, trait_: ItemKey) -> bool {
        self.fn_traits.contains(&trait_)
    }
    fn field(&self, _: ItemKey, _: u32, _: Name) -> Option<u32> {
        None
    }
    fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> {
        None
    }
    fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<FieldLead> {
        None
    }
    fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[FieldRegion]> {
        None
    }
    fn field_count(&self, adt: ItemKey, variant: u32) -> Option<u32> {
        if let Some(&(_, _, n)) = self.variant_field_counts.iter().find(|&&(k, v, _)| k == adt && v == variant) {
            return Some(n);
        }
        if variant != 0 {
            return None;
        }
        self.field_counts.iter().find(|&&(k, _)| k == adt).map(|&(_, n)| n)
    }
    fn adt(&self, k: ItemKey) -> Option<AdtFacts> {
        self.adts
            .iter()
            .find(|&&(id, _)| id == k)
            .map(|&(_, f)| f)
            .or(Some(AdtFacts { copy: true, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }))
    }
    fn callee(&self, item: ItemKey) -> Option<CalleeFacts> {
        Some(CalleeFacts { writes_lifetimes: false, self_ref: false, c_variadic: self.c_variadics.contains(&item) })
    }
    fn deref_impl(&self, adt: ItemKey) -> Option<ItemKey> {
        self.deref_impls.iter().find(|&&(k, _)| k == adt).map(|&(_, imp)| imp)
    }
    fn copy_args(&self, adt: ItemKey) -> Option<&[bool]> {
        if self.copy_args_none.contains(&adt) { None } else { Some(&[]) }
    }
    fn drop_args(&self, adt: ItemKey) -> Option<&[bool]> {
        self.drop_args.iter().find(|&&(k, _)| k == adt).map(|&(_, d)| d)
    }
    fn drop_strict(&self, adt: ItemKey) -> Option<&[bool]> {
        self.drop_strict.iter().find(|&&(k, _)| k == adt).map(|&(_, d)| d)
    }
    fn inst_is_copy(&self, _: PTy) -> Option<InstCopy<'_>> {
        self.inst_copy
    }
    fn inst_needs_drop(&self, _: PTy) -> Option<bool> {
        self.inst_drop
    }
    fn assoc_item(&self, trait_: ItemKey, name: Name) -> Option<ItemKey> {
        self.assoc_items.iter().find(|&&(t, n, _)| t == trait_ && n == name).map(|&(_, _, k)| k)
    }
    fn param_copy(&self, _: u32) -> bool {
        false
    }
    fn owner_trait_impl(&self, trait_: ItemKey) -> Option<crate::lower::OwnerTraitImpl> {
        self.oti
            .filter(|o| o.trait_ == trait_)
            .or_else(|| self.owner_trait_impls.iter().copied().find(|oti| oti.trait_ == trait_))
    }
}

fn run_world(fx: &Fx, b: &Bb, owner: ItemKey, root: blaze_typeck::ExprId, world: &Top100World, decls: &Decls) -> Result<Run, Refusal> {
    let view = b.view(owner, root);
    region_fixture::run(fx, &view, world, decls, Plant::None)
}

/// As in LowerCx and BodyTypes, the context borrows scratch and a collection
/// for a common short lifetime. Only the collection's elements live for 'a.
#[test]
fn context_call_shortens_elements_without_returning_scratch() {
    let mut fx = Fx::new();
    let word = fx.u32();
    let reference = fx.r(Mutbl::Not, word);
    let element = fx.param(0);
    let collection = fx.strukt("Collection", 1, &[("element", element)]);
    let stored = fx.adt(collection, &[reference]);
    let borrowed = fx.r(Mutbl::Not, stored);
    let cx = fx.tuple(&[borrowed, reference]);
    let lower = fx.func("lower", 0, &[cx], reference, Default::default());
    let caller = fx.func("caller", 0, &[stored, word, reference], reference, Default::default());
    fx.finish();

    let mut decls = Decls::new();
    decls.adt(collection, 0);
    // lower<'c>((&'c Collection<&'c u32>, &'c u32)) -> &'c u32
    decls.func(lower, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[cx], output: reference, slots: &[P0, P0, P0, P0] });
    decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[stored, word, reference], output: reference, slots: &[P0, P0, P0] });

    let run = |variance: &'static [Variance], escape: bool| {
        let mut world = Top100World::guarded();
        with alloc = test_alloc() {
            world.variances.push((collection, variance));
            // Collection<T> is a structural wrapper with no custom Drop impl.
            world.copy_args_none.push(collection);
            world.drop_args.push((collection, &[true]));
            world.drop_strict.push((collection, &[false]));
        }
        let mut b = Bb::new();
        let cfg = b.param("cfg");
        let scratch = b.param("scratch");
        let long = b.param("long");
        let callee = b.path(&["lower"]);
        let cfg = b.local(cfg);
        let cfg = b.borrow(Mutbl::Not, cfg);
        let scratch = b.local(scratch);
        let scratch = b.borrow(Mutbl::Not, scratch);
        let context = b.tuple(&[cfg, scratch]);
        let call = b.call(callee, &[context]);
        let root = if escape {
            b.block(&[], Some(call))
        } else {
            let statement = b.semi(call);
            let result = b.local(long);
            b.block(&[statement], Some(result))
        };
        crate::must_ok(run_world(&fx, &b, caller, root, &world, &decls), "context call lowers precisely")
    };
    let ok = run(&[Variance::Co], false);
    assert!(ok.lines.is_empty() && ok.coarse.is_none(), "{ok:?}");
    for bad in [run(&[Variance::In], false), run(&[Variance::Co], true)] {
        assert!(bad.lines.iter().any(|line| line.contains("Invalidated")), "{bad:?}");
    }
}

fn assign_expr(b: &mut Bb, dummy: blaze_typeck::PatId, lhs: blaze_typeck::ExprId, rhs: blaze_typeck::ExprId) -> blaze_typeck::ExprId {
    let at = b.local(dummy);
    b.exprs[at.ix()] = blaze_typeck::Expr::Assign { lhs, rhs };
    at
}

fn add_fn_traits(fx: &mut Fx) -> (ItemKey, ItemKey, ItemKey) {
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let (p0, p1) = (fx.param(0), fx.param(1));
    let rust_call = blaze_typeck::FnPtrHeader { abi: blaze_typeck::Abi::RustCall, safety: blaze_typeck::Safety::Safe, c_variadic: false };

    let fn_once = fx.tr("FnOnce", 2, Default::default(), &["Output"]);
    fx.lang(LangItem::FnOnce, fn_once);
    let out = fx.alias(fn_once, "Output", &[p0, p1]);
    let call_once = fx.trait_fn(fn_once, "call_once", true, &[p0, p1], out);
    fx.set_header(call_once, rust_call);

    let sup = fx.bound(fn_once, &[p0, p1]);
    let fn_mut = fx.tr("FnMut", 2, [sup].into_iter().collect(), &[]);
    fx.lang(LangItem::FnMut, fn_mut);
    let m_self = fx.r(Mutbl::Mut, p0);
    let call_mut = fx.trait_fn(fn_mut, "call_mut", true, &[m_self, p1], out);
    fx.set_header(call_mut, rust_call);

    let sup = fx.bound(fn_mut, &[p0, p1]);
    let fn_ = fx.tr("Fn", 2, [sup].into_iter().collect(), &[]);
    fx.lang(LangItem::Fn, fn_);
    let r_self = fx.r(Mutbl::Not, p0);
    let call = fx.trait_fn(fn_, "call", true, &[r_self, p1], out);
    fx.set_header(call, rust_call);
    (fn_, fn_mut, fn_once)
}

/// 1. `[Unified/DerefTarget]` (`futures-core`, `futures-task`, `futures-sink`, `futures-io`,
/// `http-body`): `impl<P: Deref> Deref for Pin<P> { type Target = P::Target; }` over
/// `Pin<&'a mut &'b mut S>` and nested `Pin<Box<&'a S, &'alloc Frame>>` maps exact target slots
/// without recording coarse `Unified::DerefTarget`.
/// - POSITIVE 1: `fn deref_ok<'p, 'a, 'b>(p: &'p Pin<&'a mut &'b S>) -> &'b S { **p }` ->
///   `coarse.is_none()`, 0 findings.
/// - POSITIVE 2: `fn pin_box_ok<'p, 'a, 'alloc>(p: &'p Pin<MyBox<&'a S, Frame<'alloc>>>) -> &'a S { **p }` ->
///   `coarse.is_none()`, 0 findings (ignores `'alloc`).
/// - NEGATIVE 1: returning `**p` (`&'b S`) as unrelated `&'c S` -> `coarse.is_none()`, fails
///   `UnprovenOutlives`.
/// - NEGATIVE 2: `&mut *p` on `Pin<&'a mut &'b S>` writing `&'a S` into `&'b S` -> fails
///   `UnprovenOutlives` (invariance preserved under `DerefMut`).
#[test]
fn pin_deref_forwarding_maps_target_slots_exact_without_coarse_deref_target() {
    #[derive(Clone, Copy)]
    enum Case {
        RefOk,
        RefBadOutlives,
        MutWriteBad,
        PinBoxOk,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let deref_tr = fx.tr("Deref", 1, Default::default(), &["Target"]);
        fx.lang(LangItem::Deref, deref_tr);
        let deref_mut_tr = fx.tr("DerefMut", 1, Default::default(), &[]);
        fx.lang(LangItem::DerefMut, deref_mut_tr);

        let s_k = fx.strukt("S", 0, &[]);
        let st = fx.adt(s_k, &[]);
        let rs = fx.r(Mutbl::Not, st);
        let rms = fx.r(Mutbl::Mut, st);
        let r_mut_rs = fx.r(Mutbl::Mut, rs);
        let unit = fx.unit();

        let p0 = fx.param(0);
        let p1 = fx.param(1);
        let pin_k = fx.strukt("Pin", 1, &[]);
        let pin_p0 = fx.adt(pin_k, &[p0]);
        let p0_target = fx.alias(deref_tr, "Target", &[p0]);
        let p0_deref = fx.bound(deref_tr, &[p0]);
        let p0_deref_mut = fx.bound(deref_mut_tr, &[p0]);
        let pin_deref = fx.imp("impl<P: Deref> Deref for Pin<P> { type Target = P::Target; }", 1, pin_p0, Some((deref_tr, &[])), &[("Target", p0_target)], [p0_deref].into_iter().collect());
        let pin_deref_mut = fx.imp("impl<P: DerefMut> DerefMut for Pin<P>", 1, pin_p0, Some((deref_mut_tr, &[])), &[], [p0_deref_mut].into_iter().collect());

        let frame_k = fx.strukt("Frame", 0, &[]);
        let frame_t = fx.adt(frame_k, &[]);
        let box_k = fx.strukt("MyBox", 2, &[]);
        let box_p = fx.adt(box_k, &[p0, p1]);
        let box_deref = fx.imp("impl<T, A> Deref for MyBox<T, A> { type Target = T; }", 2, box_p, Some((deref_tr, &[])), &[("Target", p0)], Default::default());

        let ref_p0 = fx.r(Mutbl::Not, p0);
        let rmut_p0 = fx.r(Mutbl::Mut, p0);
        let _ref_deref = fx.imp("impl<T> Deref for &T", 1, ref_p0, Some((deref_tr, &[])), &[("Target", p0)], Default::default());
        let _rmut_deref = fx.imp("impl<T> Deref for &mut T", 1, rmut_p0, Some((deref_tr, &[])), &[("Target", p0)], Default::default());
        let _rmut_deref_mut = fx.imp("impl<T> DerefMut for &mut T", 1, rmut_p0, Some((deref_mut_tr, &[])), &[], Default::default());

        let pin_rmut_rs = fx.adt(pin_k, &[r_mut_rs]);
        let ref_pin_rmut_rs = fx.r(Mutbl::Not, pin_rmut_rs);
        let rmut_pin_rmut_rs = fx.r(Mutbl::Mut, pin_rmut_rs);
        let box_rs_frame = fx.adt(box_k, &[rs, frame_t]);
        let pin_box = fx.adt(pin_k, &[box_rs_frame]);
        let ref_pin_box = fx.r(Mutbl::Not, pin_box);

        let f = match case {
            Case::RefOk => fx.func("ref_ok", 0, &[ref_pin_rmut_rs], rs, Default::default()),
            Case::RefBadOutlives => fx.func("ref_bad", 0, &[ref_pin_rmut_rs], rs, Default::default()),
            Case::MutWriteBad => fx.func("mut_write_bad", 0, &[rmut_pin_rmut_rs, rs], unit, Default::default()),
            Case::PinBoxOk => fx.func("pin_box_ok", 0, &[ref_pin_box], rs, Default::default()),
        };
        let _unused = rms;
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(s_k, 0);
        decls.adt(pin_k, 0);
        decls.adt(box_k, 0);
        decls.adt(frame_k, 1);
        decls.trait_(deref_tr, 0);
        decls.trait_(deref_mut_tr, 0);
        decls.alias(deref_tr, "Target", 0);
        decls.imp(pin_deref, ImplHead { lifetimes: 0, outlives: &[], self_ty: pin_p0, self_slots: &[], trait_ref: Some((deref_tr, &[], &[])) });
        decls.impl_assoc(pin_deref, "Target", p0_target, &[]);
        decls.imp(pin_deref_mut, ImplHead { lifetimes: 0, outlives: &[], self_ty: pin_p0, self_slots: &[], trait_ref: Some((deref_mut_tr, &[], &[])) });
        decls.imp(box_deref, ImplHead { lifetimes: 0, outlives: &[], self_ty: box_p, self_slots: &[], trait_ref: Some((deref_tr, &[], &[])) });
        decls.impl_assoc(box_deref, "Target", p0, &[]);

        match case {
            Case::RefOk => {
                // fn ref_ok<'p, 'a, 'b>(p: &'p Pin<&'a mut &'b S>) -> &'b S
                decls.func(f, FnHead { lifetimes: 3, late: &[0, 1, 2], outlives: &[], inputs: &[ref_pin_rmut_rs], output: rs, slots: &[P0, P1, P2, P2] });
            }
            Case::RefBadOutlives => {
                // fn ref_bad<'p, 'a, 'b, 'c>(p: &'p Pin<&'a mut &'b S>) -> &'c S
                decls.func(f, FnHead { lifetimes: 4, late: &[0, 1, 2, 3], outlives: &[], inputs: &[ref_pin_rmut_rs], output: rs, slots: &[P0, P1, P2, P3] });
            }
            Case::MutWriteBad => {
                // fn mut_write_bad<'p, 'a, 'b>(p: &'p mut Pin<&'a mut &'b S>, short: &'a S)
                decls.func(f, FnHead { lifetimes: 3, late: &[0, 1, 2], outlives: &[], inputs: &[rmut_pin_rmut_rs, rs], output: unit, slots: &[P0, P1, P2, P1] });
            }
            Case::PinBoxOk => {
                // fn pin_box_ok<'p, 'a, 'alloc>(p: &'p Pin<MyBox<&'a S, Frame<'alloc>>>) -> &'a S
                decls.func(f, FnHead { lifetimes: 3, late: &[0, 1, 2], outlives: &[], inputs: &[ref_pin_box], output: rs, slots: &[P0, P1, P2, P1] });
            }
        }

        let mut world = Top100World::guarded();
        with alloc = test_alloc() {
            world.adts.push((frame_k, AdtFacts { copy: true, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
            world.adts.push((pin_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.adts.push((box_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.variances.push((s_k, &[]));
            world.variances.push((frame_k, &[Variance::Co]));
            world.variances.push((pin_k, &[Variance::Co]));
            world.variances.push((box_k, &[Variance::Co, Variance::Co]));
            world.deref_impls.push((pin_k, pin_deref));
            world.deref_impls.push((box_k, box_deref));
        }

        let mut b = Bb::new();
        let pp = b.param("p");
        let root = match case {
            Case::RefOk | Case::RefBadOutlives | Case::PinBoxOk => {
                // `**p`: first `*` peels `&Pin<..>`, second `*` invokes overloaded `Deref` on `Pin<..>`.
                let lp = b.local(pp);
                let d1 = b.deref_expr(lp);
                let d2 = b.deref_expr(d1);
                b.block(&[], Some(d2))
            }
            Case::MutWriteBad => {
                // `**p = short;`
                let ps = b.param("short");
                let lp = b.local(pp);
                let d1 = b.deref_expr(lp);
                let d2 = b.deref_expr(d1);
                let ls = b.local(ps);
                let asg = assign_expr(&mut b, pp, d2, ls);
                let st_a = b.semi(asg);
                b.block(&[st_a], None)
            }
        };
        run_world(&fx, &b, f, root, &world, &decls)
    }

    let ok_ref = crate::must_ok(run_case(Case::RefOk), "POSITIVE: Pin<&'a mut &'b S> deref lowers cleanly");
    assert!(ok_ref.coarse.is_none(), "POSITIVE: must NOT record coarse DerefTarget: {:?}", ok_ref.coarse);
    assert!(ok_ref.lines.is_empty(), "POSITIVE: expected 0 findings, got {:?}", ok_ref.lines);

    let ok_box = crate::must_ok(run_case(Case::PinBoxOk), "POSITIVE: nested Pin<MyBox<&'a S, Frame<'alloc>>> deref lowers cleanly");
    assert!(ok_box.coarse.is_none(), "POSITIVE: nested Pin<Box> must NOT record coarse DerefTarget: {:?}", ok_box.coarse);
    assert!(ok_box.lines.is_empty(), "POSITIVE: expected 0 findings, got {:?}", ok_box.lines);

    let bad_ref = crate::must_ok(run_case(Case::RefBadOutlives), "NEGATIVE: unrelated &'c S must produce borrow finding");
    assert!(bad_ref.coarse.is_none(), "NEGATIVE: exact mapping keeps coarse=None: {:?}", bad_ref.coarse);
    assert!(bad_ref.lines.iter().any(|l| l.contains("UnprovenOutlives")), "NEGATIVE: expected UnprovenOutlives, got {:?}", bad_ref.lines);

    let bad_mut = crate::must_ok(run_case(Case::MutWriteBad), "NEGATIVE: writing &'a S into &'b S through Pin::deref_mut must fail");
    assert!(bad_mut.coarse.is_none(), "NEGATIVE: exact DerefMut mapping keeps coarse=None: {:?}", bad_mut.coarse);
    assert!(bad_mut.lines.iter().any(|l| l.contains("UnprovenOutlives")), "NEGATIVE: expected UnprovenOutlives, got {:?}", bad_mut.lines);
}

/// 2. `Form::Bound` (`digest@0.11.3`, `block-buffer@0.12.1`): `InstCopy::Unknown` on an ADT
/// moved once (`block-buffer::set`, `digest::finalize`) passes borrowck cleanly without `Form::Bound`,
/// while double-use, move-while-borrowed, and move-behind-ref STILL refuse with `Form::Bound`.
#[test]
fn inst_copy_unknown_single_move_passes_and_invalid_copy_or_move_refuses_bound() {
    #[derive(Clone, Copy)]
    enum Case {
        SingleMove,
        ReturnMove,
        BadDoubleUse,
        BadMoveWhileBorrowed,
        BadMoveBehindRef,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let u8t = fx.u8();
        let bs_k = fx.strukt("BS", 0, &[]);
        let bs_t = fx.adt(bs_k, &[]);
        let arr_k = fx.strukt("Array", 2, &[]);
        let arr_t = fx.adt(arr_k, &[u8t, bs_t]);
        let r_arr = fx.r(Mutbl::Not, arr_t);
        let unit = fx.unit();

        let consume = fx.func("consume", 0, &[arr_t], unit, Default::default());
        let make = fx.func("make", 0, &[], arr_t, Default::default());
        let use_ref = fx.func("use_ref", 0, &[r_arr], unit, Default::default());
        let f = match case {
            Case::SingleMove | Case::BadDoubleUse | Case::BadMoveWhileBorrowed => {
                fx.func("f", 0, &[arr_t], unit, Default::default())
            }
            Case::ReturnMove => fx.func("f", 0, &[], arr_t, Default::default()),
            Case::BadMoveBehindRef => fx.func("f", 0, &[r_arr], unit, Default::default()),
        };
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(bs_k, 0);
        decls.adt(arr_k, 0);
        decls.func(consume, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[arr_t], output: unit, slots: &[] });
        decls.func(make, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: arr_t, slots: &[] });
        decls.func(use_ref, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[r_arr], output: unit, slots: &[P0] });
        match case {
            Case::SingleMove | Case::BadDoubleUse | Case::BadMoveWhileBorrowed => {
                decls.func(f, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[arr_t], output: unit, slots: &[] });
            }
            Case::ReturnMove => {
                decls.func(f, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: arr_t, slots: &[] });
            }
            Case::BadMoveBehindRef => {
                decls.func(f, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[r_arr], output: unit, slots: &[P0] });
            }
        }

        let mut world = Top100World::guarded();
        with alloc = test_alloc() {
            world.adts.push((arr_k, AdtFacts { copy: true, drop_impl: false, needs_drop: true, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.copy_args_none.push(arr_k);
        }
        world.inst_copy = Some(InstCopy::Unknown);
        world.inst_drop = Some(false);

        let mut b = Bb::new();
        let root = match case {
            Case::SingleMove => {
                let pa = b.param("buf");
                let pc = b.path(&["consume"]);
                let la = b.local(pa);
                let c = b.call(pc, &[la]);
                let s = b.semi(c);
                b.block(&[s], None)
            }
            Case::ReturnMove => {
                let pm = b.path(&["make"]);
                let c = b.call(pm, &[]);
                b.block(&[], Some(c))
            }
            Case::BadDoubleUse => {
                let pa = b.param("buf");
                let pc1 = b.path(&["consume"]);
                let la1 = b.local(pa);
                let c1 = b.call(pc1, &[la1]);
                let s1 = b.semi(c1);
                let pc2 = b.path(&["consume"]);
                let la2 = b.local(pa);
                let c2 = b.call(pc2, &[la2]);
                let s2 = b.semi(c2);
                b.block(&[s1, s2], None)
            }
            Case::BadMoveWhileBorrowed => {
                let pa = b.param("buf");
                let la1 = b.local(pa);
                let r_e = b.borrow(Mutbl::Not, la1);
                let pr = b.bind("r");
                let let_r = b.let_(pr, None, r_e);
                let pc = b.path(&["consume"]);
                let la2 = b.local(pa);
                let c1 = b.call(pc, &[la2]);
                let s1 = b.semi(c1);
                let pu = b.path(&["use_ref"]);
                let lr = b.local(pr);
                let c2 = b.call(pu, &[lr]);
                let s2 = b.semi(c2);
                b.block(&[let_r, s1, s2], None)
            }
            Case::BadMoveBehindRef => {
                let pr = b.param("r");
                let lr = b.local(pr);
                let dr = b.deref_expr(lr);
                let pc = b.path(&["consume"]);
                let c = b.call(pc, &[dr]);
                let s = b.semi(c);
                b.block(&[s], None)
            }
        };
        run_world(&fx, &b, f, root, &world, &decls)
    }

    let ok1 = crate::must_ok(run_case(Case::SingleMove), "POSITIVE: single move of InstCopy::Unknown must pass");
    assert!(ok1.lines.is_empty(), "POSITIVE single move: {:?}", ok1.lines);
    let ok2 = crate::must_ok(run_case(Case::ReturnMove), "POSITIVE: return move of InstCopy::Unknown must pass");
    assert!(ok2.lines.is_empty(), "POSITIVE return move: {:?}", ok2.lines);

    assert!(
        matches!(run_case(Case::BadDoubleUse), Err(Refusal { form: Form::Bound, .. })),
        "NEGATIVE: double use of InstCopy::Unknown must refuse with Form::Bound"
    );
    assert!(
        matches!(run_case(Case::BadMoveWhileBorrowed), Err(Refusal { form: Form::Bound, .. })),
        "NEGATIVE: move-while-borrowed of InstCopy::Unknown must refuse with Form::Bound"
    );
    assert!(
        matches!(run_case(Case::BadMoveBehindRef), Err(Refusal { form: Form::Bound, .. })),
        "NEGATIVE: move-behind-ref of InstCopy::Unknown must refuse with Form::Bound"
    );
}

/// 3. `Malformed { why: ValueArgs }` (`memchr@2.8.4` `movemask`, `hashbrown@0.17.2` NEON):
/// `#[rustc_legacy_const_generics]` strips zero-slot scalar const args while preserving borrowck on
/// remaining arguments and still refusing genuine arity mismatches.
#[test]
fn legacy_const_generics_call_strips_zero_slot_const_args_soundly() {
    #[derive(Clone, Copy)]
    enum Case {
        NeonVgetOk,
        LifetimeOk,
        LifetimeBadEscape,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let u8t = fx.u8();
        let u64t = fx.ty(PNode::Uint(blaze_typeck::UintTy::U64));
        let i32t = fx.ty(PNode::Int(blaze_typeck::IntTy::I32));
        let vec_k = fx.strukt("uint64x1_t", 0, &[]);
        let vec_t = fx.adt(vec_k, &[]);
        let ru8 = fx.r(Mutbl::Not, u8t);

        let vget = fx.func("vget_lane_u64", 1, &[vec_t], u64t, Default::default());
        fx.const_param(vget, 0, i32t);
        fx.legacy_const_generics(vget, &[1]);

        let pick = fx.func("pick_lane", 1, &[ru8], ru8, Default::default());
        fx.const_param(pick, 0, i32t);
        fx.legacy_const_generics(pick, &[1]);

        let f = match case {
            Case::NeonVgetOk => fx.func("movemask", 0, &[vec_t], u64t, Default::default()),
            Case::LifetimeOk => fx.func("pick_ok", 0, &[ru8], ru8, Default::default()),
            Case::LifetimeBadEscape => fx.func("pick_bad", 0, &[ru8], ru8, Default::default()),
        };
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(vec_k, 0);
        decls.func(vget, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[vec_t], output: u64t, slots: &[] });
        decls.func(pick, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ru8], output: ru8, slots: &[P0, P0] });
        match case {
            Case::NeonVgetOk => {
                decls.func(f, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[vec_t], output: u64t, slots: &[] });
            }
            Case::LifetimeOk => {
                decls.func(f, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ru8], output: ru8, slots: &[P0, P0] });
            }
            Case::LifetimeBadEscape => {
                decls.func(f, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ru8], output: ru8, slots: &[P0, Region::Static] });
            }
        }

        let world = Top100World::guarded();
        let mut b = Bb::new();
        let root = match case {
            Case::NeonVgetOk => {
                let pv = b.param("v");
                let lv = b.local(pv);
                let lane = b.int_valued(None, 0);
                let pf = b.path(&["vget_lane_u64"]);
                let c = b.call(pf, &[lv, lane]);
                b.block(&[], Some(c))
            }
            Case::LifetimeOk | Case::LifetimeBadEscape => {
                let px = b.param("x");
                let lx = b.local(px);
                let lane = b.int_valued(None, 0);
                let pf = b.path(&["pick_lane"]);
                let c = b.call(pf, &[lx, lane]);
                b.block(&[], Some(c))
            }
        };
        run_world(&fx, &b, f, root, &world, &decls)
    }

    let ok_neon = crate::must_ok(run_case(Case::NeonVgetOk), "POSITIVE: vget_lane_u64(v, 0) must not hit ValueArgs");
    assert!(ok_neon.lines.is_empty(), "POSITIVE neon: {:?}", ok_neon.lines);

    let ok_lt = crate::must_ok(run_case(Case::LifetimeOk), "POSITIVE: lifetime-bearing legacy const call passes");
    assert!(ok_lt.lines.is_empty(), "POSITIVE lifetime: {:?}", ok_lt.lines);

    let bad_lt = crate::must_ok(run_case(Case::LifetimeBadEscape), "NEGATIVE: returning &'a u8 as &'static u8 through legacy const call must fail");
    assert!(bad_lt.lines.iter().any(|l| l.contains("UnprovenOutlives")), "NEGATIVE lifetime: {:?}", bad_lt.lines);

    // NEGATIVE control: genuine arity mismatch (no legacy const generic on callee) still refuses `ValueArgs`.
    let mut fx = Fx::new();
    let u64t = fx.ty(PNode::Uint(blaze_typeck::UintTy::U64));
    let i32t = fx.ty(PNode::Int(blaze_typeck::IntTy::I32));
    let plain = fx.func("plain", 0, &[u64t, i32t], u64t, Default::default());
    let caller = fx.func("caller", 0, &[u64t], u64t, Default::default());
    fx.finish();
    let mut decls = Decls::new();
    // Deliberately declare `plain`'s head with only 1 input so `sc.args.len() == 2 > sc.inputs.len() == 1`
    // while `g` has 0 const generic arguments.
    decls.func(plain, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[u64t], output: u64t, slots: &[] });
    decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[u64t], output: u64t, slots: &[] });
    let mut b = Bb::new();
    let pv = b.param("v");
    let lv = b.local(pv);
    let lane = b.int_valued(None, 0);
    let pf = b.path(&["plain"]);
    let c = b.call(pf, &[lv, lane]);
    let root = b.block(&[], Some(c));
    let err = run_world(&fx, &b, caller, root, &Top100World::guarded(), &decls);
    assert!(
        matches!(err, Err(Refusal { form: Form::OneRule { why: OneRuleWhy::Malformed { why: MalformedWhy::ValueArgs, .. }, .. }, .. })),
        "NEGATIVE: non-legacy arity mismatch must still refuse ValueArgs, got {err:?}"
    );
}

/// 4. `ParamOutlivesUnread { param: 0 }` + implied alias outlives (`lock_api@0.5.0`
/// `wait_while_until` & `wait_while`, `digest@0.11.3` `output_size`):
/// - POSITIVE 1 (`wait_while_until`): `MutexGuard<'g, C::RawMutex, T>` under `C: RawCondvar<RawMutex = R>`
///   propagates `R: 'g` (`param: 0`) through the owner's `ExProj` equality even when `implied_given` is true.
/// - POSITIVE 2 (`wait_while`): `MutexGuard<'g, C::RawMutex, T>` implies `C::RawMutex: 'g` via
///   `CallOwner::clauses` so `deref_mut` passes without requiring `'m: 'g`.
/// - POSITIVE 3 (`digest::output_size`): `type OutputSize: ArraySize` where `ArraySize: Unsigned`
///   and `Unsigned: 'static` proves `<D as OutputSizeUser>::OutputSize: 'static`.
/// - NEGATIVE 1: `R: 'static` inside `wait_while_until` STILL fails `UnprovenOutlives`.
/// - NEGATIVE 2: `C::RawMutex: 'static` inside `wait_while` STILL fails `UnprovenOutlives`.
/// - NEGATIVE 3: associated type bounded only by `PlainBound` (not `: 'static`) STILL fails `UnprovenOutlives`.
#[test]
fn ex_proj_adt_implied_outlives_and_assoc_supertrait_static_soundness() {
    #[derive(Clone, Copy)]
    enum Case {
        WaitWhileUntilOk,
        WaitWhileUntilBadStatic,
        WaitWhileOk,
        WaitWhileBadStatic,
        DigestOutputSizeOk,
        DigestOutputSizeBadPlain,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let unit = fx.unit();
        let u8t = fx.u8();
        let p0 = fx.param(0);
        let p1 = fx.param(1);
        let p2 = fx.param(2);

        let raw_cv = fx.tr("RawCondvar", 1, Default::default(), &["RawMutex"]);
        let mutex_k = fx.strukt("Mutex", 2, &[("r", p0), ("t", p1)]);
        let mutex_p01 = fx.adt(mutex_k, &[p0, p1]);
        let r_mutex_p01 = fx.r(Mutbl::Not, mutex_p01);
        let guard_k = fx.strukt("MutexGuard", 2, &[("mutex", r_mutex_p01)]);
        let guard_p01 = fx.adt(guard_k, &[p0, p1]);
        let rmut_guard_p01 = fx.r(Mutbl::Mut, guard_p01);
        let rmut_p1 = fx.r(Mutbl::Mut, p1);

        // `fn deref_mut<'m, 'a, R: 'a, T: 'a>(g: &'m mut MutexGuard<'a, R, T>) -> &'m mut T`
        let deref_mut_fn = fx.func("deref_mut", 2, &[rmut_guard_p01], rmut_p1, Default::default());
        // `fn need_static<X: 'static>() -> u8`
        let need_static_fn = fx.func("need_static", 1, &[], u8t, Default::default());
        let need_static_val = fx.func("need_static_val", 1, &[p0], unit, Default::default());

        let unsigned_tr = fx.tr("Unsigned", 1, Default::default(), &[]);
        let array_size_tr = fx.tr("ArraySize", 1, Default::default(), &[]);
        let plain_bound_tr = fx.tr("PlainBound", 1, Default::default(), &[]);
        let out_user_tr = fx.tr("OutputSizeUser", 1, Default::default(), &["OutputSize"]);
        let plain_user_tr = fx.tr("PlainUser", 1, Default::default(), &["Out"]);
        let out_assoc_item = fx.strukt("OutputSizeAssocItem", 0, &[]);
        let plain_assoc_item = fx.strukt("PlainOutAssocItem", 0, &[]);

        let c_raw_mutex_p1 = fx.alias(raw_cv, "RawMutex", &[p1]);
        let c_raw_mutex_p0 = fx.alias(raw_cv, "RawMutex", &[p0]);
        let guard_until = fx.adt(guard_k, &[c_raw_mutex_p1, p2]);
        let rmut_guard_until = fx.r(Mutbl::Mut, guard_until);
        let guard_while = fx.adt(guard_k, &[c_raw_mutex_p0, p1]);
        let rmut_guard_while = fx.r(Mutbl::Mut, guard_while);
        let d_output_size = fx.alias(out_user_tr, "OutputSize", &[p0]);
        let d_plain_out = fx.alias(plain_user_tr, "Out", &[p0]);

        let raw_cv_list_p1 = fx.list(&[p1]);
        let ex_proj_raw_mutex = fx.ty(PNode::ExProj { trait_: raw_cv, name: Name::of("RawMutex"), args: raw_cv_list_p1, term: p0 });
        let self_list = fx.list(&[p0]);
        let ex_unsigned_self = fx.ty(PNode::ExTrait(unsigned_tr, self_list));
        let out_self_list = fx.list(&[d_output_size]);
        let ex_array_size_out = fx.ty(PNode::ExTrait(array_size_tr, out_self_list));
        let plain_self_list = fx.list(&[d_plain_out]);
        let ex_plain_bound_out = fx.ty(PNode::ExTrait(plain_bound_tr, plain_self_list));

        let caller = match case {
            Case::WaitWhileUntilOk => {
                let b_cv = fx.bound(raw_cv, &[p1]);
                let b_eq = fx.proj(raw_cv, &[p1], "RawMutex", p0);
                fx.func("wait_while_until", 3, &[rmut_guard_until], unit, [b_cv, b_eq].into_iter().collect())
            }
            Case::WaitWhileUntilBadStatic => {
                let b_cv = fx.bound(raw_cv, &[p1]);
                let b_eq = fx.proj(raw_cv, &[p1], "RawMutex", p0);
                fx.func("wait_while_until_bad", 3, &[rmut_guard_until, p0], unit, [b_cv, b_eq].into_iter().collect())
            }
            Case::WaitWhileOk => {
                let b_cv = fx.bound(raw_cv, &[p0]);
                fx.func("wait_while", 2, &[rmut_guard_while], unit, [b_cv].into_iter().collect())
            }
            Case::WaitWhileBadStatic => {
                let b_cv = fx.bound(raw_cv, &[p0]);
                fx.func("wait_while_bad", 2, &[rmut_guard_while, c_raw_mutex_p0], unit, [b_cv].into_iter().collect())
            }
            Case::DigestOutputSizeOk => {
                let b_user = fx.bound(out_user_tr, &[p0]);
                fx.func("output_size", 1, &[d_output_size], unit, [b_user].into_iter().collect())
            }
            Case::DigestOutputSizeBadPlain => {
                let b_user = fx.bound(plain_user_tr, &[p0]);
                fx.func("plain_size", 1, &[d_plain_out], unit, [b_user].into_iter().collect())
            }
        };
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(mutex_k, 0);
        decls.adt(guard_k, 1);
        decls.trait_(raw_cv, 0);
        decls.alias(raw_cv, "RawMutex", 0);
        decls.trait_(unsigned_tr, 0);
        decls.trait_(array_size_tr, 0);
        decls.trait_(plain_bound_tr, 0);
        decls.trait_(out_user_tr, 0);
        decls.trait_(plain_user_tr, 0);
        decls.alias(out_user_tr, "OutputSize", 0);
        decls.alias(plain_user_tr, "Out", 0);
        // `MutexGuard<'a, R, T>` has field `mutex: &'a Mutex<R, T>`.
        decls.field(guard_k, 0, 0, r_mutex_p01, &[P0]);
        // Supertrait chain: `OutputSize: ArraySize`, `ArraySize: Unsigned`, `Unsigned: 'static`.
        decls.opaque_clause(out_assoc_item, 0, 0, 0, ex_array_size_out, &[]);
        decls.opaque_clause(plain_assoc_item, 0, 0, 0, ex_plain_bound_out, &[]);
        decls.opaque_clause(array_size_tr, 0, 0, 0, ex_unsigned_self, &[]);
        decls.opaque_clause(unsigned_tr, 0, 0, 0, p0, &[]);
        decls.opaque_outlives(unsigned_tr, 0, 0, Region::Static);

        // `deref_mut<'m, 'a, R: 'a, T: 'a>(g: &'m mut MutexGuard<'a, R, T>) -> &'m mut T`
        decls.func(deref_mut_fn, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rmut_guard_p01], output: rmut_p1, slots: &[P0, P1, P0] });
        decls.clause(deref_mut_fn, 0, 0, p0, &[]);
        decls.type_outlives(deref_mut_fn, 0, P1);
        decls.clause(deref_mut_fn, 1, 0, p1, &[]);
        decls.type_outlives(deref_mut_fn, 1, P1);

        decls.func(need_static_fn, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: u8t, slots: &[] });
        decls.clause(need_static_fn, 0, 0, p0, &[]);
        decls.type_outlives(need_static_fn, 0, Region::Static);

        decls.func(need_static_val, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[p0], output: unit, slots: &[] });
        decls.clause(need_static_val, 0, 0, p0, &[]);
        decls.type_outlives(need_static_val, 0, Region::Static);

        let mut world = Top100World::guarded();
        with alloc = test_alloc() {
            world.adts.push((guard_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
            world.variances.push((guard_k, &[Variance::Co, Variance::Co, Variance::In]));
            world.field_counts.push((guard_k, 1));
            world.assoc_items.push((out_user_tr, Name::of("OutputSize"), out_assoc_item));
            world.assoc_items.push((plain_user_tr, Name::of("Out"), plain_assoc_item));
        }

        match case {
            Case::WaitWhileUntilOk => {
                // `Facts::implied_bounds()` gives `T: 'g` and `'g: 'm` but NOT `R: 'g` (because
                // the unnormalized head wrote `C::RawMutex`), exercising `adt_implied_param_bounds`
                // + owner `ExProj` resolution even when `implied_given == true`.
                world.give_implied = true;
                with alloc = test_alloc() {
                    world.implied_params.push((2, P1));
                    world.implied_regions.push((P1, P0));
                }
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rmut_guard_until], output: unit, slots: &[P0, P1] });
                decls.clause(caller, 0, 0, ex_proj_raw_mutex, &[]);
            }
            Case::WaitWhileUntilBadStatic => {
                world.give_implied = true;
                with alloc = test_alloc() {
                    world.implied_params.push((2, P1));
                    world.implied_regions.push((P1, P0));
                }
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rmut_guard_until, p0], output: unit, slots: &[P0, P1] });
                decls.clause(caller, 0, 0, ex_proj_raw_mutex, &[]);
            }
            Case::WaitWhileOk => {
                world.give_implied = true;
                with alloc = test_alloc() {
                    world.implied_params.push((1, P1));
                    world.implied_regions.push((P1, P0));
                }
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rmut_guard_while], output: unit, slots: &[P0, P1] });
            }
            Case::WaitWhileBadStatic => {
                world.give_implied = true;
                with alloc = test_alloc() {
                    world.implied_params.push((1, P1));
                    world.implied_regions.push((P1, P0));
                }
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rmut_guard_while, c_raw_mutex_p0], output: unit, slots: &[P0, P1] });
            }
            Case::DigestOutputSizeOk => {
                decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[d_output_size], output: unit, slots: &[] });
            }
            Case::DigestOutputSizeBadPlain => {
                decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[d_plain_out], output: unit, slots: &[] });
            }
        }

        let mut b = Bb::new();
        let root = match case {
            Case::WaitWhileUntilOk | Case::WaitWhileOk => {
                let pg = b.param("g");
                let lg = b.local(pg);
                let pf = b.path(&["deref_mut"]);
                let c = b.call(pf, &[lg]);
                let s = b.semi(c);
                b.block(&[s], None)
            }
            Case::WaitWhileUntilBadStatic | Case::WaitWhileBadStatic => {
                let _pg = b.param("g");
                let px = b.param("x");
                let lx = b.local(px);
                let pf = b.path(&["need_static_val"]);
                let c = b.call(pf, &[lx]);
                let s = b.semi(c);
                b.block(&[s], None)
            }
            Case::DigestOutputSizeOk | Case::DigestOutputSizeBadPlain => {
                let px = b.param("x");
                let lx = b.local(px);
                let pf = b.path(&["need_static_val"]);
                let c = b.call(pf, &[lx]);
                let s = b.semi(c);
                b.block(&[s], None)
            }
        };
        let _unused = need_static_fn;
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    let ok_until = crate::must_ok(run_case(Case::WaitWhileUntilOk), "POSITIVE: wait_while_until resolves R: 'g via ExProj + MutexGuard field");
    assert!(ok_until.lines.is_empty(), "POSITIVE wait_while_until: {:?}", ok_until.lines);

    let ok_while = crate::must_ok(run_case(Case::WaitWhileOk), "POSITIVE: wait_while proves C::RawMutex: 'g via ADT-implied alias bound");
    assert!(ok_while.lines.is_empty(), "POSITIVE wait_while: {:?}", ok_while.lines);

    let ok_digest = crate::must_ok(run_case(Case::DigestOutputSizeOk), "POSITIVE: digest::output_size proves OutputSize: 'static via ArraySize -> Unsigned -> 'static");
    assert!(ok_digest.lines.is_empty(), "POSITIVE digest output_size: {:?}", ok_digest.lines);

    let bad_until = crate::must_ok(run_case(Case::WaitWhileUntilBadStatic), "NEGATIVE: R: 'static not implied by MutexGuard<'g, C::RawMutex, T>");
    assert!(bad_until.lines.iter().any(|l| l.contains("UnprovenOutlives")), "NEGATIVE wait_while_until static: {:?}", bad_until.lines);

    let bad_while = crate::must_ok(run_case(Case::WaitWhileBadStatic), "NEGATIVE: C::RawMutex: 'static not implied by MutexGuard<'g, C::RawMutex, T>");
    assert!(bad_while.lines.iter().any(|l| l.contains("UnprovenOutlives")), "NEGATIVE wait_while static: {:?}", bad_while.lines);

    let bad_plain = crate::must_ok(run_case(Case::DigestOutputSizeBadPlain), "NEGATIVE: PlainBound without : 'static must still fail UnprovenOutlives");
    assert!(bad_plain.lines.iter().any(|l| l.contains("UnprovenOutlives")), "NEGATIVE plain assoc bound: {:?}", bad_plain.lines);
}

/// 5. `Malformed { why: ValueArgs }` on C-variadic calls with lifetime-bearing trailing arguments
/// (`getrandom@0.4.4` `src/backends/use_file.rs::wake`: `libc::syscall(SYS_futex, &FD, op, max)`):
/// - POSITIVE: `c_variadic` callee called with fixed `i64` + trailing `&i32` + `i32` passes cleanly.
/// - NEGATIVE 1: mutating a local while its borrow is still live for a trailing C-variadic argument
///   still reports a borrow conflict.
/// - NEGATIVE 2: non-variadic callee with an extra lifetime-bearing argument still refuses `ValueArgs`.
#[test]
fn c_variadic_call_accepts_lifetime_bearing_trailing_args_soundly() {
    #[derive(Clone, Copy)]
    enum Case {
        SyscallRefOk,
        SyscallRefConflict,
        NonVariadicRefuses,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let i64t = fx.ty(PNode::Int(blaze_typeck::IntTy::I64));
        let i32t = fx.ty(PNode::Int(blaze_typeck::IntTy::I32));
        let ri32 = fx.r(Mutbl::Not, i32t);
        let syscall = fx.func("syscall", 0, &[i64t, ri32, i32t], i64t, Default::default());
        let caller = fx.func("wake", 0, &[], i64t, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        // Fixed signature has only 1 parameter (`num: c_long`); trailing `&i32` and `i32` are `...`.
        decls.func(syscall, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[i64t], output: i64t, slots: &[] });
        decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: i64t, slots: &[] });

        let mut world = Top100World::guarded();
        if !matches!(case, Case::NonVariadicRefuses) {
            with alloc = test_alloc() {
                world.c_variadics.push(syscall);
            }
        }

        let mut b = Bb::new();
        let root = match case {
            Case::SyscallRefOk | Case::NonVariadicRefuses => {
                let x = b.bind("x");
                let init_x = b.int_valued(None, 1);
                let st_x = b.let_(x, None, init_x);
                let lx = b.local(x);
                let rx = b.borrow(Mutbl::Not, lx);
                let sys = b.int_valued(None, 202);
                let op = b.int_valued(None, 129);
                let pf = b.path(&["syscall"]);
                let c = b.call(pf, &[sys, rx, op]);
                b.block(&[st_x], Some(c))
            }
            Case::SyscallRefConflict => {
                let x = b.bind("x");
                let init_x = b.int_valued(None, 1);
                let st_x = b.let_(x, None, init_x);
                let lx = b.local(x);
                let rx = b.borrow(Mutbl::Not, lx);
                let r = b.bind("r");
                let st_r = b.let_(r, None, rx);
                let lx2 = b.local(x);
                let two = b.int_valued(None, 2);
                let assign = assign_expr(&mut b, x, lx2, two);
                let st_assign = b.semi(assign);
                let lr = b.local(r);
                let sys = b.int_valued(None, 202);
                let op = b.int_valued(None, 129);
                let pf = b.path(&["syscall"]);
                let c = b.call(pf, &[sys, lr, op]);
                b.block(&[st_x, st_r, st_assign], Some(c))
            }
        };
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    let ok = crate::must_ok(run_case(Case::SyscallRefOk), "POSITIVE: c_variadic syscall(SYS, &x, op) must not hit ValueArgs");
    assert!(ok.lines.is_empty(), "POSITIVE syscall: {:?}", ok.lines);

    let conflict = crate::must_ok(run_case(Case::SyscallRefConflict), "NEGATIVE: mutating x while &x is passed to c_variadic must be checked");
    assert!(!conflict.lines.is_empty(), "NEGATIVE conflict must report a borrow error");

    let err = run_case(Case::NonVariadicRefuses);
    assert!(
        matches!(err, Err(Refusal { form: Form::OneRule { why: OneRuleWhy::Malformed { why: MalformedWhy::ValueArgs, .. }, .. }, .. })),
        "NEGATIVE: non-variadic arity mismatch with ref arg must still refuse ValueArgs, got {err:?}"
    );
}

/// 6. Wave 19B (`ParamOutlivesUnread` in `ascii`, `widestring`, `toml`, `clap_builder`, `zerovec`):
/// `s.get_mut(r)` where `R: SliceIndex<[u8], Output = [u8]>` normalizes
/// `<R as SliceIndex<[u8]>>::Output` through the caller's `ExProj` clause before demanding
/// `ρ_R: 'a`, so `Lower` succeeds cleanly without constraining `ρ_R` (which `blaze-ladder` turns
/// into `ParamOutlivesUnread { param: 0 }`).
/// - POSITIVE: `where R: SliceIndex<Bytes, Output = Bytes>` passes with 0 findings.
/// - NEGATIVE CONTROL 1: without `Output = Bytes` (only `R: SliceIndex<Bytes>`), `Lower` MUST
///   still constrain `ρ_R: 'a` and report `UnprovenOutlives` (mapped to `ParamOutlivesUnread` by
///   `blaze-ladder`).
/// - NEGATIVE CONTROL 2: returning `&'a mut Bytes` as unrelated `&'b mut Bytes` MUST still report
///   `UnprovenOutlives`.
#[test]
fn slice_index_exproj_get_avoids_param_outlives_unread_end_to_end() {
    #[derive(Clone, Copy)]
    enum Case {
        ExProjOk,
        NoExProjDemandsParamOutlives,
        BadLifetimeOutlives,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(LangItem::Sized, sized);
        let bytes_k = fx.strukt("Bytes", 0, &[]);
        let slice_u8 = fx.adt(bytes_k, &[]);
        let slice_ref_k = fx.strukt("SliceRef", 0, &[]);
        let slice_ref = fx.adt(slice_ref_k, &[]);
        let ref_slice = fx.r(Mutbl::Not, slice_u8);
        let p0 = fx.param(0);
        let slice_idx_tr = fx.tr("SliceIndex", 2, Default::default(), &["Output"]);
        let p0_out = fx.alias(slice_idx_tr, "Output", &[p0, slice_u8]);
        let ref_p0_out = fx.r(Mutbl::Not, p0_out);

        let p0_slice_idx = fx.bound(slice_idx_tr, &[p0, slice_u8]);
        let p0_slice_proj = fx.proj(slice_idx_tr, &[p0, slice_u8], "Output", slice_u8);
        let slice_get = fx.func("slice_get", 1, &[slice_ref, p0], ref_p0_out, [p0_slice_idx].into_iter().collect());

        let unit = fx.unit();
        let caller_clauses = match case {
            Case::ExProjOk | Case::BadLifetimeOutlives => [p0_slice_idx, p0_slice_proj].into_iter().collect(),
            Case::NoExProjDemandsParamOutlives => [p0_slice_idx].into_iter().collect(),
        };
        let caller_out = match case {
            Case::ExProjOk | Case::BadLifetimeOutlives => ref_slice,
            Case::NoExProjDemandsParamOutlives => unit,
        };
        let caller = fx.func("get_range", 1, &[slice_ref, p0], caller_out, caller_clauses);

        let ex_args = fx.list(&[p0, slice_u8]);
        let ex_trait = fx.ty(PNode::ExTrait(slice_idx_tr, ex_args));
        let ex_proj = fx.ty(PNode::ExProj { trait_: slice_idx_tr, name: Name::of("Output"), args: ex_args, term: slice_u8 });
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(bytes_k, 0);
        decls.adt(slice_ref_k, 1);
        decls.trait_(slice_idx_tr, 0);
        decls.alias(slice_idx_tr, "Output", 0);
        // `slice_get<'a, I>(s: SliceRef<'a>, idx: I) -> &'a <I as SliceIndex<Bytes>>::Output`
        // `SliceRef<'a>` is invariant (no reborrow), so `'a` is exact universal `'o0` and
        // `<I as SliceIndex<Bytes>>::Output: 'a` directly demands `ρ_R: 'a` if unnormalized.
        decls.func(slice_get, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[slice_ref, p0], output: ref_p0_out, slots: &[P0, P0] });
        match case {
            Case::ExProjOk => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[slice_ref, p0], output: ref_slice, slots: &[P0, P0] });
                decls.clause(caller, 0, 0, ex_trait, &[]);
                decls.clause(caller, 1, 0, ex_proj, &[]);
            }
            Case::NoExProjDemandsParamOutlives => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[slice_ref, p0], output: unit, slots: &[P0] });
                decls.clause(caller, 0, 0, ex_trait, &[]);
            }
            Case::BadLifetimeOutlives => {
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[slice_ref, p0], output: ref_slice, slots: &[P0, P1] });
                decls.clause(caller, 0, 0, ex_trait, &[]);
                decls.clause(caller, 1, 0, ex_proj, &[]);
            }
        }

        let mut world = Top100World::guarded();
        const INV: [Variance; 1] = [Variance::In];
        with alloc = test_alloc() {
            world.variances.push((slice_ref_k, &INV));
            world.adts.push((
                slice_ref_k,
                AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false },
            ));
        }

        let mut b = Bb::new();
        let ps = b.param("s");
        let pr = b.param("r");
        let ls = b.local(ps);
        let lr = b.local(pr);
        let pf = b.path(&["slice_get"]);
        let call = b.call(pf, &[ls, lr]);
        let root = match case {
            Case::NoExProjDemandsParamOutlives => {
                let st = b.semi(call);
                b.block(&[st], None)
            }
            Case::ExProjOk | Case::BadLifetimeOutlives => b.block(&[], Some(call)),
        };
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    let ok = crate::must_ok(run_case(Case::ExProjOk), "POSITIVE: R: SliceIndex<Bytes, Output = Bytes> must check cleanly");
    assert!(ok.lines.is_empty(), "POSITIVE get_range: {:?}", ok.lines);

    let unread = crate::must_ok(run_case(Case::NoExProjDemandsParamOutlives), "NEGATIVE CONTROL 1: without Output = Bytes, must check and fail UnprovenOutlives on ρ_R");
    assert!(
        unread.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE CONTROL 1: without Output = Bytes, unnormalized alias must still demand ρ_R: 'a (UnprovenOutlives), got {:?}",
        unread.lines
    );

    let bad_lt = crate::must_ok(run_case(Case::BadLifetimeOutlives), "NEGATIVE CONTROL 2: unrelated lifetimes must check and report error");
    assert!(
        bad_lt.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE CONTROL 2: returning &'a mut Bytes as &'b mut Bytes must report UnprovenOutlives: {:?}",
        bad_lt.lines
    );
}

/// 7. Wave 19B (`OneRule { why: Unselected { why: NoBound } }` in `itertools` `TupleCombinations::fold`):
/// A `Keyed::Unknown` non-`Impl` row at a call (`Selected::Generic` on an unrelated alias
/// `<T as HasComb>::Comb: Iter`) must NOT shadow `owner_trait_impl(Iter)` for `<TC<T> as Iter>::Item`.
/// - POSITIVE: with `owner_trait_impl(Iter)` = `impl<T> Iter for TC<T> { type Item = T; }` and a
///   `Selected::Generic` row on `<T as HasComb>::Comb`, `pass_item::<TC<T>>(x)` resolves cleanly.
/// - NEGATIVE CONTROL 1: returning `&'a T` as unrelated `&'b T` still reports `UnprovenOutlives`.
/// - NEGATIVE CONTROL 2: without `owner_trait_impl`, the `Selected::Generic` row STILL refuses
///   `Form::OneRule { why: OneRuleWhy::Unselected { .. }, .. }` (no bogus impl fabricated).
#[test]
fn loose_generic_row_at_call_does_not_shadow_owner_trait_impl() {
    use blaze_typeck::{List, Projected, Selected};

    #[derive(Clone, Copy)]
    enum Case {
        WithOtiOk,
        WithOtiBadLifetime,
        WithoutOtiRefuses,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let p0 = fx.param(0);
        let tc_k = fx.strukt("TC", 1, &[]);
        let tc_p0 = fx.adt(tc_k, &[p0]);
        let has_comb = fx.tr("HasComb", 1, Default::default(), &["Comb"]);
        let iter_tr = fx.tr("Iter", 1, Default::default(), &["Item"]);
        let p0_item = fx.alias(iter_tr, "Item", &[p0]);
        let ref_p0_item = fx.r(Mutbl::Not, p0_item);
        let ref_p0 = fx.r(Mutbl::Not, p0);
        let comb_alias = fx.alias(has_comb, "Comb", &[p0]);
        let comb_iter = fx.bound(iter_tr, &[comb_alias]);
        let p0_has_comb = fx.bound(has_comb, &[p0]);

        let imp_tc = fx.imp("impl<T> Iter for TC<T>", 1, tc_p0, Some((iter_tr, &[])), &[("Item", p0)], Default::default());
        let pass_item = fx.func("pass_item", 1, &[ref_p0_item], ref_p0_item, Default::default());
        let caller = fx.func("tc_fold", 1, &[ref_p0], ref_p0, [p0_has_comb, comb_iter].into_iter().collect());
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(tc_k, 0);
        decls.trait_(has_comb, 0);
        decls.trait_(iter_tr, 0);
        decls.alias(iter_tr, "Item", 0);
        decls.imp(imp_tc, ImplHead { lifetimes: 0, outlives: &[], self_ty: tc_p0, self_slots: &[], trait_ref: Some((iter_tr, &[], &[])) });
        decls.impl_assoc(imp_tc, "Item", p0, &[]);
        decls.func(pass_item, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_p0_item], output: ref_p0_item, slots: &[P0, P0] });
        match case {
            Case::WithOtiOk | Case::WithoutOtiRefuses => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_p0], output: ref_p0, slots: &[P0, P0] });
            }
            Case::WithOtiBadLifetime => {
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[ref_p0], output: ref_p0, slots: &[P0, P1] });
            }
        }

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        const CO: [Variance; 1] = [Variance::Co];
        with alloc = test_alloc() {
            world.variances.push((tc_k, &CO));
        }
        if matches!(case, Case::WithOtiOk | Case::WithOtiBadLifetime) {
            world.oti = Some(crate::lower::OwnerTraitImpl {
                imp: imp_tc,
                trait_: iter_tr,
                generics: 1,
                self_shape: crate::SelfShape::Adt(tc_k),
                is_enclosing: true,
            });
        }

        let mut b = Bb::new();
        let px = b.param("x");
        let lx = b.local(px);
        let b_p0 = b.ty(PNode::Param(0));
        let b_p0_l = crate::must_ok(b.t.intern_list(&[b_p0]), "p0 list");
        let b_tc = b.ty(PNode::Adt(tc_k, b_p0_l));
        let pf = b.path_args("pass_item", &[b_tc]);
        let call = b.call(pf, &[lx]);
        let root = b.block(&[], Some(call));
        let view = b.view(caller, root);
        let mut c = region_fixture::checked(&fx, &view);

        // Inject the exact `Keyed::Unknown` non-`Impl` row at `call`: `<<T as HasComb>::Comb as Iter>::Item`
        // (`Selected::Generic`) alongside `<TC<T> as Iter>::Item` (removing any auto-filed Impl row).
        c.selected.retain(|r| !(r.expr == call && r.trait_ == iter_tr));
        let comb_ty = crate::must_ok(c.types.intern(PNode::Alias { trait_: has_comb, name: Name::of("Comb"), args: List::EMPTY }), "alias");
        let comb_args = crate::must_ok(c.types.intern_list(&[comb_ty]), "comb args");
        c.selected.push(Projected {
            expr: call,
            at: 0,
            trait_: iter_tr,
            name: Some(Name::of("Item")),
            args: comb_args,
            global_env: false,
            selected: Selected::Generic,
        });
        c.selected.sort_by_key(|r| (r.expr, r.name.is_none()));
        region_fixture::lower(&fx, &view, &mut c, &*world, &decls, Plant::None)
    }

    let ok = crate::must_ok(run_case(Case::WithOtiOk), "POSITIVE: loose Generic row on alias must not shadow owner_trait_impl");
    assert!(ok.lines.is_empty(), "POSITIVE tc_fold: {:?}", ok.lines);

    let bad_lt = crate::must_ok(run_case(Case::WithOtiBadLifetime), "NEGATIVE CONTROL 1: unrelated lifetimes must check and fail");
    assert!(
        bad_lt.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE CONTROL 1: returning &'a T as &'b T must report UnprovenOutlives: {:?}",
        bad_lt.lines
    );

    let no_oti = run_case(Case::WithoutOtiRefuses);
    assert!(
        matches!(no_oti, Err(Refusal { form: Form::OneRule { why: OneRuleWhy::Unselected { .. }, .. }, .. })),
        "NEGATIVE CONTROL 2: without owner_trait_impl, loose Generic row must still refuse Unselected, got {no_oti:?}"
    );
}

/// 8. Wave 19B (`serde@1.0.229`, `tokio-util@0.7.20`, `brotli@9.1.5`): `lay_through_owner_exproj`
/// lays a signature projection (`<V as Visitor<'de>>::Value`) whose root selection is
/// `Selected::ParamEnv` through the matching owner `ExProj` `where`-clause
/// (`where V: Visitor<'de, Value = Content<'de>>`) instead of giving `Value`'s region slots
/// unrelated placeholders.
/// - POSITIVE: returning `Content<'de>` as `V::Value` under `where V: Visitor<'de, Value = Content<'de>>`
///   succeeds with 0 findings and `coarse.is_none()`.
/// - NEGATIVE CONTROL 1: returning `Content<'other>` as `V::Value` (`= Content<'de>`) MUST still
///   report `UnprovenOutlives`.
/// - NEGATIVE CONTROL 2: when the `where`-clause bounds `Visitor<'other, Value = Content<'other>>`
///   while the return type writes `<V as Visitor<'de>>::Value`, the mismatched input region MUST NOT
///   equate `'other` with `'de` (falls back to placeholder -> reports `UnprovenOutlives`).
#[test]
fn param_env_exproj_lays_visitor_value_regions_for_serde() {
    use blaze_typeck::{Projected, Selected};

    #[derive(Clone, Copy)]
    enum Case {
        MatchingDeOk,
        WrongReturnLifetimeBad,
        MismatchedClauseLifetimeBad,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let p0 = fx.param(0);
        let content_k = fx.strukt("Content", 0, &[]);
        let content_ty = fx.adt(content_k, &[]);
        let visitor_tr = fx.tr("Visitor", 1, Default::default(), &["Value"]);
        let v_val = fx.alias(visitor_tr, "Value", &[p0]);
        let v_vis = fx.bound(visitor_tr, &[p0]);
        let v_proj = fx.proj(visitor_tr, &[p0], "Value", content_ty);
        let caller = fx.func("deserialize_any", 1, &[content_ty], v_val, [v_vis, v_proj].into_iter().collect());
        let p0_list = fx.list(&[p0]);
        let ex_proj = fx.ty(PNode::ExProj { trait_: visitor_tr, name: Name::of("Value"), args: p0_list, term: content_ty });
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(content_k, 1);
        decls.trait_(visitor_tr, 1);
        decls.alias(visitor_tr, "Value", 1);
        match case {
            Case::MatchingDeOk => {
                // `fn deserialize_any<'de, V>(c: Content<'de>) -> <V as Visitor<'de>>::Value`
                // `where V: Visitor<'de, Value = Content<'de>>`
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[content_ty], output: v_val, slots: &[P0, P0] });
                decls.clause(caller, 0, 0, ex_proj, &[P0, P0]);
            }
            Case::WrongReturnLifetimeBad => {
                // `fn deserialize_any<'de, 'other, V>(c: Content<'other>) -> <V as Visitor<'de>>::Value`
                // `where V: Visitor<'de, Value = Content<'de>>`
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[content_ty], output: v_val, slots: &[P1, P0] });
                decls.clause(caller, 0, 0, ex_proj, &[P0, P0]);
            }
            Case::MismatchedClauseLifetimeBad => {
                // `fn deserialize_any<'de, 'other, V>(c: Content<'other>) -> <V as Visitor<'de>>::Value`
                // `where V: Visitor<'other, Value = Content<'other>>` (does NOT match `Visitor<'de>`!)
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[content_ty], output: v_val, slots: &[P1, P0] });
                decls.clause(caller, 0, 0, ex_proj, &[P1, P1]);
            }
        }

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        const CO: [Variance; 1] = [Variance::Co];
        with alloc = test_alloc() {
            world.variances.push((content_k, &CO));
            world.adts.push((
                content_k,
                AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false },
            ));
        }

        let mut b = Bb::new();
        let pc = b.param("c");
        let lc = b.local(pc);
        let root = b.block(&[], Some(lc));
        let view = b.view(caller, root);
        let mut c = region_fixture::checked(&fx, &view);

        // Record `Selected::ParamEnv { clause: 0 }` at `root` (exact `serde` signature selection).
        c.selected.retain(|r| !(r.expr == root && r.trait_ == visitor_tr));
        let b_p0 = crate::must_ok(c.types.intern(PNode::Param(0)), "p0");
        let b_args = crate::must_ok(c.types.intern_list(&[b_p0]), "args");
        c.selected.push(Projected {
            expr: root,
            at: 0,
            trait_: visitor_tr,
            name: Some(Name::of("Value")),
            args: b_args,
            global_env: false,
            selected: Selected::ParamEnv { clause: 0 },
        });
        c.selected.sort_by_key(|r| (r.expr, r.name.is_none()));
        region_fixture::lower(&fx, &view, &mut c, &*world, &decls, Plant::None)
    }

    let ok = crate::must_ok(run_case(Case::MatchingDeOk), "POSITIVE: ParamEnv ExProj Visitor<'de, Value = Content<'de>> must lay 'de cleanly");
    assert!(ok.lines.is_empty(), "POSITIVE serde deserialize_any: {:?}", ok.lines);
    assert!(ok.coarse.is_none(), "POSITIVE serde must not be coarse: {:?}", ok.coarse);

    let bad_ret = crate::must_ok(run_case(Case::WrongReturnLifetimeBad), "NEGATIVE CONTROL 1: Content<'other> as Content<'de> must check and fail");
    assert!(
        bad_ret.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE CONTROL 1: returning Content<'other> as V::Value (= Content<'de>) must report UnprovenOutlives: {:?}",
        bad_ret.lines
    );

    let bad_clause = crate::must_ok(run_case(Case::MismatchedClauseLifetimeBad), "NEGATIVE CONTROL 2: mismatched Visitor<'other> clause must not match Visitor<'de>");
    assert!(
        bad_clause.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE CONTROL 2: Visitor<'other, Value = Content<'other>> must NOT match Visitor<'de>::Value: {:?}",
        bad_clause.lines
    );
}

/// 9. Wave 19B (`OneRule { why: Unselected }` in `fallible-iterator` + `textwrap` + `hmac` +
/// `petgraph` + `axum-core`): verifies both `blaze-typeck/src/rules/writeback/selected_rows.rs`
/// fixes directly through `region_fixture::checked`:
/// - (a) `owner_proj_eqs` tracks per-param rigidity: `U: FI<Error = T::Error>` keeps `T::Error`
///   rigid so `need_from::<E, E>(e)` selects reflexive `Selected::Impl`; negative control
///   `T: FI<Error = E>` equates `T::Error` and matches `Selected::ParamEnv { clause: 2 }`.
/// - (b) `may_equal_in_env` compares `PNode::Opaque(k, ..)` by key: generic `G: IntoIter` does
///   NOT shadow `impl<T: Iter> IntoIter for T` on `Opaque`; negative control `Opaque: IntoIter`
///   keeps `Selected::OpaqueBound` (not bypassing to `Selected::Impl`).
#[test]
fn selected_rows_other_param_proj_eq_and_opaque_end_to_end() {
    // Part A: `U: FI<Error = T::Error>` vs `T: FI<Error = E>`
    {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(LangItem::Sized, sized);
        let (p0, p1, p2) = (fx.param(0), fx.param(1), fx.param(2));
        let unit = fx.unit();

        let fi = fx.tr("FI", 1, Default::default(), &["Error"]);
        let my_from = fx.tr("MyFrom", 2, Default::default(), &[]);
        let impl_refl = fx.imp("impl<A> MyFrom<A> for A", 1, p0, Some((my_from, &[p0])), &[], Default::default());

        let p0_from_p1 = fx.bound(my_from, &[p0, p1]);
        fx.func("need_from", 2, &[p1], unit, [p0_from_p1].into_iter().collect());

        let t_fi = fx.bound(fi, &[p0]);
        let u_fi = fx.bound(fi, &[p1]);
        let t_err = fx.alias(fi, "Error", &[p0]);
        let u_err_eq_t_err = fx.proj(fi, &[p1], "Error", t_err);
        let e_from_t_err = fx.bound(my_from, &[p2, t_err]);
        let caller_ok = fx.func("caller_ok", 3, &[p2], unit, [t_fi, u_fi, u_err_eq_t_err, e_from_t_err].into_iter().collect());

        let t_err_eq_e = fx.proj(fi, &[p0], "Error", p1);
        let e1_from_t_err = fx.bound(my_from, &[p1, t_err]);
        let caller_equated = fx.func("caller_equated", 2, &[p1], unit, [t_fi, t_err_eq_e, e1_from_t_err].into_iter().collect());
        fx.finish();

        // Positive: `U: FI<Error = T::Error>` keeps `T::Error` rigid -> `Selected::Impl(impl_refl)`.
        let mut b = Bb::new();
        let e_param = b.param("e");
        let le = b.local(e_param);
        let b_e = b.ty(PNode::Param(2));
        let f = b.path_args("need_from", &[b_e, b_e]);
        let call = b.call(f, &[le]);
        let root = b.block(&[], Some(call));
        let view = b.view(caller_ok, root);
        let c = region_fixture::checked(&fx, &view);
        assert!(c.diags.is_empty(), "Part A POSITIVE diags: {:?}", c.diags);
        let rows = c.call_selections(call);
        assert!(
            rows.iter().any(|r| r.trait_ == my_from && r.name.is_none() && matches!(r.selected, blaze_typeck::Selected::Impl { imp, .. } if imp == impl_refl)),
            "Part A POSITIVE: expected Selected::Impl(impl_refl), got {rows:?}"
        );

        // Negative control: `T: FI<Error = E>` equates `T::Error` -> clause 2 (`E: MyFrom<T::Error>`)
        // matches via `Selected::ParamEnv { clause: 2 }` rather than bypassing to `Selected::Impl`.
        let mut b2 = Bb::new();
        let e2 = b2.param("e");
        let le2 = b2.local(e2);
        let b_e2 = b2.ty(PNode::Param(1));
        let f2 = b2.path_args("need_from", &[b_e2, b_e2]);
        let call2 = b2.call(f2, &[le2]);
        let root2 = b2.block(&[], Some(call2));
        let view2 = b2.view(caller_equated, root2);
        let c2 = region_fixture::checked(&fx, &view2);
        assert!(c2.diags.is_empty(), "Part A NEGATIVE diags: {:?}", c2.diags);
        let rows2 = c2.call_selections(call2);
        assert!(
            rows2.iter().any(|r| r.trait_ == my_from && r.name.is_none() && matches!(r.selected, blaze_typeck::Selected::ParamEnv { clause: 2 })),
            "Part A NEGATIVE CONTROL: expected Selected::ParamEnv {{ clause: 2 }}, got {rows2:?}"
        );
    }

    // Part B: `G: IntoIter` vs `Opaque(k): IntoIter`
    {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(LangItem::Sized, sized);
        let p0 = fx.param(0);
        let u8_ = fx.u8();
        let ref_u8 = fx.r(Mutbl::Not, u8_);
        let unit = fx.unit();

        let iter_tr = fx.tr("Iter", 1, Default::default(), &["Item"]);
        let into_iter_tr = fx.tr("IntoIter", 1, Default::default(), &["Item"]);
        let p0_iter = fx.bound(iter_tr, &[p0]);
        let p0_item = fx.alias(iter_tr, "Item", &[p0]);
        let impl_into_iter = fx.imp(
            "impl<T: Iter> IntoIter for T",
            1,
            p0,
            Some((into_iter_tr, &[])),
            &[("Item", p0_item)],
            [p0_iter].into_iter().collect(),
        );

        let op_k = fx.opaque_key("BreakApartOpaque");
        let op_args = fx.list(&[ref_u8]);
        let op_ty = fx.ty(PNode::Opaque(op_k, op_args));
        let op_iter = fx.bound(iter_tr, &[op_ty]);
        let op_item_ref = fx.proj(iter_tr, &[op_ty], "Item", ref_u8);
        let op_sized = fx.bound(sized, &[op_ty]);
        fx.set_opaque_bounds(op_k, [op_iter, op_item_ref, op_sized].into_iter().collect());

        fx.func("make_opaque", 0, &[], op_ty, Default::default());
        let p0_into = fx.bound(into_iter_tr, &[p0]);
        fx.func("extend_with", 1, &[p0], unit, [p0_into].into_iter().collect());

        let caller_ok = fx.func("caller_ok", 1, &[], unit, [p0_into].into_iter().collect());
        let op_into = fx.bound(into_iter_tr, &[op_ty]);
        let caller_same_opaque = fx.func("caller_same_opaque", 0, &[], unit, [op_into].into_iter().collect());
        fx.finish();

        // Positive: generic `G: IntoIter` must not shadow `impl<T: Iter> IntoIter for T` for `Opaque`.
        let mut b = Bb::new();
        let mk = b.path(&["make_opaque"]);
        let op_val = b.call(mk, &[]);
        let ext = b.path(&["extend_with"]);
        let call = b.call(ext, &[op_val]);
        let root = b.block(&[], Some(call));
        let view = b.view(caller_ok, root);
        let c = region_fixture::checked(&fx, &view);
        assert!(c.diags.is_empty(), "Part B POSITIVE diags: {:?}", c.diags);
        let rows = c.call_selections(call);
        assert!(
            rows.iter().any(|r| r.trait_ == into_iter_tr && r.name.is_none() && matches!(r.selected, blaze_typeck::Selected::Impl { imp, .. } if imp == impl_into_iter)),
            "Part B POSITIVE: expected Selected::Impl(impl_into_iter), got {rows:?}"
        );

        // Negative control: caller clause `Opaque(k): IntoIter` keeps `Selected::OpaqueBound`
        // (via `any_clause_may_match` -> `source_not_ground`) instead of bypassing to `Selected::Impl`.
        let view2 = b.view(caller_same_opaque, root);
        let c2 = region_fixture::checked(&fx, &view2);
        assert!(c2.diags.is_empty(), "Part B NEGATIVE diags: {:?}", c2.diags);
        let rows2 = c2.call_selections(call);
        assert!(
            rows2.iter().any(|r| r.trait_ == into_iter_tr && r.name.is_none() && matches!(r.selected, blaze_typeck::Selected::OpaqueBound)),
            "Part B NEGATIVE CONTROL: expected Selected::OpaqueBound, got {rows2:?}"
        );
    }
}

/// 10. Mutable empty-slice indexing promotion (`regex-automata@0.4.19` `src/dfa/sparse.rs:1746`
/// `(&mut [][..], state)`):
/// - POSITIVE: `fn ok() -> &'static mut [u8] { &mut [][..] }` promotes `Expr::Index`, borrows
///   `'static` storage in `index_done`, and passes borrowck with 0 errors.
/// - NEGATIVE (soundness control): `fn bad() -> &'static mut [u8] { &mut [1u8][..] }` MUST NOT
///   promote and MUST fail borrowck (returning reference to local temporary).
#[test]
fn mut_empty_slice_index_promotion_and_non_empty_negative() {
    fn run_case(empty: bool) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(LangItem::Sized, sized);
        let copy = fx.tr("Copy", 1, Default::default(), &[]);
        fx.lang(LangItem::Copy, copy);
        let freeze = fx.tr("Freeze", 1, Default::default(), &[]);
        fx.auto(freeze);
        fx.lang(LangItem::Freeze, freeze);
        let rf_adt = fx.strukt("RangeFull", 0, &[]);
        let rf_ty = fx.adt(rf_adt, &[]);
        fx.lang(LangItem::RangeFull, rf_adt);
        let index_tr = fx.tr("Index", 2, Default::default(), &["Output"]);
        fx.lang(LangItem::Index, index_tr);
        let p0 = fx.param(0);
        let p1 = fx.param(1);
        let index_sup = fx.bound(index_tr, &[p0, p1]);
        let index_mut = fx.tr("IndexMut", 2, [index_sup].into_iter().collect(), &[]);
        fx.lang(LangItem::IndexMut, index_mut);
        let u8_ = fx.u8();
        let slice_u8 = fx.ty(PNode::Slice(u8_));
        let mut_slice_u8 = fx.r(Mutbl::Mut, slice_u8);
        fx.imp("impl Index<RangeFull> for [u8]", 0, slice_u8, Some((index_tr, &[rf_ty])), &[("Output", slice_u8)], Default::default());
        fx.imp("impl IndexMut<RangeFull> for [u8]", 0, slice_u8, Some((index_mut, &[rf_ty])), &[], Default::default());
        let caller = fx.func("empty_slice_mut", 0, &[], mut_slice_u8, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: mut_slice_u8, slots: &[Region::Static] });

        let mut b = Bb::new();
        let arr = if empty {
            b.array(&[])
        } else {
            let one = b.int_valued(None, 1);
            b.array(&[one])
        };
        let rf = b.struct_lit(&["RangeFull"], &[], None);
        let idx = b.index(arr, rf);
        let r = b.borrow(Mutbl::Mut, idx);
        let root = b.block(&[], Some(r));
        let world = Top100World::guarded();
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    let ok = crate::must_ok(run_case(true), "POSITIVE: `&mut [][..]` as `&'static mut [u8]` must lower cleanly");
    assert!(ok.lines.is_empty(), "POSITIVE `&mut [][..]`: expected 0 borrow errors, got {:?}", ok.lines);

    let bad = crate::must_ok(run_case(false), "NEGATIVE: `&mut [1u8][..]` lowers cleanly so borrowck rejects it");
    assert!(
        !bad.lines.is_empty(),
        "NEGATIVE: `&mut [1u8][..]` as `&'static mut [u8]` MUST fail borrowck as returning ref to local"
    );
}

/// 11. `CalleeValueUnknown` fixes for `winnow@1.0.5` (`src/binary/mod.rs` direct `match` over
/// `FnDef` leaves + `src/combinator/expression.rs` multi-arm `match` returning tuple with enum
/// variant `fn(..)` fields):
/// - POSITIVE 1: `(match flag { true => f1, false => f2 })(&mut s)` passes cleanly.
/// - NEGATIVE 1: `(match flag { true => f1, false => need_static })(&mut local_s)` fails borrowck.
/// - POSITIVE 2: `let (_p, f) = match op { Infix::Left(p, g) => (p, g), Infix::Right(p, g) => (p, g) }; f(&mut s)` passes cleanly.
/// - NEGATIVE 2: multi-arm `match` whose arms disagree (`for<'a> fn(&'a mut S)` vs `fn(&'static mut S)`)
///   MUST refuse (`CalleeValueUnknown`).
#[test]
fn winnow_direct_match_fndef_and_multi_arm_enum_callable_soundness() {
    #[derive(Clone, Copy)]
    enum Case {
        DirectMatchOk,
        DirectMatchBadStatic,
        EnumMatchTupleOk,
        EnumMatchTupleDisagree,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let s_k = fx.strukt("S", 0, &[]);
        let st = fx.adt(s_k, &[]);
        let rms = fx.r(Mutbl::Mut, st);
        let unit = fx.unit();
        let u8_ = fx.u8();
        let bool_ = fx.ty(PNode::Bool);
        let fn_list = fx.list(&[rms, unit]);
        let fn_ty = fx.ty(PNode::FnPtr(fn_list, blaze_typeck::FnPtrHeader::RUST));
        let (infix_k, _) = fx.enum_("Infix", 0, &[("Left", &[u8_, fn_ty]), ("Right", &[u8_, fn_ty])]);
        let infix_ty = fx.adt(infix_k, &[]);
        let mk = fx.func("mk", 0, &[], st, Default::default());
        let f1 = fx.func("f1", 0, &[rms], unit, Default::default());
        let f2 = fx.func("f2", 0, &[rms], unit, Default::default());
        let need_static = fx.func("need_static", 0, &[rms], unit, Default::default());
        let caller = match case {
            Case::DirectMatchOk | Case::DirectMatchBadStatic => fx.func("caller", 0, &[bool_], unit, Default::default()),
            Case::EnumMatchTupleOk | Case::EnumMatchTupleDisagree => fx.func("caller", 0, &[infix_ty], unit, Default::default()),
        };
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(s_k, 0);
        decls.adt(infix_k, 0);
        decls.func(mk, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: st, slots: &[] });
        decls.func(f1, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[rms], output: unit, slots: &[P0] });
        decls.func(f2, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[rms], output: unit, slots: &[P0] });
        decls.func(need_static, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[rms], output: unit, slots: &[Region::Static] });
        let bound0 = Region::Late { binder: 0, var: 0 };
        decls.field(infix_k, 0, 1, fn_ty, &[bound0]);
        let right_slot = if matches!(case, Case::EnumMatchTupleDisagree) { Region::Static } else { bound0 };
        decls.field(infix_k, 1, 1, fn_ty, &[right_slot]);
        match case {
            Case::DirectMatchOk | Case::DirectMatchBadStatic => {
                decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[bool_], output: unit, slots: &[] });
            }
            Case::EnumMatchTupleOk | Case::EnumMatchTupleDisagree => {
                decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[infix_ty], output: unit, slots: &[] });
            }
        }

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        with alloc = test_alloc() {
            world.adts.push((s_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.adts.push((infix_k, AdtFacts { copy: true, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: true, is_box: false }));
            world.variant_field_counts.push((infix_k, 0, 2));
            world.variant_field_counts.push((infix_k, 1, 2));
        }

        let mut b = Bb::new();
        let root = match case {
            Case::DirectMatchOk | Case::DirectMatchBadStatic => {
                let pflag = b.param("flag");
                let pmk = b.path(&["mk"]);
                let call_mk = b.call(pmk, &[]);
                let ps = b.bind_mut("s");
                let st_s = b.let_(ps, None, call_mk);
                let lflag = b.local(pflag);
                let pf1 = b.path(&["f1"]);
                let pf2 = b.path(&[if matches!(case, Case::DirectMatchOk) { "f2" } else { "need_static" }]);
                let pat_t = b.lit_pat(blaze_typeck::Lit::Bool(true));
                let pat_f = b.wild();
                let m = b.match_(lflag, &[(pat_t, pf1), (pat_f, pf2)]);
                let ls = b.local(ps);
                let bor = b.borrow(Mutbl::Mut, ls);
                let call = b.call(m, &[bor]);
                let st_call = b.semi(call);
                b.block(&[st_s, st_call], None)
            }
            Case::EnumMatchTupleOk | Case::EnumMatchTupleDisagree => {
                let pop = b.param("op");
                let pmk = b.path(&["mk"]);
                let call_mk = b.call(pmk, &[]);
                let ps = b.bind_mut("s");
                let st_s = b.let_(ps, None, call_mk);
                let lop = b.local(pop);
                let pp1 = b.bind("p1");
                let pg1 = b.bind("g1");
                let left_p = b.variant_pat(&["Infix", "Left"], &[pp1, pg1]);
                let lp1 = b.local(pp1);
                let lg1 = b.local(pg1);
                let tup1 = b.tuple(&[lp1, lg1]);
                let pp2 = b.bind("p2");
                let pg2 = b.bind("g2");
                let right_p = b.variant_pat(&["Infix", "Right"], &[pp2, pg2]);
                let lp2 = b.local(pp2);
                let lg2 = b.local(pg2);
                let tup2 = b.tuple(&[lp2, lg2]);
                let m = b.match_(lop, &[(left_p, tup1), (right_p, tup2)]);
                let pp_out = b.bind("p_out");
                let pf_out = b.bind("f_out");
                let pat_tup = b.tuple_pat(&[pp_out, pf_out]);
                let st_let = b.let_(pat_tup, None, m);
                let lf = b.local(pf_out);
                let ls = b.local(ps);
                let bor = b.borrow(Mutbl::Mut, ls);
                let call = b.call(lf, &[bor]);
                let st_call = b.semi(call);
                b.block(&[st_s, st_let, st_call], None)
            }
        };
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    let ok1 = crate::must_ok(run_case(Case::DirectMatchOk), "POSITIVE 1: direct match over FnDef leaves lowers cleanly");
    assert!(ok1.lines.is_empty(), "POSITIVE 1 direct match: {:?}", ok1.lines);

    let bad1 = crate::must_ok(run_case(Case::DirectMatchBadStatic), "NEGATIVE 1: lowers so borrowck enforces static arm");
    assert!(!bad1.lines.is_empty(), "NEGATIVE 1: static arm in direct match MUST fail borrowck on local &mut s");

    let ok2 = crate::must_ok(run_case(Case::EnumMatchTupleOk), "POSITIVE 2: multi-arm match tuple enum field lowers cleanly");
    assert!(ok2.lines.is_empty(), "POSITIVE 2 enum match tuple: {:?}", ok2.lines);

    let bad2 = run_case(Case::EnumMatchTupleDisagree);
    assert!(
        matches!(bad2, Err(Refusal { form: Form::CalleeValueUnknown, .. })),
        "NEGATIVE 2: disagreeing enum arms must refuse CalleeValueUnknown, got {bad2:?}"
    );
}

/// 12. `CalleeValueUnknown` fix for `prettyplease/src/attr.rs` (`let mut space = Self::nbsp as fn(&mut Self);
/// space(self); space = Self::space;`):
/// - POSITIVE: directly reassigned `mut` fn-pointer local where initializer and all assignments
///   are `FnDef`s passes cleanly.
/// - NEGATIVE 1: if any assignment stores a `&'static mut S` fn, calling with `&mut local_s`
///   MUST fail borrowck.
/// - NEGATIVE 2: if the local is mutably borrowed (`&mut space`), MUST refuse `CalleeValueUnknown`.
#[test]
fn prettyplease_reassigned_mut_fndef_local_soundness() {
    #[derive(Clone, Copy)]
    enum Case {
        Ok,
        BadStaticReassign,
        BadMutBorrowed,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let s_k = fx.strukt("S", 0, &[]);
        let st = fx.adt(s_k, &[]);
        let rms = fx.r(Mutbl::Mut, st);
        let unit = fx.unit();
        let fn_list = fx.list(&[rms, unit]);
        let fn_ty = fx.ty(PNode::FnPtr(fn_list, blaze_typeck::FnPtrHeader::RUST));
        let mk = fx.func("mk", 0, &[], st, Default::default());
        let f1 = fx.func("f1", 0, &[rms], unit, Default::default());
        let f2 = fx.func("f2", 0, &[rms], unit, Default::default());
        let need_static = fx.func("need_static", 0, &[rms], unit, Default::default());
        let caller = fx.func("caller", 0, &[], unit, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(s_k, 0);
        decls.func(mk, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: st, slots: &[] });
        decls.func(f1, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[rms], output: unit, slots: &[P0] });
        decls.func(f2, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[rms], output: unit, slots: &[P0] });
        decls.func(need_static, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[rms], output: unit, slots: &[Region::Static] });
        decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] });

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        with alloc = test_alloc() {
            world.adts.push((s_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
        }

        let mut b = Bb::new();
        let pmk = b.path(&["mk"]);
        let call_mk = b.call(pmk, &[]);
        let ps = b.bind_mut("s");
        let st_s = b.let_(ps, None, call_mk);
        let pspace = b.bind_mut("space");
        let pf1 = b.path(&["f1"]);
        let st_space = b.let_(pspace, Some(fn_ty), pf1);
        let root = match case {
            Case::Ok | Case::BadStaticReassign => {
                let lhs = b.local(pspace);
                let rhs = b.path(&[if matches!(case, Case::Ok) { "f2" } else { "need_static" }]);
                let asgn = assign_expr(&mut b, pspace, lhs, rhs);
                let st_asgn = b.semi(asgn);
                let lspace = b.local(pspace);
                let ls = b.local(ps);
                let bor = b.borrow(Mutbl::Mut, ls);
                let call = b.call(lspace, &[bor]);
                let st_call = b.semi(call);
                b.block(&[st_s, st_space, st_asgn, st_call], None)
            }
            Case::BadMutBorrowed => {
                let lspace0 = b.local(pspace);
                let mb = b.borrow(Mutbl::Mut, lspace0);
                let pr = b.bind("r");
                let st_r = b.let_(pr, None, mb);
                let lspace = b.local(pspace);
                let ls = b.local(ps);
                let bor = b.borrow(Mutbl::Mut, ls);
                let call = b.call(lspace, &[bor]);
                let st_call = b.semi(call);
                b.block(&[st_s, st_space, st_r, st_call], None)
            }
        };
        let mut view = b.view(caller, root);
        view.types = fx.t.view();
        region_fixture::run(&fx, &view, &*world, &decls, Plant::None)
    }

    let ok = crate::must_ok(run_case(Case::Ok), "POSITIVE: directly reassigned mut FnDef local lowers cleanly");
    assert!(ok.lines.is_empty(), "POSITIVE reassigned mut FnDef: {:?}", ok.lines);

    let bad_static = crate::must_ok(run_case(Case::BadStaticReassign), "NEGATIVE 1: lowers so borrowck enforces static reassignment");
    assert!(!bad_static.lines.is_empty(), "NEGATIVE 1: reassigned &'static mut S fn MUST fail borrowck");

    let bad_borrow = run_case(Case::BadMutBorrowed);
    assert!(
        matches!(bad_borrow, Err(Refusal { form: Form::CalleeValueUnknown, .. })),
        "NEGATIVE 2: mutably borrowed fn-ptr local MUST refuse CalleeValueUnknown, got {bad_borrow:?}"
    );
}

/// 13. `CalleeValueUnknown` fix for `grim` (`let m: Box<dyn Fn(&mut Doc)> = ...; m(&mut doc)`)
/// and `backtrace/src/backtrace/libunwind.rs` (`arg.cast::<&mut dyn FnMut(&Frame) -> bool>()`):
/// - POSITIVE 1: `WRITTEN_CALLABLE` with `WrittenRegion::Late(0)` on `let m: Box<dyn Fn(&mut S)>`
///   lowers cleanly and passes borrowck.
/// - NEGATIVE 1 (soundness): `WRITTEN_CALLABLE` with `WrittenRegion::Static` on
///   `let m: Box<dyn Fn(&'static mut S)>` enforces `'static` and catches `&mut local_s`.
/// - NEGATIVE 2 (soundness): `WrittenRegion::Named` refuses `CalleeValueUnknown`.
/// - NEGATIVE 3 (soundness): missing `WRITTEN_CALLABLE` record refuses `CalleeValueUnknown`
///   rather than silently assuming higher-ranked.
#[test]
fn written_callable_box_dyn_and_turbofish_cast_soundness() {
    use blaze_typeck::{ClosureParamRegion, WrittenRegion};

    #[derive(Clone, Copy)]
    enum Case {
        BoxDynHrOk,
        BoxDynStaticBad,
        BoxDynNamedRefuses,
        BoxDynMissingRefuses,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let s_k = fx.strukt("S", 0, &[]);
        let st = fx.adt(s_k, &[]);
        let rms = fx.r(Mutbl::Mut, st);
        let unit = fx.unit();
        let (fn_tr, fn_mut, fn_once) = add_fn_traits(&mut fx);
        let tup = fx.tuple(&[rms]);
        let tup_l = fx.list(&[tup]);
        let ex_fn = fx.ty(PNode::ExTrait(fn_tr, tup_l));
        let ex_out = fx.ty(PNode::ExProj { trait_: fn_once, name: Name::of("Output"), args: tup_l, term: unit });
        let dyn_preds = fx.list(&[ex_fn, ex_out]);
        let dyn_fn = fx.ty(PNode::Dynamic(dyn_preds));
        let box_k = fx.strukt("MyBox", 1, &[]);
        let box_dyn = fx.adt(box_k, &[dyn_fn]);
        let deref_tr = fx.tr("Deref", 1, Default::default(), &["Target"]);
        fx.lang(LangItem::Deref, deref_tr);
        let p0 = fx.param(0);
        let box_p0 = fx.adt(box_k, &[p0]);
        let box_deref = fx.imp("impl<T> Deref for MyBox<T>", 1, box_p0, Some((deref_tr, &[])), &[("Target", p0)], Default::default());
        fx.imp("impl FnOnce<(&mut S,)> for MyBox<dyn Fn(&mut S)>", 0, box_dyn, Some((fn_once, &[tup])), &[("Output", unit)], Default::default());
        fx.imp("impl FnMut<(&mut S,)> for MyBox<dyn Fn(&mut S)>", 0, box_dyn, Some((fn_mut, &[tup])), &[], Default::default());
        fx.imp("impl Fn<(&mut S,)> for MyBox<dyn Fn(&mut S)>", 0, box_dyn, Some((fn_tr, &[tup])), &[], Default::default());
        let mk = fx.func("mk", 0, &[], st, Default::default());
        let ptr_k = fx.strukt("RawArg", 0, &[]);
        let ptr_t = fx.adt(ptr_k, &[]);
        let cast_fn = fx.func("cast", 1, &[ptr_t], p0, Default::default());
        let caller = fx.func("caller", 0, &[ptr_t], unit, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(s_k, 0);
        decls.adt(box_k, 0);
        decls.adt(ptr_k, 0);
        decls.trait_(fn_tr, 0);
        decls.trait_(fn_mut, 0);
        decls.trait_(fn_once, 0);
        decls.alias(fn_once, "Output", 0);
        decls.trait_(deref_tr, 0);
        decls.alias(deref_tr, "Target", 0);
        decls.imp(box_deref, ImplHead { lifetimes: 0, outlives: &[], self_ty: box_p0, self_slots: &[], trait_ref: Some((deref_tr, &[], &[])) });
        decls.impl_assoc(box_deref, "Target", p0, &[]);
        decls.func(mk, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: st, slots: &[] });
        // `cast` returns `MyBox<dyn Fn(&mut S)>` with no declared callable root in its generic signature (opaque `T`).
        decls.func(cast_fn, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[ptr_t], output: p0, slots: &[] });
        decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[ptr_t], output: unit, slots: &[] });

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        with alloc = test_alloc() {
            world.adts.push((s_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.adts.push((box_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: true }));
            world.drop_args.push((box_k, &[false]));
            world.deref_impls.push((box_k, box_deref));
            world.fn_traits.extend_from_slice(&[fn_tr, fn_mut, fn_once]);
        }

        let mut b = Bb::new();
        let parg = b.param("arg");
        let pmk = b.path(&["mk"]);
        let call_mk = b.call(pmk, &[]);
        let ps = b.bind_mut("s");
        let st_s = b.let_(ps, None, call_mk);
        let larg = b.local(parg);
        let pcast = b.path_args("cast", &[box_dyn]);
        let cast_call = b.call(pcast, &[larg]);
        let pm = b.bind("m");
        let st_m = b.let_(pm, Some(box_dyn), cast_call);
        let lm = b.local(pm);
        let ls = b.local(ps);
        let bor = b.borrow(Mutbl::Mut, ls);
        let call_m = b.call(lm, &[bor]);
        let st_call = b.semi(call_m);
        let root = b.block(&[st_s, st_m, st_call], None);

        let mut view = b.view(caller, root);
        view.types = fx.t.view();
        let in0 = crate::must_some(ClosureParamRegion::push_step(ClosureParamRegion::ROOT, 0), "in0");
        let written_hr = [ClosureParamRegion { closure: cast_call, param: ClosureParamRegion::WRITTEN_CALLABLE, path: in0, own: 0, kind: WrittenRegion::Late(0) }];
        let written_static = [ClosureParamRegion { closure: cast_call, param: ClosureParamRegion::WRITTEN_CALLABLE, path: in0, own: 0, kind: WrittenRegion::Static }];
        let written_named = [ClosureParamRegion { closure: cast_call, param: ClosureParamRegion::WRITTEN_CALLABLE, path: in0, own: 0, kind: WrittenRegion::Named }];
        view.closure_param_regions = match case {
            Case::BoxDynHrOk => &written_hr,
            Case::BoxDynStaticBad => &written_static,
            Case::BoxDynNamedRefuses => &written_named,
            Case::BoxDynMissingRefuses => &[],
        };
        region_fixture::run(&fx, &view, &*world, &decls, Plant::None)
    }

    let ok = crate::must_ok(run_case(Case::BoxDynHrOk), "POSITIVE: WRITTEN_CALLABLE Late(0) on Box<dyn Fn(&mut S)> lowers cleanly");
    assert!(ok.lines.is_empty(), "POSITIVE Box<dyn Fn>: {:?}", ok.lines);

    let bad_static = crate::must_ok(run_case(Case::BoxDynStaticBad), "NEGATIVE 1: lowers so borrowck enforces &'static mut S");
    assert!(!bad_static.lines.is_empty(), "NEGATIVE 1: Box<dyn Fn(&'static mut S)> MUST reject &mut local_s");

    let bad_named = run_case(Case::BoxDynNamedRefuses);
    assert!(
        matches!(bad_named, Err(Refusal { form: Form::CalleeValueUnknown, .. })),
        "NEGATIVE 2: WrittenRegion::Named MUST refuse CalleeValueUnknown, got {bad_named:?}"
    );

    let bad_missing = run_case(Case::BoxDynMissingRefuses);
    assert!(
        matches!(bad_missing, Err(Refusal { form: Form::CalleeValueUnknown, .. })),
        "NEGATIVE 3: missing WRITTEN_CALLABLE record MUST refuse CalleeValueUnknown, got {bad_missing:?}"
    );
}

/// 14. `CalleeValueUnknown` fixes for `cexpr` (`impl Fn(I) -> IResult<I, O>` opaque with generic
/// type args) and `yoke` (`unsafe impl<'a> Yokeable<'a> for u8 { type Output = Self; fn transform_mut<F> }`
/// primitive `SelfShape::Uint(U8)`):
/// - POSITIVE 1 (`cexpr`): opaque `impl Fn(Param(0)) -> Param(0)` instantiated at `[&S]` relates
///   input `&S` to output `&S` cleanly.
/// - NEGATIVE 1 (`cexpr` soundness): mutating `s` while `r = op(&s)` is live MUST fail borrowck.
/// - POSITIVE 2 (`yoke`): `transform_mut<F: for<'b> FnOnce(&'b mut <u8 as Yokeable<'a>>::Output)>`
///   normalizes `Self::Output` via `SelfShape::Uint(U8)` and passes cleanly.
#[test]
fn opaque_fn_generic_type_args_and_primitive_self_shape_soundness() {
    // Part A: `cexpr` opaque `impl Fn(I) -> I` instantiated at `I = &S`.
    let run_opaque = |mutate_while_borrowed: bool| -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let s_k = fx.strukt("S", 0, &[]);
        let st = fx.adt(s_k, &[]);
        let rs = fx.r(Mutbl::Not, st);
        let rms = fx.r(Mutbl::Mut, st);
        let unit = fx.unit();
        let (fn_tr, fn_mut, fn_once) = add_fn_traits(&mut fx);
        let p0 = fx.param(0);
        let op_k = fx.opaque_key("ParserOpaque");
        let p0_l = fx.list(&[p0]);
        let op_head = fx.ty(PNode::Opaque(op_k, p0_l));
        let tup_p0 = fx.tuple(&[p0]);
        let op_fn_bound = fx.bound(fn_tr, &[op_head, tup_p0]);
        let op_out_bound = fx.proj(fn_once, &[op_head, tup_p0], "Output", p0);
        fx.set_opaque_bounds(op_k, [op_fn_bound, op_out_bound].into_iter().collect());
        let rs_l = fx.list(&[rs]);
        let op_rs = fx.ty(PNode::Opaque(op_k, rs_l));
        let mk = fx.func("mk", 0, &[], st, Default::default());
        let mk_parser = fx.func("mk_parser", 1, &[], op_head, Default::default());
        let use_s = fx.func("use_s", 0, &[rs], unit, Default::default());
        let mut_s = fx.func("mut_s", 0, &[rms], unit, Default::default());
        let caller = fx.func("caller", 0, &[], unit, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(s_k, 0);
        decls.trait_(fn_tr, 0);
        decls.trait_(fn_mut, 0);
        decls.trait_(fn_once, 0);
        decls.alias(fn_once, "Output", 0);
        decls.opaque(op_k, 0);
        let op_args_l = fx.list(&[op_head, tup_p0]);
        let ex_fn = fx.ty(PNode::ExTrait(fn_tr, op_args_l));
        let ex_out = fx.ty(PNode::ExProj { trait_: fn_once, name: Name::of("Output"), args: op_args_l, term: p0 });
        decls.opaque_clause(op_k, 0, 0, 0, ex_fn, &[]);
        decls.opaque_clause(op_k, 0, 1, 0, ex_out, &[]);
        decls.func(mk, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: st, slots: &[] });
        decls.func(mk_parser, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: op_head, slots: &[] });
        decls.func(use_s, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[rs], output: unit, slots: &[P0] });
        decls.func(mut_s, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[rms], output: unit, slots: &[P0] });
        decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] });

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        with alloc = test_alloc() {
            world.adts.push((s_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.fn_traits.extend_from_slice(&[fn_tr, fn_mut, fn_once]);
        }

        let mut b = Bb::new();
        let pmk = b.path(&["mk"]);
        let call_mk = b.call(pmk, &[]);
        let ps = b.bind_mut("s");
        let st_s = b.let_(ps, None, call_mk);
        let pmp = b.path_args("mk_parser", &[rs]);
        let call_mp = b.call(pmp, &[]);
        let pop = b.bind("op");
        let st_op = b.let_(pop, Some(op_rs), call_mp);
        let lop = b.local(pop);
        let ls = b.local(ps);
        let bor_s = b.borrow(Mutbl::Not, ls);
        let call_op = b.call(lop, &[bor_s]);
        let pr = b.bind("r");
        let st_r = b.let_(pr, None, call_op);
        let puse = b.path(&["use_s"]);
        let lr = b.local(pr);
        let call_use = b.call(puse, &[lr]);
        let st_use = b.semi(call_use);
        let root = if mutate_while_borrowed {
            let pmut = b.path(&["mut_s"]);
            let ls2 = b.local(ps);
            let bor_mut = b.borrow(Mutbl::Mut, ls2);
            let call_mut = b.call(pmut, &[bor_mut]);
            let st_mut = b.semi(call_mut);
            b.block(&[st_s, st_op, st_r, st_mut, st_use], None)
        } else {
            b.block(&[st_s, st_op, st_r, st_use], None)
        };
        let mut view = b.view(caller, root);
        view.types = fx.t.view();
        region_fixture::run(&fx, &view, &*world, &decls, Plant::None)
    };

    let op_ok = crate::must_ok(run_opaque(false), "POSITIVE 1: opaque impl Fn(I) -> I with I=&S lowers cleanly");
    assert!(op_ok.lines.is_empty(), "POSITIVE 1 opaque Fn(I) -> I: {:?}", op_ok.lines);

    let op_bad = crate::must_ok(run_opaque(true), "NEGATIVE 1: lowers so borrowck catches mutation while opaque return is live");
    assert!(!op_bad.lines.is_empty(), "NEGATIVE 1: mutating s while r = op(&s) is live MUST fail borrowck");

    // Part B: `yoke` `impl<'a> Yokeable<'a> for u8 { type Output = Self; fn transform_mut<F>(&'a mut self, f: F) where F: for<'b> FnOnce(&'b mut Self::Output) { f(self) } }`.
    let mut fx = Fx::new();
    let u8_ = fx.u8();
    let rm_u8 = fx.r(Mutbl::Mut, u8_);
    let unit = fx.unit();
    let yoke_tr = fx.tr("Yokeable", 1, Default::default(), &["Output"]);
    let (fn_tr, fn_mut, fn_once_tr) = add_fn_traits(&mut fx);
    let p0 = fx.param(0);
    let self_out = fx.alias(yoke_tr, "Output", &[u8_]);
    let rm_self_out = fx.r(Mutbl::Mut, self_out);
    let tup_out = fx.tuple(&[rm_self_out]);
    let yoke_imp = fx.imp("impl Yokeable for u8", 0, u8_, Some((yoke_tr, &[])), &[("Output", u8_)], Default::default());
    let f_bound = fx.bound(fn_once_tr, &[p0, tup_out]);
    let f_out_bound = fx.proj(fn_once_tr, &[p0, tup_out], "Output", unit);
    let transform_mut = fx.func("transform_mut", 1, &[rm_u8, p0], unit, [f_bound, f_out_bound].into_iter().collect());
    fx.finish();

    let mut decls = Decls::new();
    decls.trait_(yoke_tr, 1);
    decls.alias(yoke_tr, "Output", 1);
    decls.trait_(fn_tr, 0);
    decls.trait_(fn_mut, 0);
    decls.trait_(fn_once_tr, 0);
    decls.alias(fn_once_tr, "Output", 0);
    decls.imp(yoke_imp, ImplHead { lifetimes: 1, outlives: &[], self_ty: u8_, self_slots: &[], trait_ref: Some((yoke_tr, &[], &[P0])) });
    decls.impl_assoc(yoke_imp, "Output", u8_, &[]);
    decls.func(transform_mut, FnHead { lifetimes: 1, late: &[], outlives: &[], inputs: &[rm_u8, p0], output: unit, slots: &[P0] });
    let fn_once_l = fx.list(&[p0, tup_out]);
    let ex_fn_once = fx.ty(PNode::ExTrait(fn_once_tr, fn_once_l));
    decls.clause(transform_mut, 0, 1, ex_fn_once, &[Region::Late { binder: 0, var: 0 }, P0]);

    let mut world = Top100World::guarded();
    with alloc = test_alloc() {
        world.fn_traits.extend_from_slice(&[fn_tr, fn_mut, fn_once_tr]);
        world.trait_lts.push((yoke_tr, 1));
        world.alias_lts.push((yoke_tr, Name::of("Output"), 1));
        world.owner_trait_impls.push(crate::lower::OwnerTraitImpl {
            imp: yoke_imp,
            trait_: yoke_tr,
            generics: 0,
            self_shape: crate::SelfShape::Uint(blaze_typeck::UintTy::U8),
            is_enclosing: true,
        });
    }

    let mut b = Bb::new();
    let pself = b.param("self_val");
    let pf = b.param("f");
    let lf = b.local(pf);
    let lself = b.local(pself);
    let call_f = b.call(lf, &[lself]);
    let st = b.semi(call_f);
    let root = b.block(&[st], None);
    let yoke_ok = crate::must_ok(run_world(&fx, &b, transform_mut, root, &world, &decls), "POSITIVE 2: yoke primitive SelfShape::Uint(U8) lowers cleanly");
    assert!(yoke_ok.lines.is_empty(), "POSITIVE 2 yoke transform_mut: {:?}", yoke_ok.lines);
}

/// 11. Wave 24B (`toml@1.2.3+spec-1.1.0` `src/de/parser/dearray.rs::index`):
/// `impl<'i, I: SliceIndex<[Spanned<DeValue<'i>>]>> Index<I> for DeArray<'i>` delegating to
/// generic `Vec<T>::index` (`impl<T, I: SliceIndex<[T]>> Index<I> for Vec<T>`).
/// The callee's normalized alias `<Param(1) as SliceIndex<[Param(0)]>>::Output` has 0 syntactic
/// slots (`cur.slots.len() == 0`) with `Param(0)` bound in `impl_env` to `Spanned<DeValue<'?x>>`
/// (1 resolved slot), while the owner's normalized signature alias `<I as SliceIndex<[Spanned<DeValue<'i>>]>>::Output`
/// has 1 syntactic slot (`cand.slots.len() == 1`). Lockstep resolved matching equates the
/// resolved slots cleanly without demanding `I: 'a`.
/// - POSITIVE: `DeArray<'i>::index` checks cleanly with 0 findings.
/// - NEGATIVE 1: returning `&'b Self::Output` from `&'a DeArray<'i>` (unrelated `'a`, `'b`) MUST fail `UnprovenOutlives`.
/// - NEGATIVE 2: demanding `<I as SliceIndex<[Spanned<DeValue<'i>>]>>::Output: 'static` MUST fail `UnprovenOutlives`.
/// - NEGATIVE 3: delegating from `&'a DeArray<'j>` to return `&'a <DeArray<'i> as Index<I>>::Output`
///   (unrelated universal `'j` != `'i`) MUST fail `UnprovenOutlives`.
#[test]
fn wave24b_toml_dearray_index_resolved_alias_slot_match_soundness() {
    #[derive(Clone, Copy)]
    enum Case {
        DeArrayIndexOk,
        BadUnrelatedReturnLt,
        BadStaticOutlives,
        BadDifferentUniversalInnerLt,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let p0 = fx.param(0);
        let p1 = fx.param(1);
        let unit = fx.unit();

        let deval_k = fx.strukt("DeValue", 0, &[]);
        let deval = fx.adt(deval_k, &[]);
        let spanned_k = fx.strukt("Spanned", 1, &[("inner", p0)]);
        let spanned_deval = fx.adt(spanned_k, &[deval]);
        let vec_k = fx.strukt("MyVec", 1, &[("buf", p0)]);
        let vec_p0 = fx.adt(vec_k, &[p0]);
        let vec_spanned = fx.adt(vec_k, &[spanned_deval]);
        let dearray_k = fx.strukt("DeArray", 0, &[("items", vec_spanned)]);
        let dearray = fx.adt(dearray_k, &[]);

        let slice_p0 = fx.ty(PNode::Slice(p0));
        let slice_spanned = fx.ty(PNode::Slice(spanned_deval));
        let slice_idx_tr = fx.tr("SliceIndex", 2, Default::default(), &["Output"]);
        let index_tr = fx.tr("Index", 2, Default::default(), &["Output"]);

        // `impl<T, I: SliceIndex<[T]>> Index<I> for MyVec<T> { type Output = <I as SliceIndex<[T]>>::Output; }`
        let vec_idx_out = fx.alias(slice_idx_tr, "Output", &[p1, slice_p0]);
        let vec_self_out = fx.alias(index_tr, "Output", &[vec_p0, p1]);
        let ref_vec_p0 = fx.r(Mutbl::Not, vec_p0);
        let ref_vec_self_out = fx.r(Mutbl::Not, vec_self_out);
        let b_vec_slice_idx = fx.bound(slice_idx_tr, &[p1, slice_p0]);
        let imp_vec_index = fx.imp(
            "impl<T, I> Index<I> for MyVec<T>",
            2,
            vec_p0,
            Some((index_tr, &[p1])),
            &[("Output", vec_idx_out)],
            [b_vec_slice_idx].into_iter().collect(),
        );
        // `fn vec_index<'a, T, I: SliceIndex<[T]>>(v: &'a MyVec<T>, i: I) -> &'a <MyVec<T> as Index<I>>::Output`
        let vec_index_fn = fx.func("vec_index", 2, &[ref_vec_p0, p1], ref_vec_self_out, [b_vec_slice_idx].into_iter().collect());

        // `impl<'i, I: SliceIndex<[Spanned<DeValue<'i>>]>> Index<I> for DeArray<'i> { type Output = <I as SliceIndex<[Spanned<DeValue<'i>>]>>::Output; }`
        let dearray_idx_out = fx.alias(slice_idx_tr, "Output", &[p0, slice_spanned]);
        let dearray_self_out = fx.alias(index_tr, "Output", &[dearray, p0]);
        let ref_dearray = fx.r(Mutbl::Not, dearray);
        let ref_dearray_self_out = fx.r(Mutbl::Not, dearray_self_out);
        let b_dearray_slice_idx = fx.bound(slice_idx_tr, &[p0, slice_spanned]);
        let imp_dearray_index = fx.imp(
            "impl<'i, I> Index<I> for DeArray<'i>",
            1,
            dearray,
            Some((index_tr, &[p0])),
            &[("Output", dearray_idx_out)],
            [b_dearray_slice_idx].into_iter().collect(),
        );

        let ref_p0 = fx.r(Mutbl::Not, p0);
        let need_static_ref = fx.func("need_static_ref", 1, &[ref_p0], unit, Default::default());
        let ex_slice_args = fx.list(&[p0, slice_spanned]);
        let ex_slice_trait = fx.ty(PNode::ExTrait(slice_idx_tr, ex_slice_args));

        let caller = match case {
            Case::DeArrayIndexOk | Case::BadUnrelatedReturnLt => {
                fx.func("index", 1, &[ref_dearray, p0], ref_dearray_self_out, [b_dearray_slice_idx].into_iter().collect())
            }
            Case::BadStaticOutlives => {
                fx.func("index_static_bad", 1, &[ref_dearray, p0], unit, [b_dearray_slice_idx].into_iter().collect())
            }
            Case::BadDifferentUniversalInnerLt => {
                fx.func("index_diff_inner_bad", 1, &[ref_dearray, p0], ref_dearray_self_out, [b_dearray_slice_idx].into_iter().collect())
            }
        };
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(deval_k, 1);
        decls.adt(spanned_k, 0);
        decls.adt(vec_k, 0);
        decls.adt(dearray_k, 1);
        decls.field(dearray_k, 0, 0, vec_spanned, &[P0]);
        decls.trait_(slice_idx_tr, 0);
        decls.alias(slice_idx_tr, "Output", 0);
        decls.trait_(index_tr, 0);
        decls.alias(index_tr, "Output", 0);

        // `impl<T, I> Index<I> for MyVec<T>`: 0 lifetimes; `Output` col has 0 slots (T is Param(0)!).
        decls.imp(imp_vec_index, ImplHead { lifetimes: 0, outlives: &[], self_ty: vec_p0, self_slots: &[], trait_ref: Some((index_tr, &[p1], &[])) });
        decls.impl_assoc(imp_vec_index, "Output", vec_idx_out, &[]);
        decls.func(vec_index_fn, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_vec_p0, p1], output: ref_vec_self_out, slots: &[P0, P0] });

        // `impl<'i, I> Index<I> for DeArray<'i>`: 1 lifetime `'i`; `Output` col has 1 slot `[P0]`!
        decls.imp(
            imp_dearray_index,
            ImplHead { lifetimes: 1, outlives: &[], self_ty: dearray, self_slots: &[P0], trait_ref: Some((index_tr, &[p0], &[])) },
        );
        decls.impl_assoc(imp_dearray_index, "Output", dearray_idx_out, &[P0]);

        decls.func(
            need_static_ref,
            FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[ref_p0], output: unit, slots: &[Region::Static] },
        );

        match case {
            Case::DeArrayIndexOk => {
                // `fn index<'i, 'a>(&'a DeArray<'i>, I) -> &'a <DeArray<'i> as Index<I>>::Output`
                decls.func(
                    caller,
                    FnHead { lifetimes: 2, late: &[1], outlives: &[], inputs: &[ref_dearray, p0], output: ref_dearray_self_out, slots: &[P1, P0, P1, P0] },
                );
                decls.clause(caller, 0, 0, ex_slice_trait, &[P0]);
            }
            Case::BadUnrelatedReturnLt => {
                // `fn index<'i, 'a, 'b>(&'a DeArray<'i>, I) -> &'b <DeArray<'i> as Index<I>>::Output`
                decls.func(
                    caller,
                    FnHead { lifetimes: 3, late: &[1, 2], outlives: &[], inputs: &[ref_dearray, p0], output: ref_dearray_self_out, slots: &[P1, P0, P2, P0] },
                );
                decls.clause(caller, 0, 0, ex_slice_trait, &[P0]);
            }
            Case::BadStaticOutlives => {
                // `fn index_static_bad<'i, 'a>(&'a DeArray<'i>, I)` calling `need_static_ref(vec_index(&self.items, i))`
                decls.func(
                    caller,
                    FnHead { lifetimes: 2, late: &[1], outlives: &[], inputs: &[ref_dearray, p0], output: unit, slots: &[P1, P0] },
                );
                decls.clause(caller, 0, 0, ex_slice_trait, &[P0]);
            }
            Case::BadDifferentUniversalInnerLt => {
                // `fn index_diff_inner_bad<'i, 'j, 'a>(&'a DeArray<'j>, I) -> &'a <DeArray<'i> as Index<I>>::Output`
                // `'j` and `'i` are distinct universal lifetimes, so `DeArray<'j>`'s `items` MUST NOT match `DeArray<'i>`.
                decls.func(
                    caller,
                    FnHead { lifetimes: 3, late: &[2], outlives: &[], inputs: &[ref_dearray, p0], output: ref_dearray_self_out, slots: &[P2, P1, P2, P0] },
                );
                decls.clause(caller, 0, 0, ex_slice_trait, &[P0]);
            }
        }

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        const CO: [Variance; 1] = [Variance::Co];
        with alloc = test_alloc() {
            world.variances.push((deval_k, &CO));
            world.variances.push((spanned_k, &CO));
            world.variances.push((vec_k, &CO));
            world.variances.push((dearray_k, &CO));
            world.adts.push((deval_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
            world.adts.push((spanned_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.adts.push((vec_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.adts.push((dearray_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
            world.field_counts.push((dearray_k, 1));
            world.owner_trait_impls.push(crate::lower::OwnerTraitImpl {
                imp: imp_dearray_index,
                trait_: index_tr,
                generics: 1,
                self_shape: crate::SelfShape::Adt(dearray_k),
                is_enclosing: true,
            });
        }

        let mut b = Bb::new();
        let pself = b.param("self_val");
        let pidx = b.param("index");
        let lself = b.local(pself);
        let deref_self = b.deref_expr(lself);
        let items_f = b.field_expr(deref_self, "items");
        let bor_items = b.borrow(Mutbl::Not, items_f);
        let lidx = b.local(pidx);
        let pf = b.path(&["vec_index"]);
        let call = b.call(pf, &[bor_items, lidx]);
        let root = match case {
            Case::DeArrayIndexOk | Case::BadUnrelatedReturnLt | Case::BadDifferentUniversalInnerLt => b.block(&[], Some(call)),
            Case::BadStaticOutlives => {
                let ps = b.path(&["need_static_ref"]);
                let c2 = b.call(ps, &[call]);
                let st = b.semi(c2);
                b.block(&[st], None)
            }
        };
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    let ok = crate::must_ok(run_case(Case::DeArrayIndexOk), "POSITIVE: toml DeArray<'i>::index must check cleanly via resolved lockstep alias match");
    assert!(ok.lines.is_empty(), "POSITIVE DeArray::index: {:?}", ok.lines);

    let bad_ret = crate::must_ok(run_case(Case::BadUnrelatedReturnLt), "NEGATIVE 1: unrelated return lifetime lowers and reports UnprovenOutlives");
    assert!(
        bad_ret.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE 1 unrelated return lifetime: {:?}",
        bad_ret.lines
    );

    let bad_static = crate::must_ok(run_case(Case::BadStaticOutlives), "NEGATIVE 2: static requirement on &'a I::Output lowers and reports UnprovenOutlives");
    assert!(
        bad_static.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE 2 static outlives: {:?}",
        bad_static.lines
    );

    let bad_diff = crate::must_ok(run_case(Case::BadDifferentUniversalInnerLt), "NEGATIVE 3: distinct universal inner lifetime lowers and reports UnprovenOutlives");
    assert!(
        bad_diff.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE 3 distinct universal inner lifetime: {:?}",
        bad_diff.lines
    );
}

/// 12. Wave 24B (`syn@3.0.10` `src/punctuated.rs::empty_punctuated_iter_mut` shape):
/// Return-position `IterMut<'a, T>` where `struct IterMut<'a, T: 'a>` declares `T: 'a` implies
/// `T: 'a` on `empty_punctuated_iter_mut<'a, T>() -> IterMut<'a, T>` even when
/// `Facts::implied_bounds()` is `None` (through `adt_implied_param_bounds`), while rejecting
/// `T: 'static` and rejecting an unbounded `IterMutUnbounded<'a, T>`.
#[test]
fn wave24b_syn_iter_mut_adt_return_implied_outlives_soundness() {
    #[derive(Clone, Copy)]
    enum Case {
        IterMutReturnOk,
        IterMutReturnBadStatic,
        IterMutUnboundedBad,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let p0 = fx.param(0);
        let unit = fx.unit();
        let u8t = fx.u8();
        let ru8 = fx.r(Mutbl::Not, u8t);

        let iter_mut_k = fx.strukt("IterMut", 1, &[]);
        let iter_mut_t = fx.adt(iter_mut_k, &[p0]);
        let iter_unbounded_k = fx.strukt("IterMutUnbounded", 1, &[]);
        let iter_unbounded_t = fx.adt(iter_unbounded_k, &[p0]);

        let mk_iter = fx.func("mk_iter", 1, &[], iter_mut_t, Default::default());
        let mk_unbounded = fx.func("mk_unbounded", 1, &[], iter_unbounded_t, Default::default());
        let need_static = fx.func("need_static", 1, &[p0], unit, Default::default());

        let caller = match case {
            Case::IterMutReturnOk => fx.func("empty_punctuated_iter_mut", 1, &[], iter_mut_t, Default::default()),
            Case::IterMutReturnBadStatic => fx.func("empty_punctuated_bad_static", 1, &[p0], iter_mut_t, Default::default()),
            Case::IterMutUnboundedBad => fx.func("empty_unbounded_bad", 1, &[ru8], iter_unbounded_t, Default::default()),
        };
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(iter_mut_k, 1);
        // `struct IterMut<'a, T: 'a>` declares `T: 'a` on the ADT head.
        decls.opaque_clause(iter_mut_k, 1, 0, 0, p0, &[]);
        decls.opaque_outlives(iter_mut_k, 1, 0, P0);

        decls.adt(iter_unbounded_k, 1);

        // `fn mk_iter<'a, T: 'a>() -> IterMut<'a, T>`
        decls.func(mk_iter, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[], output: iter_mut_t, slots: &[P0] });
        decls.clause(mk_iter, 0, 0, p0, &[]);
        decls.type_outlives(mk_iter, 0, P0);

        // `fn mk_unbounded<'a, T: 'a>() -> IterMutUnbounded<'a, T>`
        decls.func(mk_unbounded, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[], output: iter_unbounded_t, slots: &[P0] });
        decls.clause(mk_unbounded, 0, 0, p0, &[]);
        decls.type_outlives(mk_unbounded, 0, P0);

        decls.func(need_static, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[p0], output: unit, slots: &[] });
        decls.clause(need_static, 0, 0, p0, &[]);
        decls.type_outlives(need_static, 0, Region::Static);

        match case {
            Case::IterMutReturnOk => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[], output: iter_mut_t, slots: &[P0] });
            }
            Case::IterMutReturnBadStatic => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[p0], output: iter_mut_t, slots: &[P0] });
            }
            Case::IterMutUnboundedBad => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ru8], output: iter_unbounded_t, slots: &[P0, P0] });
            }
        }

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        const CO2: [Variance; 2] = [Variance::Co, Variance::Co];
        with alloc = test_alloc() {
            world.adts.push((iter_mut_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
            world.adts.push((iter_unbounded_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
            world.variances.push((iter_mut_k, &CO2));
            world.variances.push((iter_unbounded_k, &CO2));
            world.drop_args.push((iter_mut_k, &[false]));
            world.drop_args.push((iter_unbounded_k, &[false]));
        }

        let mut b = Bb::new();
        let b_p0 = b.ty(PNode::Param(0));
        let root = match case {
            Case::IterMutReturnOk => {
                let pf = b.path_args("mk_iter", &[b_p0]);
                let c = b.call(pf, &[]);
                b.block(&[], Some(c))
            }
            Case::IterMutReturnBadStatic => {
                let px = b.param("x");
                let lx = b.local(px);
                let ps = b.path(&["need_static"]);
                let cs = b.call(ps, &[lx]);
                let st = b.semi(cs);
                let pf = b.path_args("mk_iter", &[b_p0]);
                let c = b.call(pf, &[]);
                b.block(&[st], Some(c))
            }
            Case::IterMutUnboundedBad => {
                let _pr = b.param("r");
                let pf = b.path_args("mk_unbounded", &[b_p0]);
                let c = b.call(pf, &[]);
                b.block(&[], Some(c))
            }
        };
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    let ok = crate::must_ok(run_case(Case::IterMutReturnOk), "POSITIVE: IterMut<'a, T: 'a> return type implies T: 'a");
    assert!(ok.lines.is_empty(), "POSITIVE syn empty_punctuated_iter_mut: {:?}", ok.lines);

    let bad_static = crate::must_ok(run_case(Case::IterMutReturnBadStatic), "NEGATIVE 1: IterMut<'a, T: 'a> must NOT imply T: 'static");
    assert!(
        bad_static.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE 1 IterMut static: {:?}",
        bad_static.lines
    );

    let bad_unbounded = crate::must_ok(run_case(Case::IterMutUnboundedBad), "NEGATIVE 2: IterMutUnbounded<'a, T> without T: 'a must fail UnprovenOutlives");
    assert!(
        bad_unbounded.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE 2 IterMutUnbounded: {:?}",
        bad_unbounded.lines
    );
}

/// 13. Wave 24B unified supertrait outlives & RFC 1214 implied bounds (`param_outlives.rs`):
/// - POSITIVE 1: `U: Any` (`trait Any: 'static`) proves `U: 'static`.
/// - POSITIVE 2: `U: Sub<'a>` (`trait Sub<'x>: Base<'x>`, `trait Base<'y>: 'y`) proves `U: 'a`.
/// - POSITIVE 3: compound `where Boxed<U>: Any` proves `U: 'static`.
/// - POSITIVE 4: `&'a fn(U)` and `&'a for<'x> fn(&'x U)` imply `U: 'a` (without `Facts::implied_bounds`).
/// - POSITIVE 5: `dyn IterTrait<Item = &'a mut T> + 'a` implies `T: 'a` via `ExProj` (without `Facts::implied_bounds`).
/// - POSITIVE 6: transitive struct ADT `Outer<'a, T>(Inner<'a, T>)` where `Inner<'a, T>(&'a T)` implies `T: 'a`.
/// - NEGATIVE 1: `U: Plain` (no `: 'static`) demanding `U: 'static` MUST fail `UnprovenOutlives`.
/// - NEGATIVE 2: `for<'x> fn(&'x U)` (no outer `&'a`) demanding `U: 'a` MUST fail `UnprovenOutlives`.
/// - NEGATIVE 3: `&'a dyn PlainTrait<U> + 'a` MUST NOT leak `'a` into `U` and MUST fail `UnprovenOutlives`.
/// - NEGATIVE 4: transitive `Outer<'a, T>` demanding `T: 'static` MUST fail `UnprovenOutlives`.
#[test]
fn wave24b_supertrait_any_and_rfc1214_fn_ptr_dyn_transitive_adt_soundness() {
    #[derive(Clone, Copy)]
    enum Case {
        AnyStaticOk,
        TransitiveSuperLtOk,
        CompoundSelfAnyOk,
        FnPtrImpliedOk,
        HrtbFnPtrOuterRefOk,
        DynExProjImpliedOk,
        TransitiveAdtImpliedOk,
        PlainTraitBadStatic,
        HrtbFnPtrNoOuterBad,
        RefDynDoesNotLeakBad,
        TransitiveAdtBadStatic,
    }

    fn run_case(case: Case) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let p0 = fx.param(0);
        let unit = fx.unit();
        let u8t = fx.u8();
        let ru8 = fx.r(Mutbl::Not, u8t);
        let rp0 = fx.r(Mutbl::Not, p0);
        let rmp0 = fx.r(Mutbl::Mut, p0);

        let any_tr = fx.tr("Any", 1, Default::default(), &[]);
        let plain_tr = fx.tr("Plain", 1, Default::default(), &[]);
        let base_tr = fx.tr("BaseLt", 1, Default::default(), &[]);
        let sub_tr = fx.tr("SubLt", 1, Default::default(), &[]);
        let iter_tr = fx.tr("IterTr", 1, Default::default(), &["Item"]);
        let plain_gen_tr = fx.tr("PlainGen", 2, Default::default(), &[]);

        let boxed_k = fx.strukt("Boxed", 1, &[("val", p0)]);
        let boxed_p0 = fx.adt(boxed_k, &[p0]);
        let inner_k = fx.strukt("Inner", 1, &[("r", rp0)]);
        let inner_p0 = fx.adt(inner_k, &[p0]);
        let outer_k = fx.strukt("Outer", 1, &[("inner", inner_p0)]);
        let outer_p0 = fx.adt(outer_k, &[p0]);

        let fn_u_list = fx.list(&[p0, unit]);
        let fn_u = fx.ty(PNode::FnPtr(fn_u_list, blaze_typeck::FnPtrHeader::RUST));
        let ref_fn_u = fx.r(Mutbl::Not, fn_u);
        let fn_ref_u_list = fx.list(&[rp0, unit]);
        let fn_ref_u = fx.ty(PNode::FnPtr(fn_ref_u_list, blaze_typeck::FnPtrHeader::RUST));
        let ref_fn_ref_u = fx.r(Mutbl::Not, fn_ref_u);

        let ex_iter_trait = fx.ty(PNode::ExTrait(iter_tr, blaze_typeck::List::EMPTY));
        let ex_iter_proj = fx.ty(PNode::ExProj { trait_: iter_tr, name: Name::of("Item"), args: blaze_typeck::List::EMPTY, term: rmp0 });
        let dyn_iter_list = fx.list(&[ex_iter_trait, ex_iter_proj]);
        let dyn_iter = fx.ty(PNode::Dynamic(dyn_iter_list));
        let ref_dyn_iter = fx.r(Mutbl::Not, dyn_iter);

        let plain_gen_args = fx.list(&[p0]);
        let ex_plain_gen = fx.ty(PNode::ExTrait(plain_gen_tr, plain_gen_args));
        let dyn_plain_list = fx.list(&[ex_plain_gen]);
        let dyn_plain = fx.ty(PNode::Dynamic(dyn_plain_list));
        let ref_dyn_plain = fx.r(Mutbl::Not, dyn_plain);

        let need_static = fx.func("need_static", 1, &[p0], unit, Default::default());
        let need_a = fx.func("need_a", 1, &[ru8, p0], ru8, Default::default());

        let self_l = fx.list(&[p0]);
        let boxed_l = fx.list(&[boxed_p0]);
        let ex_any_p0 = fx.ty(PNode::ExTrait(any_tr, self_l));
        let ex_any_boxed = fx.ty(PNode::ExTrait(any_tr, boxed_l));
        let ex_plain_p0 = fx.ty(PNode::ExTrait(plain_tr, self_l));
        let ex_base_p0 = fx.ty(PNode::ExTrait(base_tr, self_l));
        let ex_sub_p0 = fx.ty(PNode::ExTrait(sub_tr, self_l));

        let caller = match case {
            Case::AnyStaticOk => fx.func("any_ok", 1, &[p0], unit, Default::default()),
            Case::TransitiveSuperLtOk => fx.func("sub_lt_ok", 1, &[ru8, p0], ru8, Default::default()),
            Case::CompoundSelfAnyOk => fx.func("compound_any_ok", 1, &[p0], unit, Default::default()),
            Case::FnPtrImpliedOk => fx.func("fn_ptr_ok", 1, &[ref_fn_u, ru8, p0], ru8, Default::default()),
            Case::HrtbFnPtrOuterRefOk => fx.func("hrtb_fn_ptr_ok", 1, &[ref_fn_ref_u, ru8, p0], ru8, Default::default()),
            Case::DynExProjImpliedOk => fx.func("dyn_proj_ok", 1, &[ref_dyn_iter, ru8, p0], ru8, Default::default()),
            Case::TransitiveAdtImpliedOk => fx.func("trans_adt_ok", 1, &[outer_p0, ru8, p0], ru8, Default::default()),
            Case::PlainTraitBadStatic => fx.func("plain_bad", 1, &[p0], unit, Default::default()),
            Case::HrtbFnPtrNoOuterBad => fx.func("hrtb_no_outer_bad", 1, &[fn_ref_u, ru8, p0], ru8, Default::default()),
            Case::RefDynDoesNotLeakBad => fx.func("ref_dyn_bad", 1, &[ref_dyn_plain, ru8, p0], ru8, Default::default()),
            Case::TransitiveAdtBadStatic => fx.func("trans_adt_bad_static", 1, &[outer_p0, p0], unit, Default::default()),
        };
        fx.finish();

        let mut decls = Decls::new();
        decls.trait_(any_tr, 0);
        decls.trait_(plain_tr, 0);
        decls.trait_(base_tr, 1);
        decls.trait_(sub_tr, 1);
        decls.trait_(iter_tr, 0);
        decls.alias(iter_tr, "Item", 0);
        decls.trait_(plain_gen_tr, 0);
        decls.adt(boxed_k, 0);
        decls.adt(inner_k, 1);
        decls.adt(outer_k, 1);
        decls.field(inner_k, 0, 0, rp0, &[P0]);
        decls.field(outer_k, 0, 0, inner_p0, &[P0]);

        // `trait Any: 'static` (filed via `opaque_clause` + `opaque_outlives` on trait head).
        decls.opaque_clause(any_tr, 0, 0, 0, p0, &[]);
        decls.opaque_outlives(any_tr, 0, 0, Region::Static);
        // `trait BaseLt<'y>: 'y` and `trait SubLt<'x>: BaseLt<'x>`.
        decls.opaque_clause(base_tr, 1, 0, 0, p0, &[]);
        decls.opaque_outlives(base_tr, 1, 0, P0);
        decls.opaque_clause(sub_tr, 1, 0, 0, ex_base_p0, &[P0]);

        decls.func(need_static, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[p0], output: unit, slots: &[] });
        decls.clause(need_static, 0, 0, p0, &[]);
        decls.type_outlives(need_static, 0, Region::Static);

        decls.func(need_a, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ru8, p0], output: ru8, slots: &[P0, P0] });
        decls.clause(need_a, 0, 0, p0, &[]);
        decls.type_outlives(need_a, 0, P0);

        match case {
            Case::AnyStaticOk => {
                decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[p0], output: unit, slots: &[] });
                decls.clause(caller, 0, 0, ex_any_p0, &[]);
            }
            Case::TransitiveSuperLtOk => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ru8, p0], output: ru8, slots: &[P0, P0] });
                decls.clause(caller, 0, 0, ex_sub_p0, &[P0]);
            }
            Case::CompoundSelfAnyOk => {
                decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[p0], output: unit, slots: &[] });
                decls.clause(caller, 0, 0, ex_any_boxed, &[]);
            }
            Case::FnPtrImpliedOk => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_fn_u, ru8, p0], output: ru8, slots: &[P0, P0, P0] });
            }
            Case::HrtbFnPtrOuterRefOk => {
                decls.func(
                    caller,
                    FnHead {
                        lifetimes: 1,
                        late: &[0],
                        outlives: &[],
                        inputs: &[ref_fn_ref_u, ru8, p0],
                        output: ru8,
                        slots: &[P0, Region::Late { binder: 0, var: 0 }, P0, P0],
                    },
                );
            }
            Case::DynExProjImpliedOk => {
                // `f: &'a (dyn IterTr<Item = &'a mut T> + 'a)` -> slots: `[P0 (ref), P0 (obj), P0 (&mut T)]`
                decls.func(
                    caller,
                    FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_dyn_iter, ru8, p0], output: ru8, slots: &[P0, P0, P0, P0, P0] },
                );
            }
            Case::TransitiveAdtImpliedOk => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[outer_p0, ru8, p0], output: ru8, slots: &[P0, P0, P0] });
            }
            Case::PlainTraitBadStatic => {
                decls.func(caller, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[p0], output: unit, slots: &[] });
                decls.clause(caller, 0, 0, ex_plain_p0, &[]);
            }
            Case::HrtbFnPtrNoOuterBad => {
                decls.func(
                    caller,
                    FnHead {
                        lifetimes: 1,
                        late: &[0],
                        outlives: &[],
                        inputs: &[fn_ref_u, ru8, p0],
                        output: ru8,
                        slots: &[Region::Late { binder: 0, var: 0 }, P0, P0],
                    },
                );
            }
            Case::RefDynDoesNotLeakBad => {
                // `f: &'a (dyn PlainGen<U> + 'a)` -> slots: `[P0 (ref), P0 (obj)]`
                decls.func(
                    caller,
                    FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_dyn_plain, ru8, p0], output: ru8, slots: &[P0, P0, P0, P0] },
                );
            }
            Case::TransitiveAdtBadStatic => {
                decls.func(caller, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[outer_p0, p0], output: unit, slots: &[P0] });
            }
        }

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        const CO1: [Variance; 1] = [Variance::Co];
        const CO2: [Variance; 2] = [Variance::Co, Variance::Co];
        with alloc = test_alloc() {
            world.adts.push((boxed_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.adts.push((inner_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
            world.adts.push((outer_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
            world.variances.push((boxed_k, &CO1));
            world.variances.push((inner_k, &CO2));
            world.variances.push((outer_k, &CO2));
            world.drop_args.push((boxed_k, &[false]));
            world.drop_args.push((inner_k, &[false]));
            world.drop_args.push((outer_k, &[false]));
            world.field_counts.push((inner_k, 1));
            world.field_counts.push((outer_k, 1));
            world.trait_lts.push((iter_tr, 0));
            world.alias_lts.push((iter_tr, Name::of("Item"), 0));
            world.trait_lts.push((plain_gen_tr, 0));
        }

        let mut b = Bb::new();
        let root = match case {
            Case::AnyStaticOk | Case::CompoundSelfAnyOk | Case::PlainTraitBadStatic => {
                let pu = b.param("u");
                let lu = b.local(pu);
                let pf = b.path(&["need_static"]);
                let c = b.call(pf, &[lu]);
                let st = b.semi(c);
                b.block(&[st], None)
            }
            Case::TransitiveSuperLtOk => {
                let pr = b.param("r");
                let pu = b.param("u");
                let lr = b.local(pr);
                let lu = b.local(pu);
                let pf = b.path(&["need_a"]);
                let c = b.call(pf, &[lr, lu]);
                b.block(&[], Some(c))
            }
            Case::FnPtrImpliedOk
            | Case::HrtbFnPtrOuterRefOk
            | Case::DynExProjImpliedOk
            | Case::TransitiveAdtImpliedOk
            | Case::HrtbFnPtrNoOuterBad
            | Case::RefDynDoesNotLeakBad => {
                let _p_sig = b.param("sig");
                let pr = b.param("r");
                let pu = b.param("u");
                let lr = b.local(pr);
                let lu = b.local(pu);
                let pf = b.path(&["need_a"]);
                let c = b.call(pf, &[lr, lu]);
                b.block(&[], Some(c))
            }
            Case::TransitiveAdtBadStatic => {
                let _p_sig = b.param("sig");
                let pu = b.param("u");
                let lu = b.local(pu);
                let pf = b.path(&["need_static"]);
                let c = b.call(pf, &[lu]);
                let st = b.semi(c);
                b.block(&[st], None)
            }
        };
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    for (name, case) in [
        ("Any -> 'static", Case::AnyStaticOk),
        ("Sub<'a>: Base<'a>: 'a", Case::TransitiveSuperLtOk),
        ("compound Boxed<U>: Any -> U: 'static", Case::CompoundSelfAnyOk),
        ("&'a fn(U) -> U: 'a", Case::FnPtrImpliedOk),
        ("&'a for<'x> fn(&'x U) -> U: 'a", Case::HrtbFnPtrOuterRefOk),
        ("dyn IterTr<Item = &'a mut T> + 'a -> T: 'a", Case::DynExProjImpliedOk),
        ("transitive Outer<'a, T>(Inner<'a, T>) -> T: 'a", Case::TransitiveAdtImpliedOk),
    ] {
        let ok = run_case(case).unwrap_or_else(|e| panic!("POSITIVE {name}: refused {e:?}"));
        assert!(ok.lines.is_empty(), "POSITIVE {name}: {:?}", ok.lines);
    }

    // NEGATIVE 1: `U: Plain` (no `: 'static` supertrait) must NOT pass `need_static` (either
    // refuses with `ParamOutlivesUnread` for an unresolved trait bound or fails `UnprovenOutlives`).
    match run_case(Case::PlainTraitBadStatic) {
        Err(Refusal { form: Form::ParamOutlivesUnread { param: 0 }, .. }) => {}
        Ok(bad) if bad.lines.iter().any(|l| l.contains("UnprovenOutlives")) => {}
        other => panic!("NEGATIVE Plain trait (no 'static) must fail or refuse ParamOutlivesUnread, got {other:?}"),
    }

    for (name, case) in [
        ("for<'x> fn(&'x U) without outer ref -> UnprovenOutlives", Case::HrtbFnPtrNoOuterBad),
        ("&'a dyn PlainGen<U> + 'a must NOT leak 'a into U -> UnprovenOutlives", Case::RefDynDoesNotLeakBad),
        ("transitive Outer<'a, T> demanding T: 'static -> UnprovenOutlives", Case::TransitiveAdtBadStatic),
    ] {
        let bad = run_case(case).unwrap_or_else(|e| panic!("NEGATIVE {name}: refused {e:?}"));
        assert!(
            bad.lines.iter().any(|l| l.contains("UnprovenOutlives")),
            "NEGATIVE {name}: expected UnprovenOutlives, got {:?}",
            bad.lines
        );
    }
}

/// 13. Wave 26C (Fix D1, `combine@4.6.10`): tuple-parameter fn-pointer callable `(pair.0)(x)`
/// where `pair: &mut (fn(&'a u8) -> &'a u8, fn(&'b u8) -> &'b u8)`.
/// - POSITIVE: `(pair.0)(x)` returning `&'a u8` extracts element 0's exact region slice `[P0, P0]`
///   and checks cleanly with 0 findings.
/// - NEGATIVE: returning `&'b u8` from `(pair.0)(x)` MUST report `UnprovenOutlives` (proving
///   element 0's `'a` is never confused with element 1's `'b`).
#[test]
fn wave26c_combine_tuple_param_callable_and_soundness() {
    fn run_case(ret_b: bool) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let ru8 = fx.r(Mutbl::Not, u8_);
        let fn_ru8_l = fx.list(&[ru8, ru8]);
        let fn_ru8 = fx.ty(PNode::FnPtr(fn_ru8_l, blaze_typeck::FnPtrHeader::RUST));
        let pair_ty = fx.tuple(&[fn_ru8, fn_ru8]);
        let rmut_pair = fx.r(Mutbl::Mut, pair_ty);
        let caller = fx.func("call_tuple_fn", 0, &[rmut_pair, ru8], ru8, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        let ret_slot = if ret_b { P1 } else { P0 };
        // `fn call_tuple_fn<'a, 'b, 'c>(pair: &'c mut (fn(&'a u8) -> &'a u8, fn(&'b u8) -> &'b u8), x: &'a u8) -> &'ret u8`
        decls.func(
            caller,
            FnHead {
                lifetimes: 3,
                late: &[0, 1, 2],
                outlives: &[],
                inputs: &[rmut_pair, ru8],
                output: ru8,
                slots: &[P2, P0, P0, P1, P1, P0, ret_slot],
            },
        );

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);

        let mut b = Bb::new();
        let p_pair = b.param("pair");
        let p_x = b.param("x");
        let l_pair = b.local(p_pair);
        let deref_pair = b.deref_expr(l_pair);
        let elem0 = b.field_expr(deref_pair, "0");
        b.exprs[elem0.ix()] = blaze_typeck::Expr::TupleField { base: deref_pair, index: 0 };
        let l_x = b.local(p_x);
        let call = b.call(elem0, &[l_x]);
        let root = b.block(&[], Some(call));
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    let ok = crate::must_ok(run_case(false), "POSITIVE (combine): (pair.0)(x) must lower cleanly");
    assert!(ok.lines.is_empty(), "POSITIVE (combine): expected 0 findings, got {:?}", ok.lines);

    let bad = crate::must_ok(run_case(true), "NEGATIVE (combine): returning &'b from elem0 (&'a) must lower and report error");
    assert!(
        bad.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE (combine): expected UnprovenOutlives when returning &'b from elem0 (&'a), got {:?}",
        bad.lines
    );
}

/// 14. Wave 26C (Fix D2, `equator@0.6.0`): generic ADT field callable `(vtable.lhs)(x)` through
/// `vtable: &'static <Wrap<'a, 'b> as Expr>::VTable` where `type VTable = VTab<fn_b, fn_a, fn_b>`
/// and `VTab<C, L, R>::lhs: L` (`Param(1)`).
/// - POSITIVE: `(vtable.lhs)(x)` returning `&'a u8` extracts `VTab`'s arg 1 (`fn(&'a u8) -> &'a u8`)
///   and checks cleanly with 0 findings.
/// - NEGATIVE 1: returning `&'b u8` from `(vtable.lhs)(x)` MUST report `UnprovenOutlives` (proving
///   `lhs` is never confused with `cmp`/`rhs`).
/// - NEGATIVE 2: mismatched impl `self_col.ty()` (`OtherWrap` instead of `Wrap`) MUST refuse
///   `Form::CalleeValueUnknown` rather than extracting another impl's `VTable`.
#[test]
fn wave26c_equator_vtable_adt_param_callable_and_soundness() {
    #[derive(Clone, Copy)]
    enum Mode {
        Ok,
        BadRetB,
        BadSelfMismatch,
    }

    fn run_case(mode: Mode) -> Result<Run, Refusal> {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let ru8 = fx.r(Mutbl::Not, u8_);
        let fn_ru8_l = fx.list(&[ru8, ru8]);
        let fn_ru8 = fx.ty(PNode::FnPtr(fn_ru8_l, blaze_typeck::FnPtrHeader::RUST));
        let p0 = fx.param(0);
        let p1 = fx.param(1);
        let p2 = fx.param(2);

        let wrap_k = fx.strukt("Wrap", 0, &[("a", ru8), ("b", ru8)]);
        let wrap_ty = fx.adt(wrap_k, &[]);
        let other_k = fx.strukt("OtherWrap", 0, &[("a", ru8), ("b", ru8)]);
        let other_ty = fx.adt(other_k, &[]);
        let vtab_k = fx.strukt("VTab", 3, &[("cmp", p0), ("lhs", p1), ("rhs", p2)]);
        let vtab_fns = fx.adt(vtab_k, &[fn_ru8, fn_ru8, fn_ru8]);

        let expr_tr = fx.tr("Expr", 1, Default::default(), &["VTable"]);
        let imp_expr = fx.imp("impl Expr for Wrap", 0, wrap_ty, Some((expr_tr, &[])), &[("VTable", vtab_fns)], Default::default());
        let alias_vtable = fx.alias(expr_tr, "VTable", &[wrap_ty]);
        let ref_vtable = fx.r(Mutbl::Not, alias_vtable);
        let caller = fx.func("eval_vtable", 0, &[ref_vtable, ru8], ru8, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(wrap_k, 2);
        decls.adt(other_k, 2);
        decls.adt(vtab_k, 0);
        decls.field(vtab_k, 0, 0, p0, &[]);
        decls.field(vtab_k, 0, 1, p1, &[]);
        decls.field(vtab_k, 0, 2, p2, &[]);
        decls.trait_(expr_tr, 0);
        decls.alias(expr_tr, "VTable", 0);
        let impl_self_ty = match mode {
            Mode::BadSelfMismatch => other_ty,
            Mode::Ok | Mode::BadRetB => wrap_ty,
        };
        decls.imp(
            imp_expr,
            ImplHead {
                lifetimes: 2,
                outlives: &[],
                self_ty: impl_self_ty,
                self_slots: &[P0, P1],
                trait_ref: Some((expr_tr, &[], &[])),
            },
        );
        // `type VTable = VTab<fn(&'b u8) -> &'b u8, fn(&'a u8) -> &'a u8, fn(&'b u8) -> &'b u8>;`
        decls.impl_assoc(imp_expr, "VTable", vtab_fns, &[P1, P1, P0, P0, P1, P1]);

        let ret_slot = matches!(mode, Mode::BadRetB).then_some(P1).unwrap_or(P0);
        // Use a distinct outer reference lifetime `'c` (`P2`) on `vtable: &'c Self::VTable` so
        // RFC 1214 implied bounds only relate `'a: 'c` and `'b: 'c` (keeping `'a` and `'b`
        // unrelated, unlike `'static` which would imply `'a: 'static: 'b`).
        decls.func(
            caller,
            FnHead {
                lifetimes: 3,
                late: &[0, 1, 2],
                outlives: &[],
                inputs: &[ref_vtable, ru8],
                output: ru8,
                slots: &[P2, P0, P1, P0, ret_slot],
            },
        );

        let mut world = Top100World::guarded();
        world.inst_drop = Some(false);
        const CO2: [Variance; 2] = [Variance::Co, Variance::Co];
        const INV3: [Variance; 3] = [Variance::In, Variance::In, Variance::In];
        with alloc = test_alloc() {
            world.adts.push((wrap_k, AdtFacts { copy: true, drop_impl: false, needs_drop: false, lifetimes: 2, union: false, is_enum: false, is_box: false }));
            world.adts.push((other_k, AdtFacts { copy: true, drop_impl: false, needs_drop: false, lifetimes: 2, union: false, is_enum: false, is_box: false }));
            world.adts.push((vtab_k, AdtFacts { copy: true, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
            world.variances.push((wrap_k, &CO2));
            world.variances.push((other_k, &CO2));
            world.variances.push((vtab_k, &INV3));
            world.field_counts.push((vtab_k, 3));
            world.trait_lts.push((expr_tr, 0));
            world.alias_lts.push((expr_tr, Name::of("VTable"), 0));
            world.owner_trait_impls.push(crate::lower::OwnerTraitImpl {
                imp: imp_expr,
                trait_: expr_tr,
                generics: 0,
                self_shape: crate::SelfShape::Adt(wrap_k),
                is_enclosing: true,
            });
        }

        let mut b = Bb::new();
        let p_vt = b.param("vtable");
        let p_x = b.param("x");
        let l_vt = b.local(p_vt);
        let lhs_fn = b.field_expr(l_vt, "lhs");
        let l_x = b.local(p_x);
        let call = b.call(lhs_fn, &[l_x]);
        let root = b.block(&[], Some(call));
        run_world(&fx, &b, caller, root, &world, &decls)
    }

    let ok = crate::must_ok(run_case(Mode::Ok), "POSITIVE (equator): (vtable.lhs)(x) must lower cleanly");
    assert!(ok.lines.is_empty(), "POSITIVE (equator): expected 0 findings, got {:?}", ok.lines);

    let bad_ret = crate::must_ok(run_case(Mode::BadRetB), "NEGATIVE 1 (equator): returning &'b from lhs (&'a) must lower and report error");
    assert!(
        bad_ret.lines.iter().any(|l| l.contains("UnprovenOutlives")),
        "NEGATIVE 1 (equator): expected UnprovenOutlives, got {:?}",
        bad_ret.lines
    );

    let bad_self = run_case(Mode::BadSelfMismatch);
    assert!(
        matches!(bad_self, Err(Refusal { form: Form::CalleeValueUnknown, .. })),
        "NEGATIVE 2 (equator): mismatched impl self_col.ty() must refuse CalleeValueUnknown, got {bad_self:?}"
    );
}
