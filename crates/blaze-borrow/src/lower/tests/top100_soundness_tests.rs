//! Positive and negative Stage A BorrowAir soundness tests for Wave 14B Top-100 crates.io fixes:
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

use blaze_own::AVec;
use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{ItemKey, LangItem, Mutbl, Name, PNode, PTy};

use crate::lower::{
    AdtFacts, CallBounds, CalleeFacts, Facts, FieldLead, FieldRegion, Form, InstCopy, MalformedWhy,
    NoRegions, OneRuleWhy, Plant, Refusal, Region, RegionFacts, Requirement, Shape, Ties, Variance,
};
use super::region_fixture::{self, Decls, FnHead, ImplHead, P0, P1, P2, Run, alloc};

const P3: Region = Region::Param(3);

/// One shared `Facts` implementation across all four Wave 14B test suites so `Lower<Top100World, _>`
/// monomorphizes once.
struct Top100World {
    adts: AVec<'static, (ItemKey, AdtFacts)>,
    deref_impls: AVec<'static, (ItemKey, ItemKey)>,
    copy_args_none: AVec<'static, ItemKey>,
    inst_copy: Option<InstCopy<'static>>,
    inst_drop: Option<bool>,
    field_counts: AVec<'static, (ItemKey, u32)>,
    assoc_items: AVec<'static, (ItemKey, Name, ItemKey)>,
    implied_params: AVec<'static, (u32, Region)>,
    implied_regions: AVec<'static, (Region, Region)>,
    give_implied: bool,
    variances: AVec<'static, (ItemKey, &'static [Variance])>,
    c_variadics: AVec<'static, ItemKey>,
}

impl Default for Top100World {
    fn default() -> Self {
        let a = alloc();
        Self {
            adts: AVec::new_in(a),
            deref_impls: AVec::new_in(a),
            copy_args_none: AVec::new_in(a),
            inst_copy: None,
            inst_drop: None,
            field_counts: AVec::new_in(a),
            assoc_items: AVec::new_in(a),
            implied_params: AVec::new_in(a),
            implied_regions: AVec::new_in(a),
            give_implied: false,
            variances: AVec::new_in(a),
            c_variadics: AVec::new_in(a),
        }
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
    fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> {
        None
    }
    fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Option<u32> {
        None
    }
    fn ties(&self, _: ItemKey) -> Option<Ties<'_>> {
        None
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
}

fn run_world(fx: &Fx, b: &Bb, owner: ItemKey, root: blaze_typeck::ExprId, world: &Top100World, decls: &Decls) -> Result<Run, Refusal> {
    let view = b.view(owner, root);
    region_fixture::run(fx, &view, world, decls, Plant::None)
}

fn assign_expr(b: &mut Bb, dummy: blaze_typeck::PatId, lhs: blaze_typeck::ExprId, rhs: blaze_typeck::ExprId) -> blaze_typeck::ExprId {
    let at = b.local(dummy);
    b.exprs[at.ix()] = blaze_typeck::Expr::Assign { lhs, rhs };
    at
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

        let mut world = Top100World::default();
        world.adts.push((frame_k, AdtFacts { copy: true, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
        world.adts.push((pin_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
        world.adts.push((box_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false }));
        world.variances.push((s_k, &[]));
        world.variances.push((frame_k, &[Variance::Co]));
        world.variances.push((pin_k, &[Variance::Co]));
        world.variances.push((box_k, &[Variance::Co, Variance::Co]));
        world.deref_impls.push((pin_k, pin_deref));
        world.deref_impls.push((box_k, box_deref));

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

    let ok_ref = run_case(Case::RefOk).expect("POSITIVE: Pin<&'a mut &'b S> deref lowers cleanly");
    assert!(ok_ref.coarse.is_none(), "POSITIVE: must NOT record coarse DerefTarget: {:?}", ok_ref.coarse);
    assert!(ok_ref.lines.is_empty(), "POSITIVE: expected 0 findings, got {:?}", ok_ref.lines);

    let ok_box = run_case(Case::PinBoxOk).expect("POSITIVE: nested Pin<MyBox<&'a S, Frame<'alloc>>> deref lowers cleanly");
    assert!(ok_box.coarse.is_none(), "POSITIVE: nested Pin<Box> must NOT record coarse DerefTarget: {:?}", ok_box.coarse);
    assert!(ok_box.lines.is_empty(), "POSITIVE: expected 0 findings, got {:?}", ok_box.lines);

    let bad_ref = run_case(Case::RefBadOutlives).expect("NEGATIVE: unrelated &'c S must produce borrow finding");
    assert!(bad_ref.coarse.is_none(), "NEGATIVE: exact mapping keeps coarse=None: {:?}", bad_ref.coarse);
    assert!(bad_ref.lines.iter().any(|l| l.contains("UnprovenOutlives")), "NEGATIVE: expected UnprovenOutlives, got {:?}", bad_ref.lines);

    let bad_mut = run_case(Case::MutWriteBad).expect("NEGATIVE: writing &'a S into &'b S through Pin::deref_mut must fail");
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

        let mut world = Top100World::default();
        world.adts.push((arr_k, AdtFacts { copy: true, drop_impl: false, needs_drop: true, lifetimes: 0, union: false, is_enum: false, is_box: false }));
        world.copy_args_none.push(arr_k);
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

    let ok1 = run_case(Case::SingleMove).expect("POSITIVE: single move of InstCopy::Unknown must pass");
    assert!(ok1.lines.is_empty(), "POSITIVE single move: {:?}", ok1.lines);
    let ok2 = run_case(Case::ReturnMove).expect("POSITIVE: return move of InstCopy::Unknown must pass");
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

        let world = Top100World::default();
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

    let ok_neon = run_case(Case::NeonVgetOk).expect("POSITIVE: vget_lane_u64(v, 0) must not hit ValueArgs");
    assert!(ok_neon.lines.is_empty(), "POSITIVE neon: {:?}", ok_neon.lines);

    let ok_lt = run_case(Case::LifetimeOk).expect("POSITIVE: lifetime-bearing legacy const call passes");
    assert!(ok_lt.lines.is_empty(), "POSITIVE lifetime: {:?}", ok_lt.lines);

    let bad_lt = run_case(Case::LifetimeBadEscape).expect("NEGATIVE: returning &'a u8 as &'static u8 through legacy const call must fail");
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
    let err = run_world(&fx, &b, caller, root, &Top100World::default(), &decls);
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

        let mut world = Top100World::default();
        world.adts.push((guard_k, AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 1, union: false, is_enum: false, is_box: false }));
        world.variances.push((guard_k, &[Variance::Co, Variance::Co, Variance::In]));
        world.field_counts.push((guard_k, 1));
        world.assoc_items.push((out_user_tr, Name::of("OutputSize"), out_assoc_item));
        world.assoc_items.push((plain_user_tr, Name::of("Out"), plain_assoc_item));

        match case {
            Case::WaitWhileUntilOk => {
                // `Facts::implied_bounds()` gives `T: 'g` and `'g: 'm` but NOT `R: 'g` (because
                // the unnormalized head wrote `C::RawMutex`), exercising `adt_implied_param_bounds`
                // + owner `ExProj` resolution even when `implied_given == true`.
                world.give_implied = true;
                world.implied_params.push((2, P1));
                world.implied_regions.push((P1, P0));
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rmut_guard_until], output: unit, slots: &[P0, P1] });
                decls.clause(caller, 0, 0, ex_proj_raw_mutex, &[]);
            }
            Case::WaitWhileUntilBadStatic => {
                world.give_implied = true;
                world.implied_params.push((2, P1));
                world.implied_regions.push((P1, P0));
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rmut_guard_until, p0], output: unit, slots: &[P0, P1] });
                decls.clause(caller, 0, 0, ex_proj_raw_mutex, &[]);
            }
            Case::WaitWhileOk => {
                world.give_implied = true;
                world.implied_params.push((1, P1));
                world.implied_regions.push((P1, P0));
                decls.func(caller, FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rmut_guard_while], output: unit, slots: &[P0, P1] });
            }
            Case::WaitWhileBadStatic => {
                world.give_implied = true;
                world.implied_params.push((1, P1));
                world.implied_regions.push((P1, P0));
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

    let ok_until = run_case(Case::WaitWhileUntilOk).expect("POSITIVE: wait_while_until resolves R: 'g via ExProj + MutexGuard field");
    assert!(ok_until.lines.is_empty(), "POSITIVE wait_while_until: {:?}", ok_until.lines);

    let ok_while = run_case(Case::WaitWhileOk).expect("POSITIVE: wait_while proves C::RawMutex: 'g via ADT-implied alias bound");
    assert!(ok_while.lines.is_empty(), "POSITIVE wait_while: {:?}", ok_while.lines);

    let ok_digest = run_case(Case::DigestOutputSizeOk).expect("POSITIVE: digest::output_size proves OutputSize: 'static via ArraySize -> Unsigned -> 'static");
    assert!(ok_digest.lines.is_empty(), "POSITIVE digest output_size: {:?}", ok_digest.lines);

    let bad_until = run_case(Case::WaitWhileUntilBadStatic).expect("NEGATIVE: R: 'static not implied by MutexGuard<'g, C::RawMutex, T>");
    assert!(bad_until.lines.iter().any(|l| l.contains("UnprovenOutlives")), "NEGATIVE wait_while_until static: {:?}", bad_until.lines);

    let bad_while = run_case(Case::WaitWhileBadStatic).expect("NEGATIVE: C::RawMutex: 'static not implied by MutexGuard<'g, C::RawMutex, T>");
    assert!(bad_while.lines.iter().any(|l| l.contains("UnprovenOutlives")), "NEGATIVE wait_while static: {:?}", bad_while.lines);

    let bad_plain = run_case(Case::DigestOutputSizeBadPlain).expect("NEGATIVE: PlainBound without : 'static must still fail UnprovenOutlives");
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

        let mut world = Top100World::default();
        if !matches!(case, Case::NonVariadicRefuses) {
            world.c_variadics.push(syscall);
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

    let ok = run_case(Case::SyscallRefOk).expect("POSITIVE: c_variadic syscall(SYS, &x, op) must not hit ValueArgs");
    assert!(ok.lines.is_empty(), "POSITIVE syscall: {:?}", ok.lines);

    let conflict = run_case(Case::SyscallRefConflict).expect("NEGATIVE: mutating x while &x is passed to c_variadic must be checked");
    assert!(!conflict.lines.is_empty(), "NEGATIVE conflict must report a borrow error");

    let err = run_case(Case::NonVariadicRefuses);
    assert!(
        matches!(err, Err(Refusal { form: Form::OneRule { why: OneRuleWhy::Malformed { why: MalformedWhy::ValueArgs, .. }, .. }, .. })),
        "NEGATIVE: non-variadic arity mismatch with ref arg must still refuse ValueArgs, got {err:?}"
    );
}
