//! Trait-impl method signature and where-clause compatibility (`rules/impl_sig.rs`, E0053 / E0276).
//!
//! Regression suite for the nominal `FixedVec` mismatch bug:
//! `crates/blaze-core/src/request/direct.rs` implemented `blaze_machine::Handler<Batch<Stat, CAP>>`
//! with `deliver: impl FnOnce(Perform<blaze_own::FixedVec<...>>) -> Out` where `Batch::Answer<'s>`
//! required `blaze_machine::FixedVec<...>`. The two structs share the identifier `FixedVec` and
//! generic signature `<T, const N: usize>`, but are distinct nominal ADTs (`ItemKey`s) with
//! opposite field orders. Before `rules/impl_sig.rs`, `blaze-typeck` never compared an impl
//! method's signature or where-clauses against its trait method, silently accepting the impl and
//! generating code with a mismatched layout.

use super::check_body;
use crate::diag::DiagCode;
use crate::fixture::{Bb, Fx};
use crate::ids::{LangItem, Mutbl, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::portable::PNode;

/// Two distinct nominal `struct FixedVec<T, const N: usize>` definitions (different `ItemKey`s,
/// opposite field orders) used in direct trait-method parameter & return positions:
/// - Wrong nominal `FixedVec` in input position -> E0053 (`MethodSignatureMismatch`) at the param.
/// - Wrong nominal `FixedVec` in return position -> E0053 (`MethodSignatureMismatch`) at the body.
/// - Matching nominal `FixedVec` -> checks clean.
#[test]
fn distinct_nominal_fixed_vec_in_trait_impl_sig_is_rejected() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    let u8_ = fx.u8();
    let usize_ = fx.usize();
    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let cp1 = fx.ty(PNode::ConstParam(1));

    // Crate A's `FixedVec<T, const N: usize>` (len first, then slots).
    let arr_a = fx.ty(PNode::Array(p0, cp1));
    let fv_a = fx.strukt("FixedVec", 2, &[("len", usize_), ("slots", arr_a)]);
    fx.const_param(fv_a, 1, usize_);

    // Crate B's `FixedVec<T, const N: usize>` (same name and generics, slots first, then len).
    let arr_b = fx.ty(PNode::Array(p0, cp1));
    let fv_b = fx.strukt("FixedVec", 2, &[("slots", arr_b), ("len", usize_)]);
    fx.const_param(fv_b, 1, usize_);
    assert_ne!(fv_a, fv_b, "two nominal structs with the same identifier must have distinct ItemKeys");

    // `trait Pipe<const CAP: usize> { fn feed(&self, v: crate_a::FixedVec<u8, CAP>) -> crate_a::FixedVec<u8, CAP>; }`
    let pipe = fx.tr("Pipe", 2, [].into(), &[]);
    fx.const_param(pipe, 1, usize_);
    let r_self = fx.r(Mutbl::Not, p0);
    let fv_a_cap = fx.adt(fv_a, &[u8_, cp1]);
    fx.trait_fn(pipe, "feed", true, &[r_self, fv_a_cap], fv_a_cap);

    let host_ok = fx.strukt("HostOk", 0, &[]);
    let host_ok_ty = fx.adt(host_ok, &[]);
    let r_host_ok = fx.r(Mutbl::Not, host_ok_ty);

    let host_bad_in = fx.strukt("HostBadIn", 0, &[]);
    let host_bad_in_ty = fx.adt(host_bad_in, &[]);
    let r_host_bad_in = fx.r(Mutbl::Not, host_bad_in_ty);

    let host_bad_out = fx.strukt("HostBadOut", 0, &[]);
    let host_bad_out_ty = fx.adt(host_bad_out, &[]);
    let r_host_bad_out = fx.r(Mutbl::Not, host_bad_out_ty);

    let cp0 = fx.ty(PNode::ConstParam(0));
    let fv_a_0 = fx.adt(fv_a, &[u8_, cp0]);
    let fv_b_0 = fx.adt(fv_b, &[u8_, cp0]);

    // Good impl: uses `fv_a` for both input and output.
    let imp_ok = fx.imp("impl<const CAP: usize> Pipe<CAP> for HostOk", 1, host_ok_ty, Some((pipe, &[cp0])), &[], [].into());
    fx.const_param(imp_ok, 0, usize_);
    let fn_ok = fx.impl_fn(imp_ok, "feed", true, &[r_host_ok, fv_a_0], fv_a_0);
    fx.const_param(fn_ok, 0, usize_);

    // Bad input impl: takes `fv_b` where trait requires `fv_a`.
    let imp_bad_in = fx.imp("impl<const CAP: usize> Pipe<CAP> for HostBadIn", 1, host_bad_in_ty, Some((pipe, &[cp0])), &[], [].into());
    fx.const_param(imp_bad_in, 0, usize_);
    let fn_bad_in = fx.impl_fn(imp_bad_in, "feed", true, &[r_host_bad_in, fv_b_0], fv_b_0);
    fx.const_param(fn_bad_in, 0, usize_);

    // Bad output impl: takes `fv_a`, returns `fv_b` (constructible via helper).
    let mk_b = fx.func("mk_b", 1, &[], fv_b_0, [].into());
    fx.const_param(mk_b, 0, usize_);
    let imp_bad_out = fx.imp("impl<const CAP: usize> Pipe<CAP> for HostBadOut", 1, host_bad_out_ty, Some((pipe, &[cp0])), &[], [].into());
    fx.const_param(imp_bad_out, 0, usize_);
    let fn_bad_out = fx.impl_fn(imp_bad_out, "feed", true, &[r_host_bad_out, fv_a_0], fv_b_0);
    fx.const_param(fn_bad_out, 0, usize_);
    let _ = p1;
    fx.finish();

    // Positive control: same nominal `FixedVec` -> clean.
    {
        let mut bb = Bb::new();
        let _self_p = bb.param("self");
        let v_p = bb.param("v");
        let v_e = bb.local(v_p);
        let root = bb.block(&[], Some(v_e));
        let c = check_body(&fx, &bb, fn_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "matching nominal FixedVec must check clean: {:?}", c.diags);
    }

    // Negative 1: body is internally consistent (`v: fv_b -> fv_b`), but impl signature disagrees
    // with trait's `fv_a` on BOTH input and output -> must report E0053 (`MethodSignatureMismatch`).
    {
        let mut bb = Bb::new();
        let _self_p = bb.param("self");
        let v_p = bb.param("v");
        let v_e = bb.local(v_p);
        let root = bb.block(&[], Some(v_e));
        let c = check_body(&fx, &bb, fn_bad_in, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|d| d.code == DiagCode::MethodSignatureMismatch),
            "mismatched nominal FixedVec in impl method signature must fail with E0053: {:?}",
            c.diags
        );
        assert_eq!(c.diags.len(), 2, "both input and output mismatches must be reported: {:?}", c.diags);
    }

    // Negative 2: input matches `fv_a`, output is `fv_b` -> single E0053 on return type.
    {
        let mut bb = Bb::new();
        let _self_p = bb.param("self");
        let _v_p = bb.param("v");
        let callee = bb.path(&["mk_b"]);
        let call = bb.call(callee, &[]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, fn_bad_out, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().map(|d| d.code).eq([DiagCode::MethodSignatureMismatch]),
            "mismatched return FixedVec must fail with E0053: {:?}",
            c.diags
        );
    }
}

/// Exact reproduction of the `DirectFsHandler` / `Handler<Batch<Stat, CAP>>` bug:
/// - `trait Request { type Answer; }`
/// - `impl<const CAP: usize> Request for Batch<CAP> { type Answer = machine::FixedVec<u8, CAP>; }`
/// - `trait Handler<R: Request> { type Error; fn perform<Out>(&mut self, req: R, deliver: impl FnOnce(Perform<R::Answer>) -> Out) -> Out; }`
/// - `impl<const CAP: usize> Handler<Batch<CAP>> for BadHandler` writes
///   `deliver: impl FnOnce(Perform<own::FixedVec<u8, CAP>>) -> Out` and calls `deliver(Perform(own_ans))`.
///   The body is internally consistent, yet `deliver`'s `FnOnce` bound requires `own::FixedVec`
///   where `Handler::perform` guarantees only `machine::FixedVec` -> must fail with E0276
///   (`StricterImplRequirement`) pointing at `deliver`.
/// - `GoodHandler` writing `machine::FixedVec` (and `ProjHandler` writing `<Batch<CAP> as Request>::Answer`)
///   both check clean.
#[test]
fn direct_fs_handler_apit_fixed_vec_mismatch_is_rejected() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    let fn_once = fx.tr("FnOnce", 2, [].into(), &["Output"]);
    fx.lang(LangItem::FnOnce, fn_once);

    let u8_ = fx.u8();
    let usize_ = fx.usize();
    let u32_ = fx.ty(PNode::Uint(UintTy::U32));
    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let p2 = fx.param(2);
    let p3 = fx.param(3);
    let cp0 = fx.ty(PNode::ConstParam(0));
    let cp1 = fx.ty(PNode::ConstParam(1));

    // Two distinct `FixedVec<T, const N: usize>` structs (`blaze_machine::FixedVec` vs `blaze_own::FixedVec`).
    let arr = fx.ty(PNode::Array(p0, cp1));
    let machine_fv = fx.strukt("FixedVec", 2, &[("len", usize_), ("slots", arr)]);
    fx.const_param(machine_fv, 1, usize_);
    let own_fv = fx.strukt("FixedVec", 2, &[("slots", arr), ("len", usize_)]);
    fx.const_param(own_fv, 1, usize_);

    // `struct Perform<A> { val: A }` and `struct Batch<const CAP: usize>`
    let perform = fx.strukt("Perform", 1, &[("val", p0)]);
    let batch = fx.strukt("Batch", 1, &[("tag", u32_)]);
    fx.const_param(batch, 0, usize_);
    let batch_cp0 = fx.adt(batch, &[cp0]);

    // `trait Request { type Answer; }`
    let request = fx.tr("Request", 1, [].into(), &["Answer"]);
    let machine_fv_cp0 = fx.adt(machine_fv, &[u8_, cp0]);
    let own_fv_cp0 = fx.adt(own_fv, &[u8_, cp0]);
    let req_imp = fx.imp(
        "impl<const CAP: usize> Request for Batch<CAP>",
        1,
        batch_cp0,
        Some((request, &[])),
        &[("Answer", machine_fv_cp0)],
        [].into(),
    );
    fx.const_param(req_imp, 0, usize_);

    // `trait Handler<R: Request> { type Error; fn perform<Out, F>(&mut self, req: R, deliver: F) -> Out where F: FnOnce(Perform<R::Answer>) -> Out; }`
    let r_req = fx.bound(request, &[p1]);
    let handler = fx.tr("Handler", 2, [r_req].into(), &["Error"]);
    let m_self = fx.r(Mutbl::Mut, p0);
    let r_answer = fx.alias(request, "Answer", &[p1]);
    let perf_r_answer = fx.adt(perform, &[r_answer]);
    let args_r_answer = fx.tuple(&[perf_r_answer]);
    let f_once_trait = fx.bound(fn_once, &[p3, args_r_answer]);
    let f_out_trait = fx.proj(fn_once, &[p3, args_r_answer], "Output", p2);
    let out_sized = fx.bound(sized, &[p2]);
    let f_sized = fx.bound(sized, &[p3]);
    fx.trait_fn_own(
        handler,
        "perform",
        true,
        2,
        &[m_self, p1, p3],
        p2,
        [r_req, out_sized, f_sized, f_once_trait, f_out_trait].into(),
    );

    // Helper constructors returning `Perform<machine::FixedVec<u8, CAP>>` and `Perform<own::FixedVec<u8, CAP>>`.
    let perf_machine = fx.adt(perform, &[machine_fv_cp0]);
    let perf_own = fx.adt(perform, &[own_fv_cp0]);
    let mk_perf_machine = fx.func("mk_perf_machine", 1, &[], perf_machine, [].into());
    fx.const_param(mk_perf_machine, 0, usize_);
    let mk_perf_own = fx.func("mk_perf_own", 1, &[], perf_own, [].into());
    fx.const_param(mk_perf_own, 0, usize_);

    // Impl generic layout: Param(0) = const CAP: usize, Param(1) = Out, Param(2) = F (APIT `deliver`).
    let args_own = fx.tuple(&[perf_own]);
    let args_machine = fx.tuple(&[perf_machine]);
    let batch_answer = fx.alias(request, "Answer", &[batch_cp0]);
    let perf_proj = fx.adt(perform, &[batch_answer]);
    let args_proj = fx.tuple(&[perf_proj]);

    let imp_out_sized = fx.bound(sized, &[p1]);
    let imp_f_sized = fx.bound(sized, &[p2]);

    // 1. BadHandler: uses `own::FixedVec` in `deliver`'s `FnOnce` bound.
    let bad_h = fx.strukt("BadHandler", 0, &[]);
    let bad_h_ty = fx.adt(bad_h, &[]);
    let m_bad_h = fx.r(Mutbl::Mut, bad_h_ty);
    let bad_imp = fx.imp(
        "impl<const CAP: usize> Handler<Batch<CAP>> for BadHandler",
        1,
        bad_h_ty,
        Some((handler, &[batch_cp0])),
        &[("Error", u32_)],
        [].into(),
    );
    fx.const_param(bad_imp, 0, usize_);
    let f_once_own = fx.bound(fn_once, &[p2, args_own]);
    let f_out_own = fx.proj(fn_once, &[p2, args_own], "Output", p1);
    let bad_perform = fx.impl_fn_own(
        bad_imp,
        "perform",
        true,
        2,
        &[m_bad_h, batch_cp0, p2],
        p1,
        [imp_out_sized, imp_f_sized, f_once_own, f_out_own].into(),
    );
    fx.const_param(bad_perform, 0, usize_);

    // 2. GoodHandler: uses `machine::FixedVec` in `deliver`'s `FnOnce` bound.
    let good_h = fx.strukt("GoodHandler", 0, &[]);
    let good_h_ty = fx.adt(good_h, &[]);
    let m_good_h = fx.r(Mutbl::Mut, good_h_ty);
    let good_imp = fx.imp(
        "impl<const CAP: usize> Handler<Batch<CAP>> for GoodHandler",
        1,
        good_h_ty,
        Some((handler, &[batch_cp0])),
        &[("Error", u32_)],
        [].into(),
    );
    fx.const_param(good_imp, 0, usize_);
    let f_once_machine = fx.bound(fn_once, &[p2, args_machine]);
    let f_out_machine = fx.proj(fn_once, &[p2, args_machine], "Output", p1);
    let good_perform = fx.impl_fn_own(
        good_imp,
        "perform",
        true,
        2,
        &[m_good_h, batch_cp0, p2],
        p1,
        [imp_out_sized, imp_f_sized, f_once_machine, f_out_machine].into(),
    );
    fx.const_param(good_perform, 0, usize_);

    // 3. ProjHandler: uses `<Batch<CAP> as Request>::Answer` in `deliver`'s `FnOnce` bound.
    let proj_h = fx.strukt("ProjHandler", 0, &[]);
    let proj_h_ty = fx.adt(proj_h, &[]);
    let m_proj_h = fx.r(Mutbl::Mut, proj_h_ty);
    let proj_imp = fx.imp(
        "impl<const CAP: usize> Handler<Batch<CAP>> for ProjHandler",
        1,
        proj_h_ty,
        Some((handler, &[batch_cp0])),
        &[("Error", u32_)],
        [].into(),
    );
    fx.const_param(proj_imp, 0, usize_);
    let f_once_proj = fx.bound(fn_once, &[p2, args_proj]);
    let f_out_proj = fx.proj(fn_once, &[p2, args_proj], "Output", p1);
    let proj_perform = fx.impl_fn_own(
        proj_imp,
        "perform",
        true,
        2,
        &[m_proj_h, batch_cp0, p2],
        p1,
        [imp_out_sized, imp_f_sized, f_once_proj, f_out_proj].into(),
    );
    fx.const_param(proj_perform, 0, usize_);

    fx.finish();

    // Negative: `BadHandler::perform` is internally consistent (`deliver(mk_perf_own())`),
    // yet must be rejected with E0276 (`StricterImplRequirement`) pointing at `deliver`.
    {
        let mut bb = Bb::new();
        let _p_self = bb.param("self");
        let _p_req = bb.param("req");
        let p_deliver = bb.param("deliver");
        let mk = bb.path(&["mk_perf_own"]);
        let ans = bb.call(mk, &[]);
        let del = bb.local(p_deliver);
        let call = bb.call(del, &[ans]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, bad_perform, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|d| d.code == DiagCode::StricterImplRequirement),
            "APIT FnOnce bound naming wrong nominal FixedVec must fail with E0276: {:?}",
            c.diags
        );
        assert!(
            c.diags.iter().all(|d| d.node == Some(crate::diag::Node::Pat(p_deliver))),
            "stricter APIT requirement should point at the `deliver` parameter: {:?}",
            c.diags
        );
    }

    // Positive 1: `GoodHandler::perform` using `machine::FixedVec` checks clean.
    {
        let mut bb = Bb::new();
        let _p_self = bb.param("self");
        let _p_req = bb.param("req");
        let p_deliver = bb.param("deliver");
        let mk = bb.path(&["mk_perf_machine"]);
        let ans = bb.call(mk, &[]);
        let del = bb.local(p_deliver);
        let call = bb.call(del, &[ans]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, good_perform, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "GoodHandler using machine::FixedVec must check clean: {:?}", c.diags);
    }

    // Positive 2: `ProjHandler::perform` using `<Batch<CAP> as Request>::Answer` checks clean.
    {
        let mut bb = Bb::new();
        let _p_self = bb.param("self");
        let _p_req = bb.param("req");
        let p_deliver = bb.param("deliver");
        let mk = bb.path(&["mk_perf_machine"]);
        let ans = bb.call(mk, &[]);
        let del = bb.local(p_deliver);
        let call = bb.call(del, &[ans]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, proj_perform, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "ProjHandler using Request::Answer must check clean: {:?}", c.diags);
    }
}

/// Extra stricter trait bound on an impl method's own generic (`fn f<T: Copy>` implementing
/// `fn f<T>`) is rejected with E0276 (`StricterImplRequirement`), while a matching impl checks clean.
#[test]
fn stricter_where_clause_on_impl_method_is_rejected() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    let copy = fx.tr("Copy", 1, [].into(), &[]);
    fx.lang(LangItem::Copy, copy);
    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let unit = fx.unit();

    let tr = fx.tr("Tr", 1, [].into(), &[]);
    let r_self = fx.r(Mutbl::Not, p0);
    let p1_sized = fx.bound(sized, &[p1]);
    fx.trait_fn_own(tr, "take", true, 1, &[r_self, p1], unit, [p1_sized].into());

    let s = fx.strukt("S", 0, &[]);
    let s_ty = fx.adt(s, &[]);
    let r_s = fx.r(Mutbl::Not, s_ty);
    let imp = fx.imp("impl Tr for S", 0, s_ty, Some((tr, &[])), &[], [].into());
    let p0_sized = fx.bound(sized, &[p0]);
    let p0_copy = fx.bound(copy, &[p0]);
    let bad_take = fx.impl_fn_own(imp, "take", true, 1, &[r_s, p0], unit, [p0_sized, p0_copy].into());
    fx.finish();

    let mut bb = Bb::new();
    let _p_self = bb.param("self");
    let _p_x = bb.param("x");
    let root = bb.block(&[], None);
    let c = check_body(&fx, &bb, bad_take, root, Plant::None, InferPlant::None);
    assert!(
        c.diags.iter().map(|d| d.code).eq([DiagCode::StricterImplRequirement]),
        "extra `T: Copy` bound on impl method must fail with E0276: {:?}",
        c.diags
    );
}
