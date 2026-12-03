//! Unit tests for Wave 0A compiler prerequisites:
//! - G1: Receiver-owner region disambiguation (two coexisting regions + outer receiver immune to
//!   inner shorter-lived `region tmp` hijack) and shorter-lived explicit region rejection.
//! - G2: `#[blaze::provide]` (`LangItem::Provide`) capability coercion (`Arena` and `Heap`
//!   supplying `using alloc: AllocHandle`, owned + `&T` reborrow + `checked_record` round-trip).
//! - G5: Trait-impl `using_params` parity in `impl_sig.rs` and closure `using` capture in
//!   `closure.rs` / `capture_places.rs`.

use super::check_body;
use crate::checked_record::{decode, encode};
use crate::columns::{CaptureKind, UsingPassMode};
use crate::diag::DiagCode;
use crate::fixture::{Bb, Fx};
use crate::ids::{LangItem, Mutbl, Name};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::world::UsingParam;

fn using_p(name: &str, param_index: u32, mutbl: Mutbl) -> UsingParam {
    UsingParam { name: Name::of(name), param_index, mutbl }
}

/// G1: Receiver-owner region disambiguation and outlives soundness:
/// 1. Two coexisting regions `r1`, `r2` with `let mut a: Buf in r1; a.grow();` binds `using alloc`
///    directly to `r1` with zero `AmbiguousCapability`.
/// 2. Outer `region out; let mut a: Buf in out; { region tmp = ...; a.grow(); }` binds `a.grow()`
///    directly to `out` (NOT inner `tmp`, preventing UAF!).
/// 3. Passing an explicit shorter-lived region `a.grow_in(&tmp)` is rejected with `RegionEscape`.
/// 4. Mutating an untagged outer `let mut a = ...;` inside `{ region tmp = ...; a.grow(); }` is
///    rejected with `RegionEscape`.
#[test]
fn g1_receiver_owner_disambiguates_two_regions_and_blocks_inner_hijack() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    let copy = fx.tr("Copy", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    fx.lang(LangItem::Copy, copy);

    let unit = fx.unit();
    let arena = fx.strukt("Arena", 0, &[]);
    let arena_ty = fx.adt(arena, &[]);
    let r_arena = fx.r(Mutbl::Not, arena_ty);
    let buf = fx.strukt("Buf", 0, &[]);
    let buf_ty = fx.adt(buf, &[]);
    let rm_buf = fx.r(Mutbl::Mut, buf_ty);

    let mk_arena = fx.func("mk_arena", 0, &[], arena_ty, [].into());
    let mk_buf = fx.func("mk_buf", 0, &[], buf_ty, [].into());
    let _ = (mk_arena, mk_buf);

    let buf_imp = fx.imp("impl Buf", 0, buf_ty, None, &[], [].into());
    let grow_fn = fx.impl_fn(buf_imp, "grow", true, &[rm_buf, r_arena], unit);
    fx.set_using_params(grow_fn, &[using_p("alloc", 1, Mutbl::Not)]);
    let _grow_in_fn = fx.impl_fn(buf_imp, "grow_in", true, &[rm_buf, r_arena], unit);

    let f_coexist = fx.func("coexist", 0, &[], unit, [].into());
    let f_nested_ok = fx.func("nested_ok", 0, &[], unit, [].into());
    let f_explicit_bad = fx.func("explicit_bad", 0, &[], unit, [].into());
    let f_untagged_bad = fx.func("untagged_bad", 0, &[], unit, [].into());
    fx.finish();

    // 1. Two coexisting regions `r1`, `r2`: `let mut a: Buf in r1 = mk_buf(); a.grow();`
    //    MUST resolve `a.grow()`'s `using alloc` directly to `r1` with 0 diagnostics.
    {
        let mut bb = Bb::new();
        let r1 = bb.bind("r1");
        let c1 = bb.path(&["mk_arena"]);
        let i1 = bb.call(c1, &[]);
        let s1 = bb.let_(r1, None, i1);
        bb.mark_region(s1);

        let r2 = bb.bind("r2");
        let c2 = bb.path(&["mk_arena"]);
        let i2 = bb.call(c2, &[]);
        let s2 = bb.let_(r2, None, i2);
        bb.mark_region(s2);

        let a = bb.bind_mut("a");
        bb.pat_in_region(a, "r1");
        let cb = bb.path(&["mk_buf"]);
        let ib = bb.call(cb, &[]);
        let sa = bb.let_(a, None, ib);

        let a_use = bb.local(a);
        let call = bb.method(a_use, "grow", &[]);
        let root = bb.block(&[s1, s2, sa], Some(call));

        let c = check_body(&fx, &bb, f_coexist, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "two coexisting regions with `a in r1` must not be ambiguous: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1, "expected 1 resolved using arg: {args:?}");
        assert_eq!(args[0].binding, r1, "expected `a.grow()` to bind directly to `r1`");
        assert_eq!(args[0].pass, UsingPassMode::Borrow { mutbl: Mutbl::Not });
    }

    // 2. Outer `region out; let mut a: Buf in out; { region tmp = mk_arena(); a.grow(); }`
    //    MUST bind `a.grow()` to `out` (NOT inner `tmp`!).
    {
        let mut bb = Bb::new();
        let out = bb.bind("out");
        let c_out = bb.path(&["mk_arena"]);
        let i_out = bb.call(c_out, &[]);
        let s_out = bb.let_(out, None, i_out);
        bb.mark_region(s_out);

        let a = bb.bind_mut("a");
        bb.pat_in_region(a, "out");
        let cb = bb.path(&["mk_buf"]);
        let ib = bb.call(cb, &[]);
        let sa = bb.let_(a, None, ib);

        let tmp = bb.bind("tmp");
        let c_tmp = bb.path(&["mk_arena"]);
        let i_tmp = bb.call(c_tmp, &[]);
        let s_tmp = bb.let_(tmp, None, i_tmp);
        bb.mark_region(s_tmp);

        let a_use = bb.local(a);
        let call = bb.method(a_use, "grow", &[]);
        let inner = bb.block(&[s_tmp], Some(call));
        let root = bb.block(&[s_out, sa], Some(inner));

        let c = check_body(&fx, &bb, f_nested_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "outer receiver in inner region must bind to `out`: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, out, "MUST bind to outer `out`, NOT inner `tmp` (UAF prevention!)");
    }

    // 3. Explicit shorter-lived region passed to `&mut self`:
    //    `region out; let mut a: Buf in out; { region tmp = mk_arena(); a.grow_in(&tmp); }`
    //    MUST be rejected with `RegionEscape`.
    {
        let mut bb = Bb::new();
        let out = bb.bind("out");
        let c_out = bb.path(&["mk_arena"]);
        let i_out = bb.call(c_out, &[]);
        let s_out = bb.let_(out, None, i_out);
        bb.mark_region(s_out);

        let a = bb.bind_mut("a");
        bb.pat_in_region(a, "out");
        let cb = bb.path(&["mk_buf"]);
        let ib = bb.call(cb, &[]);
        let sa = bb.let_(a, None, ib);

        let tmp = bb.bind("tmp");
        let c_tmp = bb.path(&["mk_arena"]);
        let i_tmp = bb.call(c_tmp, &[]);
        let s_tmp = bb.let_(tmp, None, i_tmp);
        bb.mark_region(s_tmp);

        let a_use = bb.local(a);
        let tmp_use = bb.local(tmp);
        let tmp_ref = bb.borrow(Mutbl::Not, tmp_use);
        let call = bb.method(a_use, "grow_in", &[tmp_ref]);
        let inner = bb.block(&[s_tmp], Some(call));
        let root = bb.block(&[s_out, sa], Some(inner));

        let c = check_body(&fx, &bb, f_explicit_bad, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
            "passing explicit shorter-lived `&tmp` to grow longer-lived `a` must emit RegionEscape: {:?}",
            c.diags
        );
    }

    // 4. Untagged outer `let mut a = mk_buf(); { region tmp = mk_arena(); a.grow(); }`
    //    MUST reject binding inner `tmp` to mutate outer `a` with `RegionEscape`.
    {
        let mut bb = Bb::new();
        let a = bb.bind_mut("a");
        let cb = bb.path(&["mk_buf"]);
        let ib = bb.call(cb, &[]);
        let sa = bb.let_(a, None, ib);

        let tmp = bb.bind("tmp");
        let c_tmp = bb.path(&["mk_arena"]);
        let i_tmp = bb.call(c_tmp, &[]);
        let s_tmp = bb.let_(tmp, None, i_tmp);
        bb.mark_region(s_tmp);

        let a_use = bb.local(a);
        let call = bb.method(a_use, "grow", &[]);
        let inner = bb.block(&[s_tmp], Some(call));
        let root = bb.block(&[sa], Some(inner));

        let c = check_body(&fx, &bb, f_untagged_bad, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
            "mutating outer `a` with shorter-lived local `region tmp` must emit RegionEscape: {:?}",
            c.diags
        );
    }
}

/// G2: `#[blaze::provide]` (`Provide<C>`) capability coercion for both `Arena` and `Heap`
/// supplying `using alloc: AllocHandle`, both owned (`reborrow: false`) and via `&Arena`
/// (`reborrow: true`), plus byte-exact `checked_record` round-trip of `UsingPassMode::Convert`.
#[test]
fn g2_provide_trait_coerces_arena_and_heap_and_round_trips_checked_record() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    let copy = fx.tr("Copy", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    fx.lang(LangItem::Copy, copy);

    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let r_self = fx.r(Mutbl::Not, p0);
    let provide = fx.tr("Provide", 2, [].into(), &[]);
    fx.lang(LangItem::Provide, provide);
    let provide_fn = fx.trait_fn(provide, "provide", true, &[r_self], p1);

    let unit = fx.unit();
    let alloc_h = fx.strukt("AllocHandle", 0, &[]);
    let alloc_ty = fx.adt(alloc_h, &[]);
    fx.imp("impl Copy for AllocHandle", 0, alloc_ty, Some((copy, &[])), &[], [].into());

    let arena = fx.strukt("Arena", 0, &[]);
    let arena_ty = fx.adt(arena, &[]);
    let r_arena = fx.r(Mutbl::Not, arena_ty);
    let heap = fx.strukt("Heap", 0, &[]);
    let heap_ty = fx.adt(heap, &[]);

    let imp_arena = fx.imp("impl Provide<AllocHandle> for Arena", 0, arena_ty, Some((provide, &[alloc_ty])), &[], [].into());
    fx.impl_fn(imp_arena, "provide", true, &[r_arena], alloc_ty);
    let imp_heap = fx.imp("impl Provide<AllocHandle> for Heap", 0, heap_ty, Some((provide, &[alloc_ty])), &[], [].into());
    let r_heap = fx.r(Mutbl::Not, heap_ty);
    fx.impl_fn(imp_heap, "provide", true, &[r_heap], alloc_ty);

    let _mk_arena = fx.func("mk_arena", 0, &[], arena_ty, [].into());
    let _mk_heap = fx.func("mk_heap", 0, &[], heap_ty, [].into());
    let push_fn = fx.func("push_with_alloc", 0, &[alloc_ty], unit, [].into());
    fx.set_using_params(push_fn, &[using_p("alloc", 0, Mutbl::Not)]);

    let f_arena = fx.func("use_arena", 0, &[], unit, [].into());
    let f_heap = fx.func("use_heap", 0, &[], unit, [].into());
    let f_ref = fx.func("use_ref_arena", 0, &[r_arena], unit, [].into());
    fx.set_using_params(f_ref, &[using_p("a", 0, Mutbl::Not)]);
    fx.finish();

    // 1. Owned `region a = mk_arena(); push_with_alloc();` -> `Convert { fn_key: provide_fn, reborrow: false }`
    {
        let mut bb = Bb::new();
        let a = bb.bind("a");
        let ca = bb.path(&["mk_arena"]);
        let ia = bb.call(ca, &[]);
        let sa = bb.let_(a, None, ia);
        bb.mark_region(sa);
        let cp = bb.path(&["push_with_alloc"]);
        let call = bb.call(cp, &[]);
        let root = bb.block(&[sa], Some(call));

        let c = check_body(&fx, &bb, f_arena, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "Arena Provide<AllocHandle> must check clean: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, a);
        assert_eq!(args[0].pass, UsingPassMode::Convert { fn_key: provide_fn, reborrow: false });

        // CheckedRecord encode/decode round-trip for `UsingPassMode::Convert { reborrow: false }`!
        let h = blaze_own::testing::heap();
        let bytes = encode(&c, h.alloc()).expect("encode Checked with Convert");
        let decoded = decode(&bytes, h.alloc()).expect("decode Checked with Convert");
        assert_eq!(decoded.call_using_args.as_slice(), c.call_using_args.as_slice());
        assert_eq!(encode(&decoded, h.alloc()).expect("re-encode"), bytes);
    }

    // 2. Owned `region h = mk_heap(); push_with_alloc();` -> `Convert { fn_key: provide_fn, reborrow: false }`
    {
        let mut bb = Bb::new();
        let h_pat = bb.bind("h");
        let ch = bb.path(&["mk_heap"]);
        let ih = bb.call(ch, &[]);
        let sh = bb.let_(h_pat, None, ih);
        bb.mark_region(sh);
        let cp = bb.path(&["push_with_alloc"]);
        let call = bb.call(cp, &[]);
        let root = bb.block(&[sh], Some(call));

        let c = check_body(&fx, &bb, f_heap, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "Heap Provide<AllocHandle> must check clean: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, h_pat);
        assert_eq!(args[0].pass, UsingPassMode::Convert { fn_key: provide_fn, reborrow: false });
    }

    // 3. Reference `fn use_ref_arena() using a: &Arena { push_with_alloc(); }` -> `Convert { fn_key: provide_fn, reborrow: true }`
    {
        let mut bb = Bb::new();
        let a = bb.param("a");
        let cp = bb.path(&["push_with_alloc"]);
        let call = bb.call(cp, &[]);
        let root = bb.block(&[], Some(call));

        let c = check_body(&fx, &bb, f_ref, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "&Arena Provide<AllocHandle> must check clean: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, a);
        assert_eq!(args[0].pass, UsingPassMode::Convert { fn_key: provide_fn, reborrow: true });

        let h = blaze_own::testing::heap();
        let bytes = encode(&c, h.alloc()).expect("encode Checked with Convert(reborrow=true)");
        let decoded = decode(&bytes, h.alloc()).expect("decode Checked with Convert(reborrow=true)");
        assert_eq!(decoded.call_using_args.as_slice(), c.call_using_args.as_slice());
    }
}

/// G5 (part 1): Trait-impl `using_params` parity in `impl_sig.rs`:
/// - Matching `using alloc: AllocHandle` checks clean.
/// - Explicit parameter `alloc: AllocHandle` (same `inputs.len()` and type, missing `using`)
///   is rejected with `MethodSignatureMismatch`.
/// - Mismatched `return_region` (`-> Self in alloc` vs `-> Self`) is rejected with
///   `MethodSignatureMismatch`.
#[test]
fn g5_trait_impl_using_parity_accepts_match_and_rejects_mismatch() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);

    let p0 = fx.param(0);
    let r_self = fx.r(Mutbl::Not, p0);
    let alloc_h = fx.strukt("AllocHandle", 0, &[]);
    let alloc_ty = fx.adt(alloc_h, &[]);

    let clone_in = fx.tr("CloneIn", 1, [].into(), &[]);
    let tr_fn = fx.trait_fn(clone_in, "clone_in", true, &[r_self, alloc_ty], p0);
    fx.set_using_params(tr_fn, &[using_p("alloc", 1, Mutbl::Not)]);
    fx.set_return_region(tr_fn, "alloc");

    let good = fx.strukt("Good", 0, &[]);
    let good_ty = fx.adt(good, &[]);
    let r_good = fx.r(Mutbl::Not, good_ty);
    let mk_good = fx.func("mk_good", 0, &[], good_ty, [].into());
    let _ = mk_good;
    let imp_good = fx.imp("impl CloneIn for Good", 0, good_ty, Some((clone_in, &[])), &[], [].into());
    let fn_good = fx.impl_fn(imp_good, "clone_in", true, &[r_good, alloc_ty], good_ty);
    fx.set_using_params(fn_good, &[using_p("alloc", 1, Mutbl::Not)]);
    fx.set_return_region(fn_good, "alloc");

    let bad_explicit = fx.strukt("BadExplicit", 0, &[]);
    let bad_explicit_ty = fx.adt(bad_explicit, &[]);
    let r_bad_explicit = fx.r(Mutbl::Not, bad_explicit_ty);
    let _mk_bad_explicit = fx.func("mk_bad_explicit", 0, &[], bad_explicit_ty, [].into());
    let imp_bad_explicit =
        fx.imp("impl CloneIn for BadExplicit", 0, bad_explicit_ty, Some((clone_in, &[])), &[], [].into());
    // Same `inputs` `[&Self, AllocHandle]`, but NO `using_params` -> must be rejected!
    let fn_bad_explicit =
        fx.impl_fn(imp_bad_explicit, "clone_in", true, &[r_bad_explicit, alloc_ty], bad_explicit_ty);

    let bad_ret_reg = fx.strukt("BadRetReg", 0, &[]);
    let bad_ret_reg_ty = fx.adt(bad_ret_reg, &[]);
    let r_bad_ret_reg = fx.r(Mutbl::Not, bad_ret_reg_ty);
    let _mk_bad_ret_reg = fx.func("mk_bad_ret_reg", 0, &[], bad_ret_reg_ty, [].into());
    let imp_bad_ret_reg =
        fx.imp("impl CloneIn for BadRetReg", 0, bad_ret_reg_ty, Some((clone_in, &[])), &[], [].into());
    let fn_bad_ret_reg =
        fx.impl_fn(imp_bad_ret_reg, "clone_in", true, &[r_bad_ret_reg, alloc_ty], bad_ret_reg_ty);
    fx.set_using_params(fn_bad_ret_reg, &[using_p("alloc", 1, Mutbl::Not)]);
    // Missing `return_region`!
    fx.finish();

    // 1. Matching `using` + `return_region` -> 0 diagnostics.
    {
        let mut bb = Bb::new();
        let _self_p = bb.param("self");
        let _alloc_p = bb.param("alloc");
        let mk = bb.path(&["mk_good"]);
        let call = bb.call(mk, &[]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, fn_good, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "matching impl using clause must check clean: {:?}", c.diags);
    }

    // 2. Explicit param instead of `using` -> `MethodSignatureMismatch`.
    {
        let mut bb = Bb::new();
        let _self_p = bb.param("self");
        let _alloc_p = bb.param("alloc");
        let mk = bb.path(&["mk_bad_explicit"]);
        let call = bb.call(mk, &[]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, fn_bad_explicit, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|d| d.code == DiagCode::MethodSignatureMismatch),
            "explicit param instead of `using` must fail with MethodSignatureMismatch: {:?}",
            c.diags
        );
    }

    // 3. Missing `return_region` -> `MethodSignatureMismatch`.
    {
        let mut bb = Bb::new();
        let _self_p = bb.param("self");
        let _alloc_p = bb.param("alloc");
        let mk = bb.path(&["mk_bad_ret_reg"]);
        let call = bb.call(mk, &[]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, fn_bad_ret_reg, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|d| d.code == DiagCode::MethodSignatureMismatch),
            "missing return_region on impl must fail with MethodSignatureMismatch: {:?}",
            c.diags
        );
    }
}

/// G5 (part 2): Closures capture needed outer `using` capabilities cleanly (zero-cost borrow/copy
/// capture), both for direct `&T` / `&mut T` capabilities and for `Provide<AllocHandle>` + G1
/// receiver-owner binding inside nested blocks.
#[test]
fn g5_closure_captures_outer_using_capability_direct_and_provide() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    let copy = fx.tr("Copy", 1, [].into(), &[]);
    let fn_once = fx.tr("FnOnce", 2, [].into(), &[]);
    let fn_mut = fx.tr("FnMut", 2, [].into(), &[]);
    let fn_ = fx.tr("Fn", 2, [].into(), &[]);
    let provide = fx.tr("Provide", 2, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    fx.lang(LangItem::Copy, copy);
    fx.lang(LangItem::FnOnce, fn_once);
    fx.lang(LangItem::FnMut, fn_mut);
    fx.lang(LangItem::Fn, fn_);
    fx.lang(LangItem::Provide, provide);

    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let r_self = fx.r(Mutbl::Not, p0);
    let provide_fn = fx.trait_fn(provide, "provide", true, &[r_self], p1);

    let unit = fx.unit();
    let u32_ = fx.u32();
    fx.imp("impl Copy for u32", 0, u32_, Some((copy, &[])), &[], [].into());

    let alloc_h = fx.strukt("AllocHandle", 0, &[]);
    let alloc_ty = fx.adt(alloc_h, &[]);
    fx.imp("impl Copy for AllocHandle", 0, alloc_ty, Some((copy, &[])), &[], [].into());

    let arena = fx.strukt("Arena", 0, &[]);
    let arena_ty = fx.adt(arena, &[]);
    let r_arena = fx.r(Mutbl::Not, arena_ty);
    let imp_arena = fx.imp("impl Provide<AllocHandle> for Arena", 0, arena_ty, Some((provide, &[alloc_ty])), &[], [].into());
    fx.impl_fn(imp_arena, "provide", true, &[r_arena], alloc_ty);

    let buf = fx.strukt("Buf", 0, &[]);
    let buf_ty = fx.adt(buf, &[]);
    let rm_buf = fx.r(Mutbl::Mut, buf_ty);
    let buf_imp = fx.imp("impl Buf", 0, buf_ty, None, &[], [].into());
    let push_m = fx.impl_fn(buf_imp, "push", true, &[rm_buf, u32_, alloc_ty], unit);
    fx.set_using_params(push_m, &[using_p("alloc", 2, Mutbl::Not)]);

    let _mk_arena = fx.func("mk_arena", 0, &[], arena_ty, [].into());
    let _mk_buf = fx.func("mk_buf", 0, &[], buf_ty, [].into());

    let f_test = fx.func("closure_captures_out_and_buf", 0, &[], unit, [].into());
    fx.finish();

    // `region out = mk_arena(); let mut v: Buf in out = mk_buf(); { region tmp = mk_arena(); let mut f = |x: u32| v.push(x); f(1u32); }`
    // - Inside the closure, `v.push(x)` resolves `using alloc` via G1+G2 to `out` (`Convert`), NOT `tmp`!
    // - The closure captures BOTH `v` (`ByMutRef`) AND `out` (`ByRef`)!
    let mut bb = Bb::new();
    let out = bb.bind("out");
    let c_out = bb.path(&["mk_arena"]);
    let i_out = bb.call(c_out, &[]);
    let s_out = bb.let_(out, None, i_out);
    bb.mark_region(s_out);

    let v = bb.bind_mut("v");
    bb.pat_in_region(v, "out");
    let cv = bb.path(&["mk_buf"]);
    let iv = bb.call(cv, &[]);
    let sv = bb.let_(v, None, iv);

    let tmp = bb.bind("tmp");
    let c_tmp = bb.path(&["mk_arena"]);
    let i_tmp = bb.call(c_tmp, &[]);
    let s_tmp = bb.let_(tmp, None, i_tmp);
    bb.mark_region(s_tmp);

    let x_pat = bb.bind("x");
    let v_use = bb.local(v);
    let x_use = bb.local(x_pat);
    let push_call = bb.method(v_use, "push", &[x_use]);
    let cl = bb.closure(&[x_pat], push_call);
    let f_pat = bb.bind_mut("f");
    let sf = bb.let_(f_pat, None, cl);

    let f_use = bb.local(f_pat);
    let one = bb.int(Some(crate::body::IntSuffix::Uint(crate::ids::UintTy::U32)));
    let invoke = bb.call(f_use, &[one]);
    let inner = bb.block(&[s_tmp, sf], Some(invoke));
    let root = bb.block(&[s_out, sv], Some(inner));

    let c = check_body(&fx, &bb, f_test, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "closure capturing outer `using` via Provide + G1 must check clean: {:?}", c.diags);

    let args = c.call_using_args_of(push_call);
    assert_eq!(args.len(), 1);
    assert_eq!(args[0].binding, out, "closure call `v.push(x)` must bind `alloc` to `out`, NOT `tmp`");
    assert_eq!(args[0].pass, UsingPassMode::Convert { fn_key: provide_fn, reborrow: false });

    let mut caps: std::vec::Vec<(crate::ids::PatId, CaptureKind)> = (0..c.captures.len())
        .filter(|&i| c.captures.column::<0>()[i] == cl)
        .map(|i| (c.captures.column::<1>()[i], c.captures.column::<2>()[i]))
        .collect();
    caps.sort_unstable_by_key(|&(p, _)| p);
    assert!(
        caps.contains(&(v, CaptureKind::ByMutRef)),
        "closure must capture `v` by `&mut`: {caps:?}"
    );
    assert!(
        caps.contains(&(out, CaptureKind::ByRef)),
        "closure must capture outer capability `out` by `&`: {caps:?}"
    );
}

/// Option A Wave 1: End-to-end `using (alloc: Alloc)` capability checking across call chains:
/// 1. Multi-hop propagation (`mid` with `using (alloc: Alloc)` calling `leaf` and `v.push(x)`
///    both requiring `using (alloc: Alloc)`) resolves cleanly with `CopyLocal` and zero diags.
/// 2. Scoped `Frame` / `Arena` provider (`Frame: Provide<Alloc>`) resolves `mid(1u32)` via
///    `UsingPassMode::Convert { reborrow: false }`.
/// 3. Calling an `Alloc`-requiring function WITHOUT `using (alloc: ...)` or `with`/`region` in
///    scope is rejected at compile time with `DiagCode::MissingCapability` naming `alloc` and
///    `Alloc` (Rule 73).
/// 4. Two coexisting `Frame` bindings in the same scope without disambiguation emit
///    `DiagCode::AmbiguousCapability`.
#[test]
fn using_alloc_resolves_across_call_chain_and_rejects_missing_capability() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    let copy = fx.tr("Copy", 1, [].into(), &[]);
    let provide = fx.tr("Provide", 2, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    fx.lang(LangItem::Copy, copy);
    fx.lang(LangItem::Provide, provide);

    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let r_self = fx.r(Mutbl::Not, p0);
    let provide_fn = fx.trait_fn(provide, "provide", true, &[r_self], p1);

    let unit = fx.unit();
    let u32_ = fx.u32();
    fx.imp("impl Copy for u32", 0, u32_, Some((copy, &[])), &[], [].into());

    let alloc_adt = fx.strukt("Alloc", 0, &[]);
    let alloc_ty = fx.adt(alloc_adt, &[]);
    fx.imp("impl Copy for Alloc", 0, alloc_ty, Some((copy, &[])), &[], [].into());

    let frame_adt = fx.strukt("Frame", 0, &[]);
    let frame_ty = fx.adt(frame_adt, &[]);
    let r_frame = fx.r(Mutbl::Not, frame_ty);
    let imp_frame = fx.imp("impl Provide<Alloc> for Frame", 0, frame_ty, Some((provide, &[alloc_ty])), &[], [].into());
    fx.impl_fn(imp_frame, "provide", true, &[r_frame], alloc_ty);

    let vec_adt = fx.strukt("CapVec", 0, &[]);
    let vec_ty = fx.adt(vec_adt, &[]);
    let rm_vec = fx.r(Mutbl::Mut, vec_ty);
    let vec_imp = fx.imp("impl CapVec", 0, vec_ty, None, &[], [].into());
    let push_m = fx.impl_fn(vec_imp, "push", true, &[rm_vec, u32_, alloc_ty], unit);
    fx.set_using_params(push_m, &[using_p("alloc", 2, Mutbl::Not)]);

    let _mk_frame = fx.func("mk_frame", 0, &[], frame_ty, [].into());
    let leaf_fn = fx.func("leaf_vec", 0, &[u32_, alloc_ty], vec_ty, [].into());
    fx.set_using_params(leaf_fn, &[using_p("alloc", 1, Mutbl::Not)]);
    let mid_fn = fx.func("mid_vec", 0, &[u32_, alloc_ty], vec_ty, [].into());
    fx.set_using_params(mid_fn, &[using_p("alloc", 1, Mutbl::Not)]);

    let f_top_ok = fx.func("top_with_frame", 0, &[], vec_ty, [].into());
    let f_top_missing = fx.func("top_missing_alloc", 0, &[], vec_ty, [].into());
    let f_top_ambig = fx.func("top_ambig_alloc", 0, &[], vec_ty, [].into());
    fx.finish();

    // 1. Multi-hop call chain inside `mid_vec(x: u32) -> CapVec using (alloc: Alloc)`:
    //    `let mut v = leaf_vec(x); v.push(x); v` -> both calls bind `alloc` via `CopyLocal`.
    {
        let mut bb = Bb::new();
        let x = bb.param("x");
        let alloc_p = bb.param("alloc");

        let v = bb.bind_mut("v");
        let leaf_p = bb.path(&["leaf_vec"]);
        let x1 = bb.local(x);
        let call_leaf = bb.call(leaf_p, &[x1]);
        let sv = bb.let_(v, None, call_leaf);

        let v1 = bb.local(v);
        let x2 = bb.local(x);
        let call_push = bb.method(v1, "push", &[x2]);
        let sp = bb.semi(call_push);
        let v_ret = bb.local(v);
        let root = bb.block(&[sv, sp], Some(v_ret));

        let c = check_body(&fx, &bb, mid_fn, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "multi-hop `using (alloc: Alloc)` chain must check clean: {:?}", c.diags);
        let leaf_args = c.call_using_args_of(call_leaf);
        assert_eq!(leaf_args.len(), 1);
        assert_eq!(leaf_args[0].binding, alloc_p);
        assert_eq!(leaf_args[0].pass, UsingPassMode::CopyLocal);

        let push_args = c.call_using_args_of(call_push);
        assert_eq!(push_args.len(), 1);
        assert_eq!(push_args[0].binding, alloc_p);
        assert_eq!(push_args[0].pass, UsingPassMode::CopyLocal);
    }

    // 2. Scoped `Frame` provider (`region frame = mk_frame(); mid_vec(1u32)`) threads `Alloc`
    //    via `Provide::provide(&frame)`.
    {
        let mut bb = Bb::new();
        let frame = bb.bind("frame");
        let mk = bb.path(&["mk_frame"]);
        let init = bb.call(mk, &[]);
        let sf = bb.let_(frame, None, init);
        bb.mark_region(sf);

        let mid = bb.path(&["mid_vec"]);
        let one = bb.int(Some(crate::body::IntSuffix::Uint(crate::ids::UintTy::U32)));
        let call_mid = bb.call(mid, &[one]);
        let root = bb.block(&[sf], Some(call_mid));

        let c = check_body(&fx, &bb, f_top_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "scoped Frame provider must satisfy `using (alloc: Alloc)`: {:?}", c.diags);
        let args = c.call_using_args_of(call_mid);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, frame);
        assert_eq!(args[0].pass, UsingPassMode::Convert { fn_key: provide_fn, reborrow: false });
    }

    // 3. Missing `using (alloc: Alloc)` in scope MUST be rejected at compile time with
    //    `DiagCode::MissingCapability` naming `alloc` and carrying expected type `Alloc`.
    {
        let mut bb = Bb::new();
        let mid = bb.path(&["mid_vec"]);
        let one = bb.int(Some(crate::body::IntSuffix::Uint(crate::ids::UintTy::U32)));
        let call_mid = bb.call(mid, &[one]);
        let root = bb.block(&[], Some(call_mid));

        let c = check_body(&fx, &bb, f_top_missing, root, Plant::None, InferPlant::None);
        let missing = c
            .diags
            .iter()
            .find(|d| d.code == DiagCode::MissingCapability)
            .unwrap_or_else(|| {
                panic!("calling `mid_vec` without `using (alloc: Alloc)` must emit MissingCapability, got {:?}", c.diags)
            });
        assert_eq!(missing.name, Some(Name::of("alloc")), "diagnostic must name the missing capability `alloc`");
        assert!(missing.expected.is_some(), "diagnostic must record expected capability type `Alloc`");
    }

    // 4. Two coexisting `Frame` bindings in the same scope without disambiguation MUST emit
    //    `DiagCode::AmbiguousCapability`.
    {
        let mut bb = Bb::new();
        let f1 = bb.bind("f1");
        let mk1 = bb.path(&["mk_frame"]);
        let i1 = bb.call(mk1, &[]);
        let s1 = bb.let_(f1, None, i1);
        bb.mark_region(s1);

        let f2 = bb.bind("f2");
        let mk2 = bb.path(&["mk_frame"]);
        let i2 = bb.call(mk2, &[]);
        let s2 = bb.let_(f2, None, i2);
        bb.mark_region(s2);

        let mid = bb.path(&["mid_vec"]);
        let one = bb.int(Some(crate::body::IntSuffix::Uint(crate::ids::UintTy::U32)));
        let call_mid = bb.call(mid, &[one]);
        let root = bb.block(&[s1, s2], Some(call_mid));

        let c = check_body(&fx, &bb, f_top_ambig, root, Plant::None, InferPlant::None);
        let ambig = c
            .diags
            .iter()
            .find(|d| d.code == DiagCode::AmbiguousCapability)
            .unwrap_or_else(|| {
                panic!("two coexisting Frame providers must emit AmbiguousCapability, got {:?}", c.diags)
            });
        assert_eq!(ambig.name, Some(Name::of("alloc")));
    }
}
