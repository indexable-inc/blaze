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

/// Track U16: Unified scoped behavioral trait instances via `using` / `with`:
/// 1. Rule 3 (Canonical default fallback): `sort(&mut names)` with no `with` block resolves
///    automatically to `UsingPassMode::CanonicalDefault { witness_adt: NaturalOrd, .. }` (both
///    by-ref `&O` and zero-byte by-value `O`) and round-trips through `CheckedRecord`.
/// 2. Rule 2 + Rule 5 (Explicit `with` on foreign `str`): `with ord = CaseInsensitive { sort(&mut names); }`
///    overrides ordering via the same `using` ABI slot, plus `&dyn OrdStrategy<&str>` via `Unsize`.
/// 3. Stateful runtime comparator: `with ord = WeightedOrd { weights } { sort(&mut items); }`
///    passes `&WeightedOrd` by reference through the unified `using` slot.
/// 4. Rule 1 (Intrinsic & `#[blaze::coherent]` traits refused): `with drop = ...`,
///    `with copy = ...`, and `using c: &C` where `C: CoherentMarker` emit
///    `DiagCode::IntrinsicTraitNotScopable`.
/// 5. Rule 4 (Zero ambiguity): two matching `with` bindings in the same scope frame emit
///    `DiagCode::AmbiguousScopedInstance` carrying `Because::AmbiguousScoped` with both `with`
///    binding names and spans; nested inner `with` cleanly shadows outer `with`.
/// 6. Rule 2 (No spooky local pickup): plain `let x = CaseInsensitive;` is NEVER silently picked up.
#[test]
fn u16_scoped_using_behavioral_trait_instances_and_guardrails() {
    use crate::diag::Because;
    use crate::ids::UintTy;
    use crate::portable::PNode;

    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    let copy = fx.tr("Copy", 1, [].into(), &[]);
    let drop_tr = fx.tr("Drop", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    fx.lang(LangItem::Copy, copy);
    fx.lang(LangItem::Drop, drop_tr);

    let coherent_tr = fx.tr("CoherentMarker", 1, [].into(), &[]);
    fx.coherent(coherent_tr);
    let self_p0 = fx.param(0);
    let sup_coh = fx.bound(coherent_tr, &[self_p0]);
    let sub_of_coherent = fx.tr("SubOfCoherent", 1, std::vec![sup_coh], &[]);

    let unit = fx.unit();
    let u32_ty = fx.u32();
    let str_ty = fx.ty(PNode::Str);
    let r_str = fx.r(Mutbl::Not, str_ty);
    let slice_r_str = fx.ty(PNode::Slice(r_str));
    let rm_slice_r_str = fx.r(Mutbl::Mut, slice_r_str);

    let slice_u32 = fx.ty(PNode::Slice(u32_ty));
    let rm_slice_u32 = fx.r(Mutbl::Mut, slice_u32);

    // Zero-sized strategy witnesses (`size == 0`):
    let natural_ord = fx.strukt("NaturalOrd", 0, &[]);
    let natural_ty = fx.adt(natural_ord, &[]);
    let case_insensitive = fx.strukt("CaseInsensitive", 0, &[]);
    let ci_ty = fx.adt(case_insensitive, &[]);
    let reverse_ord = fx.strukt("ReverseOrd", 0, &[]);
    let rev_ty = fx.adt(reverse_ord, &[]);
    fx.imp("impl Copy for NaturalOrd", 0, natural_ty, Some((copy, &[])), &[], [].into());
    fx.imp("impl Copy for CaseInsensitive", 0, ci_ty, Some((copy, &[])), &[], [].into());
    fx.imp("impl Copy for ReverseOrd", 0, rev_ty, Some((copy, &[])), &[], [].into());

    // Stateful runtime comparator (`WeightedOrd { weights: &u32 }`, non-ZST):
    let r_u32 = fx.r(Mutbl::Not, u32_ty);
    let weighted_ord = fx.strukt("WeightedOrd", 0, &[("weights", r_u32)]);
    let weighted_ty = fx.adt(weighted_ord, &[]);

    // Type without a canonical `Ord` impl (`Unordered`):
    let unordered = fx.strukt("Unordered", 0, &[]);
    let unordered_ty = fx.adt(unordered, &[]);
    let slice_unord = fx.ty(PNode::Slice(unordered_ty));
    let rm_slice_unord = fx.r(Mutbl::Mut, slice_unord);

    // Behavioral trait `OrdStrategy<T, Canonical = NaturalOrd>` (3 generics: Self, T, Canonical):
    let ord_strategy = fx.tr("OrdStrategy", 3, [].into(), &[]);
    fx.trait_defaults(ord_strategy, &[None, Some(natural_ty)]);

    // Strategy impls on foreign `&str`, `u32`, and custom `Unordered`:
    fx.imp(
        "impl OrdStrategy<&str> for NaturalOrd",
        0,
        natural_ty,
        Some((ord_strategy, &[r_str, natural_ty])),
        &[],
        [].into(),
    );
    fx.imp(
        "impl OrdStrategy<&str> for CaseInsensitive",
        0,
        ci_ty,
        Some((ord_strategy, &[r_str, natural_ty])),
        &[],
        [].into(),
    );
    fx.imp(
        "impl OrdStrategy<&str> for ReverseOrd",
        0,
        rev_ty,
        Some((ord_strategy, &[r_str, natural_ty])),
        &[],
        [].into(),
    );
    fx.imp(
        "impl OrdStrategy<u32> for WeightedOrd",
        0,
        weighted_ty,
        Some((ord_strategy, &[u32_ty, natural_ty])),
        &[],
        [].into(),
    );
    fx.imp(
        "impl OrdStrategy<Unordered> for CaseInsensitive",
        0,
        ci_ty,
        Some((ord_strategy, &[unordered_ty, natural_ty])),
        &[],
        [].into(),
    );

    // Constructors:
    let _mk_names = fx.func("mk_names", 0, &[], rm_slice_r_str, [].into());
    let _mk_items = fx.func("mk_items", 0, &[], rm_slice_u32, [].into());
    let _mk_unord = fx.func("mk_unord", 0, &[], rm_slice_unord, [].into());
    let _mk_ci = fx.func("mk_ci", 0, &[], ci_ty, [].into());
    let _mk_rev = fx.func("mk_rev", 0, &[], rev_ty, [].into());
    let _mk_weighted = fx.func("mk_weighted", 0, &[], weighted_ty, [].into());

    // Callee 1: `fn sort<T, O: OrdStrategy<T>>(slice: &mut [T]) using ord: &O`
    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let slice_p0 = fx.ty(PNode::Slice(p0));
    let rm_slice_p0 = fx.r(Mutbl::Mut, slice_p0);
    let r_p1 = fx.r(Mutbl::Not, p1);
    let b_ord = fx.bound(ord_strategy, &[p1, p0, natural_ty]);
    let sort_fn = fx.func("sort", 2, &[rm_slice_p0, r_p1], unit, std::vec![b_ord]);
    fx.set_using_params(sort_fn, &[using_p("ord", 1, Mutbl::Not)]);

    // Callee 2: by-value 0-byte ZST `fn sort_val<T, O: OrdStrategy<T>>(slice: &mut [T]) using ord: O`
    let b_ord_val = fx.bound(ord_strategy, &[p1, p0, natural_ty]);
    let sort_val_fn = fx.func("sort_val", 2, &[rm_slice_p0, p1], unit, std::vec![b_ord_val]);
    fx.set_using_params(sort_val_fn, &[using_p("ord", 1, Mutbl::Not)]);

    // Callee 3: dynamic trait-object `fn sort_dyn(slice: &mut [&str]) using ord: &dyn OrdStrategy<&str>`
    let ex_args = fx.list(&[r_str, natural_ty]);
    let ex_tr = fx.ty(PNode::ExTrait(ord_strategy, ex_args));
    let ex_preds = fx.list(&[ex_tr]);
    let dyn_ord = fx.ty(PNode::Dynamic(ex_preds));
    let r_dyn_ord = fx.r(Mutbl::Not, dyn_ord);
    let sort_dyn_fn = fx.func("sort_dyn", 0, &[rm_slice_r_str, r_dyn_ord], unit, [].into());
    fx.set_using_params(sort_dyn_fn, &[using_p("ord", 1, Mutbl::Not)]);

    // Callee 4: forbidden `#[blaze::coherent]` trait (and subtrait) in `using` clause:
    let b_coh = fx.bound(coherent_tr, &[p0]);
    let r_p0 = fx.r(Mutbl::Not, p0);
    let bad_coherent_fn = fx.func("bad_coherent", 1, &[r_p0], unit, std::vec![b_coh]);
    fx.set_using_params(bad_coherent_fn, &[using_p("coh", 0, Mutbl::Not)]);

    let b_sub_coh = fx.bound(sub_of_coherent, &[p0]);
    let bad_sub_coherent_fn = fx.func("bad_sub_coherent", 1, &[r_p0], unit, std::vec![b_sub_coh]);
    fx.set_using_params(bad_sub_coherent_fn, &[using_p("sub_coh", 0, Mutbl::Not)]);

    // Plain Rust 2024 helper (no `using`):
    let _plain_id = fx.func("plain_id", 0, &[u32_ty], u32_ty, [].into());

    // Test owner functions:
    let f_default = fx.func("test_default_fallback", 0, &[], unit, [].into());
    let f_default_val = fx.func("test_default_val_zst", 0, &[], unit, [].into());
    let f_with_ci = fx.func("test_with_ci", 0, &[], unit, [].into());
    let f_with_dyn = fx.func("test_with_dyn", 0, &[], unit, [].into());
    let f_stateful = fx.func("test_stateful_weighted", 0, &[], unit, [].into());
    let f_bad_drop = fx.func("test_bad_with_drop", 0, &[], unit, [].into());
    let f_bad_copy = fx.func("test_bad_with_copy", 0, &[], unit, [].into());
    let f_bad_coh = fx.func("test_bad_coherent_using", 0, &[], unit, [].into());
    let f_bad_sub_coh = fx.func("test_bad_sub_coherent_using", 0, &[], unit, [].into());
    let f_ambig = fx.func("test_ambiguous_with", 0, &[], unit, [].into());
    let f_shadow = fx.func("test_nested_shadowing", 0, &[], unit, [].into());
    let f_no_spooky = fx.func("test_no_spooky_local", 0, &[], unit, [].into());
    let f_plain_2024 = fx.func("test_plain_2024", 0, &[], u32_ty, [].into());
    fx.finish();

    // 1a. Canonical default fallback (`sort(&mut names)` with no `with` block -> NaturalOrd by-ref).
    {
        let mut bb = Bb::new();
        let mn = bb.path(&["mk_names"]);
        let names = bb.call(mn, &[]);
        let sf = bb.path(&["sort"]);
        let call = bb.call(sf, &[names]);
        let root = bb.block(&[], Some(call));

        let c = check_body(&fx, &bb, f_default, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "canonical default fallback must check clean: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(
            args[0].pass,
            UsingPassMode::CanonicalDefault { witness_adt: natural_ord, by_ref: true }
        );

        let h = blaze_own::testing::heap();
        let bytes = encode(&c, h.alloc()).expect("encode Checked with CanonicalDefault(by_ref=true)");
        let decoded = decode(&bytes, h.alloc()).expect("decode Checked with CanonicalDefault(by_ref=true)");
        assert_eq!(decoded.call_using_args.as_slice(), c.call_using_args.as_slice());
        assert_eq!(encode(&decoded, h.alloc()).expect("re-encode"), bytes);
    }

    // 1b. Canonical default fallback by value (`sort_val(&mut names)` -> 0-byte ZST by value).
    {
        let mut bb = Bb::new();
        let mn = bb.path(&["mk_names"]);
        let names = bb.call(mn, &[]);
        let sf = bb.path(&["sort_val"]);
        let call = bb.call(sf, &[names]);
        let root = bb.block(&[], Some(call));

        let c = check_body(&fx, &bb, f_default_val, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "by-value canonical default must check clean: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(
            args[0].pass,
            UsingPassMode::CanonicalDefault { witness_adt: natural_ord, by_ref: false }
        );
    }

    // 2a. Explicit `with ord = CaseInsensitive { sort(&mut names); }` overriding ordering on `&str`.
    {
        let mut bb = Bb::new();
        let ord = bb.bind("ord");
        let mc = bb.path(&["mk_ci"]);
        let ic = bb.call(mc, &[]);
        let s_with = bb.let_(ord, None, ic);
        bb.mark_with(s_with);

        let mn = bb.path(&["mk_names"]);
        let names = bb.call(mn, &[]);
        let sf = bb.path(&["sort"]);
        let call = bb.call(sf, &[names]);
        let root = bb.block(&[s_with], Some(call));

        let c = check_body(&fx, &bb, f_with_ci, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "explicit `with ord = CaseInsensitive` must check clean: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, ord);
        assert_eq!(args[0].pass, UsingPassMode::Borrow { mutbl: Mutbl::Not });
    }

    // 2b. Explicit `with ord = CaseInsensitive { sort_dyn(&mut names); }` -> `UsingPassMode::Unsize`.
    {
        let mut bb = Bb::new();
        let ord = bb.bind("ord");
        let mc = bb.path(&["mk_ci"]);
        let ic = bb.call(mc, &[]);
        let s_with = bb.let_(ord, None, ic);
        bb.mark_with(s_with);

        let mn = bb.path(&["mk_names"]);
        let names = bb.call(mn, &[]);
        let sf = bb.path(&["sort_dyn"]);
        let call = bb.call(sf, &[names]);
        let root = bb.block(&[s_with], Some(call));

        let c = check_body(&fx, &bb, f_with_dyn, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "dynamic `&dyn OrdStrategy` unsize must check clean: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, ord);
        assert_eq!(args[0].pass, UsingPassMode::Unsize { reborrow: false });

        let h = blaze_own::testing::heap();
        let bytes = encode(&c, h.alloc()).expect("encode Checked with Unsize");
        let decoded = decode(&bytes, h.alloc()).expect("decode Checked with Unsize");
        assert_eq!(decoded.call_using_args.as_slice(), c.call_using_args.as_slice());
        assert_eq!(encode(&decoded, h.alloc()).expect("re-encode"), bytes);
    }

    // 3. Stateful runtime comparator `with ord = WeightedOrd { weights } { sort(&mut items); }`.
    {
        let mut bb = Bb::new();
        let ord = bb.bind("ord");
        let mw = bb.path(&["mk_weighted"]);
        let iw = bb.call(mw, &[]);
        let s_with = bb.let_(ord, None, iw);
        bb.mark_with(s_with);

        let mi = bb.path(&["mk_items"]);
        let items = bb.call(mi, &[]);
        let sf = bb.path(&["sort"]);
        let call = bb.call(sf, &[items]);
        let root = bb.block(&[s_with], Some(call));

        let c = check_body(&fx, &bb, f_stateful, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "stateful `WeightedOrd` comparator must check clean: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, ord);
        assert_eq!(args[0].pass, UsingPassMode::Borrow { mutbl: Mutbl::Not });
    }

    // 4a. Rule 1: `with drop = ...` MUST be refused with `DiagCode::IntrinsicTraitNotScopable`.
    {
        let mut bb = Bb::new();
        let d = bb.bind("drop");
        let mc = bb.path(&["mk_ci"]);
        let ic = bb.call(mc, &[]);
        let s_with = bb.let_(d, None, ic);
        bb.mark_with(s_with);
        let root = bb.block(&[s_with], None);

        let c = check_body(&fx, &bb, f_bad_drop, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|diag| diag.code == DiagCode::IntrinsicTraitNotScopable),
            "`with drop = ...` MUST emit IntrinsicTraitNotScopable, got {:?}",
            c.diags
        );
    }

    // 4b. Rule 1: `with copy = ...` MUST be refused with `DiagCode::IntrinsicTraitNotScopable`.
    {
        let mut bb = Bb::new();
        let cp = bb.bind("copy");
        let mc = bb.path(&["mk_ci"]);
        let ic = bb.call(mc, &[]);
        let s_with = bb.let_(cp, None, ic);
        bb.mark_with(s_with);
        let root = bb.block(&[s_with], None);

        let c = check_body(&fx, &bb, f_bad_copy, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|diag| diag.code == DiagCode::IntrinsicTraitNotScopable),
            "`with copy = ...` MUST emit IntrinsicTraitNotScopable, got {:?}",
            c.diags
        );
    }

    // 4c. Rule 1: callee requiring `#[blaze::coherent]` trait via `using` MUST be refused.
    {
        let mut bb = Bb::new();
        let bc = bb.path(&["bad_coherent"]);
        let call = bb.call(bc, &[]);
        let root = bb.block(&[], Some(call));

        let c = check_body(&fx, &bb, f_bad_coh, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|diag| diag.code == DiagCode::IntrinsicTraitNotScopable),
            "`#[blaze::coherent]` trait in `using` MUST emit IntrinsicTraitNotScopable, got {:?}",
            c.diags
        );
    }

    // 4d. Rule 1: behavioral trait inheriting from `#[blaze::coherent]` supertrait MUST also be refused.
    {
        let mut bb = Bb::new();
        let bc = bb.path(&["bad_sub_coherent"]);
        let call = bb.call(bc, &[]);
        let root = bb.block(&[], Some(call));

        let c = check_body(&fx, &bb, f_bad_sub_coh, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|diag| diag.code == DiagCode::IntrinsicTraitNotScopable),
            "subtrait of `#[blaze::coherent]` in `using` MUST emit IntrinsicTraitNotScopable, got {:?}",
            c.diags
        );
    }

    // 5a. Rule 4: two active `with` bindings matching in the same scope MUST emit
    //     `DiagCode::AmbiguousScopedInstance` naming BOTH conflicting `with` bindings & spans.
    {
        let mut bb = Bb::new();
        let ord1 = bb.bind("ord1");
        let mc = bb.path(&["mk_ci"]);
        let ic = bb.call(mc, &[]);
        let s1 = bb.let_(ord1, None, ic);
        bb.mark_with(s1);

        let ord2 = bb.bind("ord2");
        let mr = bb.path(&["mk_rev"]);
        let ir = bb.call(mr, &[]);
        let s2 = bb.let_(ord2, None, ir);
        bb.mark_with(s2);

        let mn = bb.path(&["mk_names"]);
        let names = bb.call(mn, &[]);
        let sf = bb.path(&["sort"]);
        let call = bb.call(sf, &[names]);
        let root = bb.block(&[s1, s2], Some(call));

        let c = check_body(&fx, &bb, f_ambig, root, Plant::None, InferPlant::None);
        let ambig = c
            .diags
            .iter()
            .find(|d| d.code == DiagCode::AmbiguousScopedInstance)
            .unwrap_or_else(|| {
                panic!(
                    "two matching `with` bindings in one scope MUST emit AmbiguousScopedInstance, got {:?}",
                    c.diags
                )
            });
        assert!(
            matches!(
                ambig.because,
                Some(Because::AmbiguousScoped { first_name, second_name, .. })
                    if first_name == Name::of("ord1") && second_name == Name::of("ord2")
            ),
            "AmbiguousScopedInstance must name both conflicting `with` bindings, got {:?}",
            ambig.because
        );
    }

    // 5b. Lexical shadowing: nested inner `with ord = CaseInsensitive` cleanly shadows outer
    //     `with ord = ReverseOrd` with 0 ambiguity.
    {
        let mut bb = Bb::new();
        let outer = bb.bind("outer_ord");
        let mr = bb.path(&["mk_rev"]);
        let ir = bb.call(mr, &[]);
        let s_outer = bb.let_(outer, None, ir);
        bb.mark_with(s_outer);

        let inner = bb.bind("inner_ord");
        let mc = bb.path(&["mk_ci"]);
        let ic = bb.call(mc, &[]);
        let s_inner = bb.let_(inner, None, ic);
        bb.mark_with(s_inner);

        let mn = bb.path(&["mk_names"]);
        let names = bb.call(mn, &[]);
        let sf = bb.path(&["sort"]);
        let call = bb.call(sf, &[names]);
        let inner_blk = bb.block(&[s_inner], Some(call));
        let root = bb.block(&[s_outer], Some(inner_blk));

        let c = check_body(&fx, &bb, f_shadow, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "nested `with` shadowing must check clean: {:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, inner, "inner `with` MUST shadow outer `with`");
    }

    // 6. Rule 2: random local variable `let x = CaseInsensitive;` is NEVER silently picked up!
    //    `Unordered` has no canonical default `NaturalOrd` impl, only `CaseInsensitive`, so
    //    without `with` this MUST fail with `MissingCapability` instead of picking up `x`.
    {
        let mut bb = Bb::new();
        let x = bb.bind("x");
        let mc = bb.path(&["mk_ci"]);
        let ic = bb.call(mc, &[]);
        let s_local = bb.let_(x, None, ic);
        // Deliberately NOT marked with `bb.mark_with(s_local)`!

        let mu = bb.path(&["mk_unord"]);
        let unord = bb.call(mu, &[]);
        let sf = bb.path(&["sort"]);
        let call = bb.call(sf, &[unord]);
        let root = bb.block(&[s_local], Some(call));

        let c = check_body(&fx, &bb, f_no_spooky, root, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|d| d.code == DiagCode::MissingCapability),
            "random local `let x = CaseInsensitive;` must NOT be silently picked up without `with`: {:?}",
            c.diags
        );
        assert!(
            c.call_using_args_of(call).is_empty(),
            "random local must not be bound as a using arg"
        );
    }

    // 7. Plain Rust 2024 function with no `using` / `with` stays 100% untouched (O(1) fast path).
    {
        let mut bb = Bb::new();
        let pf = bb.path(&["plain_id"]);
        let n = bb.int(Some(crate::body::IntSuffix::Uint(UintTy::U32)));
        let call = bb.call(pf, &[n]);
        let root = bb.block(&[], Some(call));

        let c = check_body(&fx, &bb, f_plain_2024, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "plain Rust 2024 body must check clean: {:?}", c.diags);
        assert!(c.call_using_args.is_empty());
    }
}
