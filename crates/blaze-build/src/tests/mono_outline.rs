//! Rule 23 causal & E2E native execution tests for Phase 1A General MIR/Body Monomorphic Region
//! Outlining through `plan_mono_outlines` and `build_mono_outline`.
//!
//! Proves:
//! 1. A generic function with a conversion prefix (`convert(&p)` — modeling `AsRef<Path>` /
//!    `Into<String>` with zero hardcoded trait names) instantiated at 3 distinct concrete `Drop`
//!    types produces **1** shared monomorphic outlined body (`outlined_regions == 1`,
//!    `unique_mono_bodies == 1`), NOT 3 copies, AND executes natively with identical return values
//!    AND exact Rust drop order (`inner` concrete local drops inside the shared helper *before*
//!    the generic parameter drops in the thunk).
//! 2. A generic function with a cold concrete error/panic suffix (`!`) outlines that suffix **1×**
//!    across 3 different concrete `T`s while preserving hot-path execution.
//! 3. Negative soundness tests: functions using `T` throughout, calling `TypeId::of::<T>()`, or
//!    explicitly dropping `T` mid-region are NOT unsoundly outlined.

use blaze_typeck::{
    BinOp, Expr, ExprId, InferCtx, IntTy, ItemKey, List, Mutbl, Needs, Outcome, PNode, PortableTys,
    Stmt, UintTy,
};
#[cfg(target_arch = "aarch64")]
use blaze_typeck::{FieldInit, Name, PTy, StructBase};

use super::{
    BodyBuf, Built, Global, I32, MAIN, TestAdts, TestWorld, UNIT, build_instance,
    direct_lir::compare_outline, emits, g_lit, g_world,
};
#[cfg(target_arch = "aarch64")]
use super::{DROP_IN_PLACE, DROPPED, G_DROP, Subst, host_g_drop, run_native_with};

const PROCESS_FN: ItemKey = ItemKey(701);
const EXTRACT_FN: ItemKey = ItemKey(702);
const COLD_CHECK_FN: ItemKey = ItemKey(703);
const PANIC_COLD_FN: ItemKey = ItemKey(704);
const TYPE_ID_FN: ItemKey = ItemKey(705);
const DROP_GENERIC_FN: ItemKey = ItemKey(706);

const WRAP_A: ItemKey = ItemKey(710);
const WRAP_B: ItemKey = ItemKey(711);
const WRAP_C: ItemKey = ItemKey(712);

const WRAP_A_DROP: ItemKey = ItemKey(720);
const WRAP_B_DROP: ItemKey = ItemKey(721);
const WRAP_C_DROP: ItemKey = ItemKey(722);

fn single_outline(built: &Built<Global>) -> crate::Instance {
    let mut outlines = built.refs.iter().filter(|r| r.item == crate::MONO_OUTLINE_ITEM);
    let Some(first) = outlines.next() else { panic!("thunk must call a monomorphic helper") };
    assert!(outlines.next().is_none(), "thunk must reference exactly one monomorphic helper");
    *first
}

#[test]
fn tracked_generic_outline_forwards_the_inherited_location() {
    use blaze_lir::{Block, Op, Ty};

    fn assert_forwarded(built: &Built<Global>, callee: ItemKey) {
        let view = built.func.view();
        let Some(location) = view.params(Block(0)).last() else { panic!("entry caller location") };
        assert_eq!(view.tys[location], Ty::PTR.0);
        assert!(view.datas.is_empty(), "the entry forwards its location without making one");
        let Some(args) = (0..view.len()).find_map(|inst| {
            let op = view.op(inst);
            if !matches!(op, Op::Call | Op::Invoke | Op::TailCall) {
                return None;
            }
            let mut operands = view.operands(inst);
            let reference = view.reference(operands.reference());
            if built.refs.get(crate::u32_to_usize(reference.place))?.item != callee {
                return None;
            }
            let sig = view.sig(operands.sig());
            assert_eq!(sig.params.len(), 2);
            assert_eq!(sig.params[1].ty, Ty::PTR.0);
            if op == Op::Invoke {
                operands.block();
                operands.block();
            }
            Some(operands.values().0)
        }) else { panic!("direct call to the expected callee") };
        assert_eq!(args.len(), 2);
        let Ok(index) = u32::try_from(location) else { panic!("fixture index") };
        assert_eq!(args[1], index);
    }

    let heap = blaze_own::testing::heap().alloc();
    let mut w = TestWorld::new();
    w.generic_func(PROCESS_FN.0, "tracked_len", 1, &[I32], I32);
    w.func(EXTRACT_FN.0, "tracked_leaf", &[I32], I32);
    with alloc = heap {
        w.tracked.0.push(PROCESS_FN);
        w.tracked.0.push(EXTRACT_FN);
    }

    let mut b = BodyBuf::new();
    let base = b.bind("base");
    with alloc = heap { b.params.0.push(base); }
    let mut tail = b.local(base);
    for step in 1..=8 {
        let step = b.int(step, None);
        tail = b.bin(BinOp::Add, tail, step);
    }
    let tail = b.call("tracked_leaf", &[tail]);
    let root = b.block(&[], Some(tail));
    let view = b.view(PROCESS_FN, root);
    let checked = check_body(&w, &b, PROCESS_FN, root);
    let Some(sig) = w.sig(PROCESS_FN) else { panic!("missing fixture signature") };
    let mut ground = PortableTys::new_in(heap);
    let ty = match ground.intern(I32) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let thunk = match build_instance(&w, &b, PROCESS_FN, root, &[ty], &mut ground) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let Some(&instance) = thunk.refs.iter().find(|r| r.item == crate::MONO_OUTLINE_ITEM) else {
        panic!("tracked generic fn must call a shared outline");
    };
    let Some(target) = crate::mono_outline_of(instance, ground.view()) else {
        panic!("valid mono_outline target");
    };
    assert_eq!(target.caps, crate::UsingCapList::CALLER_LOCATION);
    let adts = TestAdts { world: &w, body: &b };
    let caps = match crate::Adts::using_caps(&adts, instance, &mut ground) {
        Ok(caps) => caps,
        Err(err) => panic!("outline capabilities: {err:?}"),
    };
    assert_eq!(caps,
        crate::UsingCapQuery::Known(crate::UsingCapList::CALLER_LOCATION));
    assert_forwarded(&thunk, crate::MONO_OUTLINE_ITEM);

    let helper = compare_outline(&view, &checked, &sig, instance, &mut ground, &adts);
    assert_forwarded(&helper, EXTRACT_FN);
}

#[cfg(target_arch = "aarch64")]
#[expect(unsafe_code, reason = "read the tag at the fixture address")]
extern "C" fn host_extract_tag(ptr: *const i32) -> i32 {
    // SAFETY: test-only host fn reading the `i32` field at offset 0 of `WrapA`/`WrapB`/`WrapC`.
    unsafe { *ptr }
}

#[cfg(target_arch = "aarch64")]
#[expect(unsafe_code, reason = "read the live A wrapper passed to drop glue")]
extern "C" fn host_wrap_a_drop(ptr: *mut i32) {
    // SAFETY: test-only host drop logging `1000 + x` for WrapA.
    let x = unsafe { *ptr };
    DROPPED.with(|d| d.borrow_mut().push(1000 + x));
}

#[cfg(target_arch = "aarch64")]
#[expect(unsafe_code, reason = "read the live B wrapper passed to drop glue")]
extern "C" fn host_wrap_b_drop(ptr: *mut i32) {
    // SAFETY: test-only host drop logging `2000 + x` for WrapB.
    let x = unsafe { *ptr };
    DROPPED.with(|d| d.borrow_mut().push(2000 + x));
}

#[cfg(target_arch = "aarch64")]
#[expect(unsafe_code, reason = "read the live C wrapper passed to drop glue")]
extern "C" fn host_wrap_c_drop(ptr: *mut i32) {
    // SAFETY: test-only host drop logging `3000 + x` for WrapC.
    let x = unsafe { *ptr };
    DROPPED.with(|d| d.borrow_mut().push(3000 + x));
}

fn check_body(
    w: &TestWorld,
    b: &BodyBuf,
    owner: ItemKey,
    root: ExprId,
) -> blaze_typeck::Checked<'static> {
    let view = b.view(owner, root);
    let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
    match blaze_typeck::check(
        &view,
        w,
        &mut cx,
        &Needs::new_in(blaze_own::testing::heap().alloc()),
        blaze_own::testing::heap().alloc(),
    ) {
        Ok(Outcome::Done(c)) => {
            assert!(c.diags.is_empty(), "typeck diagnostics: {:?}", c.diags);
            c
        }
        other => panic!("typeck did not finish: {:?}", other.err()),
    }
}

/// Builds a generic function:
/// ```text
/// fn process<P>(p: P, base: i32) -> i32 {
///     let extracted: i32 = extract(&p);          // generic conversion (like p.as_ref() / s.into())
///     let inner = G { x: 100 };                  // concrete Drop guard inside outlined suffix
///     let a = extracted + base;
///     let b = a + 3;
///     let c = b + 5;
///     let d = c + 7;
///     let e = d + 11;
///     e + base                                   // >= 12 concrete exprs
/// }
/// ```
/// Instantiates for 3 distinct `Drop` wrapper types (`WrapA`, `WrapB`, `WrapC`), verifies:
/// - `outlined_regions == 1`, `unique_mono_bodies == 1` (all 3 call the exact same `MONO_OUTLINE_ITEM`),
/// - `build_mono_outline` compiles the shared body **1×** with `subst.args = &[]`,
/// - Native ARM64 execution returns exact sums AND drops `inner` (`100`) BEFORE `WrapA`/`WrapB`/`WrapC`!
#[test]
fn as_ref_style_generic_outlines_1x_across_three_types_with_exact_drop_order() {
    let mut w = TestWorld::new();
    let _g = g_world(&mut w);

    // Three distinct concrete wrapper types, each with its own Drop impl.
    w.strukt(WRAP_A.0, "WrapA", &[("v", I32)]);
    w.strukt(WRAP_B.0, "WrapB", &[("v", I32)]);
    w.strukt(WRAP_C.0, "WrapC", &[("v", I32)]);
    let wrap_a = PNode::Adt(WRAP_A, List::EMPTY);
    let wrap_b = PNode::Adt(WRAP_B, List::EMPTY);
    let wrap_c = PNode::Adt(WRAP_C, List::EMPTY);

    let ref_mut_a = PNode::Ref(Mutbl::Mut, w.ty(wrap_a));
    let ref_mut_b = PNode::Ref(Mutbl::Mut, w.ty(wrap_b));
    let ref_mut_c = PNode::Ref(Mutbl::Mut, w.ty(wrap_c));
    w.func(WRAP_A_DROP.0, "wrap_a_drop", &[ref_mut_a], UNIT);
    w.func(WRAP_B_DROP.0, "wrap_b_drop", &[ref_mut_b], UNIT);
    w.func(WRAP_C_DROP.0, "wrap_c_drop", &[ref_mut_c], UNIT);
    with alloc = blaze_own::testing::heap().alloc() {
        w.drops.0.push((WRAP_A, WRAP_A_DROP));
        w.drops.0.push((WRAP_B, WRAP_B_DROP));
        w.drops.0.push((WRAP_C, WRAP_C_DROP));
    }

    // `fn extract<P>(p: &P) -> i32` (generic conversion like `AsRef::as_ref`).
    let param0 = w.ty(PNode::Param(0));
    let ref_param0 = PNode::Ref(Mutbl::Not, param0);
    w.generic_func(EXTRACT_FN.0, "extract", 1, &[ref_param0], I32);

    // `fn process<P>(p: P, base: i32) -> i32`
    w.generic_func(PROCESS_FN.0, "process", 1, &[PNode::Param(0), I32], I32);
    w.func(MAIN.0, "main", &[], I32);

    let mut b = BodyBuf::new();
    let p_pat = b.bind("p");
    let base_pat = b.bind("base");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(p_pat);
        b.params.0.push(base_pat);
    }

    // stmt 0: `let extracted = extract(&p);`
    let extracted_pat = b.bind("extracted");
    let p_local = b.local(p_pat);
    let ref_p = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: p_local });
    let ext_call = b.call("extract", &[ref_p]);
    let s0 = Stmt::Let { pat: extracted_pat, ty: None, init: Some(ext_call), else_: None };

    // stmt 1: `let inner = G { x: 100 };` (concrete Drop inside the outlined suffix!)
    let inner_pat = b.bind("inner");
    let inner_init = g_lit(&mut b, 100);
    let s1 = Stmt::Let { pat: inner_pat, ty: None, init: Some(inner_init), else_: None };

    // stmts 2..6 + tail: >= 12 concrete exprs using `extracted` and `base`
    let a_pat = b.bind("a");
    let ex_l = b.local(extracted_pat);
    let base_l1 = b.local(base_pat);
    let a_init = b.bin(BinOp::Add, ex_l, base_l1);
    let s2 = Stmt::Let { pat: a_pat, ty: None, init: Some(a_init), else_: None };

    let b_pat = b.bind("b");
    let a_l = b.local(a_pat);
    let k3 = b.int(3, None);
    let b_init = b.bin(BinOp::Add, a_l, k3);
    let s3 = Stmt::Let { pat: b_pat, ty: None, init: Some(b_init), else_: None };

    let c_pat = b.bind("c");
    let b_l = b.local(b_pat);
    let k5 = b.int(5, None);
    let c_init = b.bin(BinOp::Add, b_l, k5);
    let s4 = Stmt::Let { pat: c_pat, ty: None, init: Some(c_init), else_: None };

    let d_pat = b.bind("d");
    let c_l = b.local(c_pat);
    let k7 = b.int(7, None);
    let d_init = b.bin(BinOp::Add, c_l, k7);
    let s5 = Stmt::Let { pat: d_pat, ty: None, init: Some(d_init), else_: None };

    let e_pat = b.bind("e");
    let d_l = b.local(d_pat);
    let k11 = b.int(11, None);
    let e_init = b.bin(BinOp::Add, d_l, k11);
    let s6 = Stmt::Let { pat: e_pat, ty: None, init: Some(e_init), else_: None };

    let e_l = b.local(e_pat);
    let base_l2 = b.local(base_pat);
    let tail = b.bin(BinOp::Add, e_l, base_l2);
    let proc_root = b.block(&[s0, s1, s2, s3, s4, s5, s6], Some(tail));

    // Check plan directly (Rule 23).
    let checked = check_body(&w, &b, PROCESS_FN, proc_root);
    let Some(proc_sig) = w.sig(PROCESS_FN) else { panic!("missing fixture signature") };
    let opts = crate::OutlineOpts::for_generic(1);
    let view = b.view(PROCESS_FN, proc_root);
    let exec = match crate::exec_body(&view, &checked, blaze_own::Alloc::global()) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let plan = match crate::plan_mono_outlines(&exec, &proc_sig, &opts, blaze_own::testing::heap().alloc()) {
        Ok(value) => value,
        Err(err) => panic!("plan monomorphic outlines: {err:?}"),
    };
    assert_eq!(plan.stats.outlined_regions, 1, "must outline 1 monomorphic suffix");
    let Some(region) = plan.regions().first() else { panic!("one region") };
    assert_eq!(region.live_ins().len(), 2, "live-ins: (base: i32, extracted: i32)");

    // Build 3 generic monomorphizations: WrapA, WrapB, WrapC.
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let g_a = match ground.intern(wrap_a) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let g_b = match ground.intern(wrap_b) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let g_c = match ground.intern(wrap_c) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    #[cfg(target_arch = "aarch64")]
    let g_g = match ground.intern(_g) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };

    let thunk_a = match build_instance(&w, &b, PROCESS_FN, proc_root, &[g_a], &mut ground) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let thunk_b = match build_instance(&w, &b, PROCESS_FN, proc_root, &[g_b], &mut ground) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let thunk_c = match build_instance(&w, &b, PROCESS_FN, proc_root, &[g_c], &mut ground) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };

    // Rule 23 causal proof: all 3 thunks reference the EXACT SAME single `MONO_OUTLINE_ITEM` instance!
    let shared_inst = single_outline(&thunk_a);
    assert_eq!(shared_inst, single_outline(&thunk_b), "WrapA and WrapB must share the same helper");
    assert_eq!(shared_inst, single_outline(&thunk_c), "WrapA and WrapC must share the same helper");

    // Symbolic AIR lowering (effect checking with `PNode::Param(0)`) must NOT outline into
    // `MONO_OUTLINE_ITEM`, so cold-branch effects stay inline and no synthetic key leaks into reads.
    let alloc = blaze_own::testing::heap().alloc();
    let mut sym_ground = PortableTys::new_in(alloc);
    let sym_p = match sym_ground.intern(PNode::Param(0)) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut sym_subst = crate::Subst { args: &[sym_p], ground: &mut sym_ground, scratch: alloc };
    let sym_air = match crate::lower_checked_to_air(
        &b.view(PROCESS_FN, proc_root),
        &checked,
        &proc_sig,
        &mut sym_subst,
        &TestAdts { world: &w, body: &b },
        alloc,
    ) {
        Ok(air) => air,
        Err(err) => panic!("symbolic AIR lowering succeeds: {err:?}"),
    };
    let sym_air = blaze_own::LinearGuard::new(sym_air, |air| blaze_own::DropWith::drop_with(air, alloc));
    assert!(
        !sym_air.refs.contains(&crate::MONO_OUTLINE_ITEM),
        "symbolic AIR lowering must never emit synthetic MONO_OUTLINE_ITEM callees"
    );
    drop(sym_air);

    let Some(target) = crate::mono_outline_of(shared_inst, ground.view()) else {
        panic!("valid mono_outline target");
    };
    assert_eq!(target.owner, PROCESS_FN);
    assert_eq!(target.region_index, 0);
    assert_eq!(target.region_key, region.key);

    let shared_mono = compare_outline(
        &b.view(PROCESS_FN, proc_root), &checked, &proc_sig, shared_inst, &mut ground,
        &TestAdts { world: &w, body: &b },
    );
    emits(&shared_mono, &[]);

    // Native ARM64 E2E execution proving return values AND exact drop order `[100, 1001, 100, 2002, 100, 3003]`!
    #[cfg(target_arch = "aarch64")]
    {
        // Build `main`: calls `process(WrapA { v: 1 }, 10) + process(WrapB { v: 2 }, 20) + process(WrapC { v: 3 }, 30)`.
        // Expected per call: `v + 2*base + 26`:
        // - WrapA(1), base=10 -> 1 + 20 + 26 = 47; drops: inner G(100), then WrapA(1001)
        // - WrapB(2), base=20 -> 2 + 40 + 26 = 68; drops: inner G(100), then WrapB(2002)
        // - WrapC(3), base=30 -> 3 + 60 + 26 = 89; drops: inner G(100), then WrapC(3003)
        // Total = 47 + 68 + 89 = 204!
        let mut mb = BodyBuf::new();
        let make_wrap = |mb: &mut BodyBuf, name: &str, v: u128| {
            let path = mb.path(name);
            let val = mb.int(v, None);
            let Ok(start) = u32::try_from(mb.field_inits.0.len()) else { panic!("fixture index") };
            with alloc = blaze_own::testing::heap().alloc() {
                mb.field_inits.0.push(FieldInit { name: Name::of("v"), expr: val });
            }
            mb.e(Expr::Struct { path, fields: List { start, len: 1 }, base: StructBase::None })
        };
        let wa = make_wrap(&mut mb, "WrapA", 1);
        let b10 = mb.int(10, None);
        let call_a = mb.call("process", &[wa, b10]);
        let r1 = mb.bind("r1");

        let wb = make_wrap(&mut mb, "WrapB", 2);
        let b20 = mb.int(20, None);
        let call_b = mb.call("process", &[wb, b20]);
        let r2 = mb.bind("r2");

        let wc = make_wrap(&mut mb, "WrapC", 3);
        let b30 = mb.int(30, None);
        let call_c = mb.call("process", &[wc, b30]);
        let r3 = mb.bind("r3");

        let r1_l = mb.local(r1);
        let r2_l = mb.local(r2);
        let s12 = mb.bin(BinOp::Add, r1_l, r2_l);
        let r3_l = mb.local(r3);
        let sum = mb.bin(BinOp::Add, s12, r3_l);
        let mroot = mb.block(
            &[
                Stmt::Let { pat: r1, ty: None, init: Some(call_a), else_: None },
                Stmt::Let { pat: r2, ty: None, init: Some(call_b), else_: None },
                Stmt::Let { pat: r3, ty: None, init: Some(call_c), else_: None },
            ],
            Some(sum),
        );
        let main_built = match build_instance(&w, &mb, MAIN, mroot, &[], &mut ground) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };

        // Build drop glues for G, WrapA, WrapB, WrapC.
        let mut gb = BodyBuf::new();
        let dp = gb.bind("to_drop");
        with alloc = blaze_own::testing::heap().alloc() {
            gb.params.0.push(dp);
        }
        let groot = gb.block(&[], None);
        let g_checked = check_body(&w, &gb, DROP_IN_PLACE, groot);
        let Some(dsig) = w.sig(DROP_IN_PLACE) else { panic!("missing fixture signature") };
        let mut make_glue = |ty: PTy| -> (List, Built<Global>) {
            let args = match ground.intern_list(&[ty]) {
                Ok(value) => value,
                Err(err) => panic!("unexpected error: {err:?}"),
            };
            let mut subst = Subst { args: &[ty], ground: &mut ground, scratch: blaze_own::testing::heap().alloc() };
            let built = match crate::build_drop_glue(&gb.view(DROP_IN_PLACE, groot), &g_checked, &dsig, &mut subst, &TestAdts { world: &w, body: &gb }, Global) {
                Ok(value) => value,
                Err(err) => panic!("unexpected error: {err:?}"),
            };
            (args, built)
        };
        let (gl_g_args, gl_g) = make_glue(g_g);
        let (gl_a_args, gl_a) = make_glue(g_a);
        let (gl_b_args, gl_b) = make_glue(g_b);
        let (gl_c_args, gl_c) = make_glue(g_c);
        let args_a = match ground.intern_list(&[g_a]) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        let args_b = match ground.intern_list(&[g_b]) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        let args_c = match ground.intern_list(&[g_c]) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };

        let host = [
            (G_DROP, crate::tests::host_address::<extern "C" fn(_) -> _>(host_g_drop)),
            (WRAP_A_DROP, crate::tests::host_address::<extern "C" fn(_) -> _>(host_wrap_a_drop)),
            (WRAP_B_DROP, crate::tests::host_address::<extern "C" fn(_) -> _>(host_wrap_b_drop)),
            (WRAP_C_DROP, crate::tests::host_address::<extern "C" fn(_) -> _>(host_wrap_c_drop)),
            (EXTRACT_FN, crate::tests::host_address::<extern "C" fn(_) -> _>(host_extract_tag)),
        ];
        DROPPED.with(|d| d.borrow_mut().clear());
        let ret = run_native_with(
            &host,
            &[
                (DROP_IN_PLACE, Some(gl_g_args), &gl_g),
                (DROP_IN_PLACE, Some(gl_a_args), &gl_a),
                (DROP_IN_PLACE, Some(gl_b_args), &gl_b),
                (DROP_IN_PLACE, Some(gl_c_args), &gl_c),
                // ONE shared monomorphic helper placed ONCE for all 3 generic thunks!
                (crate::MONO_OUTLINE_ITEM, Some(shared_inst.args), &shared_mono),
                (PROCESS_FN, Some(args_a), &thunk_a),
                (PROCESS_FN, Some(args_b), &thunk_b),
                (PROCESS_FN, Some(args_c), &thunk_c),
                (MAIN, None, &main_built),
            ],
        );
        assert_eq!(blaze_own::blaze_int::Cast::<u64, i32>::truncate(ret), 204, "outlined generic execution must return exact sum 47 + 68 + 89 = 204");
        let drops = DROPPED.with(|d| d.borrow().clone());
        assert_eq!(
            drops.as_slice(),
            &[100, 1001, 100, 2002, 100, 3003],
            "inner concrete G(100) must drop inside shared helper BEFORE outer generic Wrap drops in thunk"
        );
    }
}

/// Cold concrete panic/error suffix inside a generic function outlines **1×** across 3 types
/// (`i32`, `i64`, `u8`) while the hot generic path executes untouched.
#[test]
fn cold_concrete_panic_suffix_outlines_1x_across_three_types() {
    let mut w = TestWorld::new();
    w.func(PANIC_COLD_FN.0, "panic_oob", &[I32, I32], PNode::Never);
    w.generic_func(COLD_CHECK_FN.0, "checked_get", 1, &[PNode::Param(0), I32, I32], PNode::Param(0));

    let mut b = BodyBuf::new();
    let x_pat = b.bind("x");
    let idx_pat = b.bind("idx");
    let len_pat = b.bind("len");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(x_pat);
        b.params.0.push(idx_pat);
        b.params.0.push(len_pat);
    }

    let idx_l1 = b.local(idx_pat);
    let len_l1 = b.local(len_pat);
    let cond = b.bin(BinOp::Ge, idx_l1, len_l1);

    // Force a branch and a join inside the outlined argument to panic_oob.
    let d_pat = b.bind("d");
    let idx_l2 = b.local(idx_pat);
    let len_l2 = b.local(len_pat);
    let diff = b.bin(BinOp::Sub, idx_l2, len_l2);
    let s_d = Stmt::Let { pat: d_pat, ty: None, init: Some(diff), else_: None };
    let d_l = b.local(d_pat);
    let one = b.int(1, None);
    let offset = b.bin(BinOp::Add, d_l, one);
    let d = b.local(d_pat);
    let zero = b.int(0, None);
    let at_end = b.bin(BinOp::Eq, d, zero);
    let first = b.int(1, None);
    let then = b.block(&[], Some(first));
    let other = b.block(&[], Some(offset));
    let d1 = b.e(Expr::If { cond: at_end, then, else_: Some(other) });
    let idx_l3 = b.local(idx_pat);
    let panic_call = b.call("panic_oob", &[idx_l3, d1]);
    let cold_blk = b.block(&[s_d], Some(panic_call));

    let if_expr = b.e(Expr::If { cond, then: cold_blk, else_: None });
    let s_if = Stmt::Expr { expr: if_expr, semi: true };
    let x_l = b.local(x_pat);
    let root = b.block(&[s_if], Some(x_l));

    let checked = check_body(&w, &b, COLD_CHECK_FN, root);
    let Some(sig) = w.sig(COLD_CHECK_FN) else { panic!("missing fixture signature") };
    let opts = crate::OutlineOpts::for_generic(1);
    let view = b.view(COLD_CHECK_FN, root);
    let exec = match crate::exec_body(&view, &checked, blaze_own::Alloc::global()) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let plan = match crate::plan_mono_outlines(&exec, &sig, &opts, blaze_own::testing::heap().alloc()) {
        Ok(value) => value,
        Err(err) => panic!("plan monomorphic outlines: {err:?}"),
    };
    assert_eq!(plan.stats.outlined_regions, 1);
    assert_eq!(plan.stats.cold_regions, 1);
    let Some(region) = plan.regions().first() else { panic!("one region") };
    assert!(region.is_cold_suffix);

    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let t_i32 = match ground.intern(I32) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let t_i64 = match ground.intern(PNode::Int(IntTy::I64)) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let t_u8 = match ground.intern(PNode::Uint(UintTy::U8)) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };

    let b1 = match build_instance(&w, &b, COLD_CHECK_FN, root, &[t_i32], &mut ground) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let b2 = match build_instance(&w, &b, COLD_CHECK_FN, root, &[t_i64], &mut ground) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let b3 = match build_instance(&w, &b, COLD_CHECK_FN, root, &[t_u8], &mut ground) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };

    let shared_inst = single_outline(&b1);
    assert_eq!(shared_inst, single_outline(&b2));
    assert_eq!(shared_inst, single_outline(&b3));

    // Build the ONE shared cold helper with empty substs.
    let cold_helper = compare_outline(
        &b.view(COLD_CHECK_FN, root), &checked, &sig, shared_inst, &mut ground,
        &TestAdts { world: &w, body: &b },
    );
    let lir = cold_helper.func.view();
    assert!((0..lir.len()).any(|i| matches!(lir.op(i), blaze_lir::Op::Br | blaze_lir::Op::Switch)));
    emits(&cold_helper, &[]);

    // Hot path executes without touching cold path and returns `x = 77`.
    let res = super::one(&b1, &[blaze_lir::eval::Val::Int(77), blaze_lir::eval::Val::Int(2), blaze_lir::eval::Val::Int(10)]);
    assert_eq!(blaze_own::blaze_int::Cast::<u128, i32>::truncate(res), 77);
}

/// Negative soundness tests:
/// 1. Generic function using `T` throughout -> `outlined_regions == 0`.
/// 2. Generic function calling `type_id::<T>()` inside suffix -> `outlined_regions == 0`.
/// 3. Generic function dropping `p: T` mid-region -> `outlined_regions == 0`.
#[test]
fn negative_soundness_rejects_generic_use_type_id_and_mid_region_drop() {
    let mut w = TestWorld::new();
    let param0 = w.ty(PNode::Param(0));
    let ref_param0 = PNode::Ref(Mutbl::Not, param0);
    w.generic_func(TYPE_ID_FN.0, "type_id_of", 1, &[ref_param0], I32);
    w.generic_func(DROP_GENERIC_FN.0, "drop_generic", 1, &[PNode::Param(0)], UNIT);
    w.generic_func(ItemKey(730).0, "uses_t_throughout", 1, &[PNode::Param(0)], PNode::Param(0));
    w.generic_func(ItemKey(731).0, "calls_type_id", 1, &[PNode::Param(0), I32], I32);
    w.generic_func(ItemKey(732).0, "drops_t_mid_region", 1, &[PNode::Param(0), I32], I32);

    let opts = crate::OutlineOpts::for_generic(1);

    // 1. Uses T throughout (returns T).
    {
        let mut b = BodyBuf::new();
        let x = b.bind("x");
        with alloc = blaze_own::testing::heap().alloc() {
            b.params.0.push(x);
        }
        let xl = b.local(x);
        let root = b.block(&[], Some(xl));
        let checked = check_body(&w, &b, ItemKey(730), root);
        let Some(sig) = w.sig(ItemKey(730)) else { panic!("missing fixture signature") };
        let view = b.view(ItemKey(730), root);
        let exec = match crate::exec_body(&view, &checked, blaze_own::Alloc::global()) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        let plan = match crate::plan_mono_outlines(&exec, &sig, &opts, blaze_own::testing::heap().alloc()) {
            Ok(value) => value,
            Err(err) => panic!("plan monomorphic outlines: {err:?}"),
        };
        assert_eq!(plan.stats.outlined_regions, 0);
    }

    // 2. Calls `type_id_of(&p)` (parameterized on `T`) inside an otherwise concrete-looking computation.
    {
        let mut b = BodyBuf::new();
        let p = b.bind("p");
        let n = b.bind("n");
        with alloc = blaze_own::testing::heap().alloc() {
            b.params.0.push(p);
            b.params.0.push(n);
        }
        let pl = b.local(p);
        let ref_p = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: pl });
        let tid_call = b.call("type_id_of", &[ref_p]);
        let t_pat = b.bind("tid");
        let s0 = Stmt::Let { pat: t_pat, ty: None, init: Some(tid_call), else_: None };
        let tl = b.local(t_pat);
        let nl = b.local(n);
        let sum = b.bin(BinOp::Add, tl, nl);
        let root = b.block(&[s0], Some(sum));
        let checked = check_body(&w, &b, ItemKey(731), root);
        let Some(sig) = w.sig(ItemKey(731)) else { panic!("missing fixture signature") };
        let view = b.view(ItemKey(731), root);
        let exec = match crate::exec_body(&view, &checked, blaze_own::Alloc::global()) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        let plan = match crate::plan_mono_outlines(&exec, &sig, &opts, blaze_own::testing::heap().alloc()) {
            Ok(value) => value,
            Err(err) => panic!("plan monomorphic outlines: {err:?}"),
        };
        assert_eq!(plan.stats.outlined_regions, 0, "TypeId::of::<T>() must never be outlined");
    }

    // 3. Drops generic `p: T` mid-region.
    {
        let mut b = BodyBuf::new();
        let p = b.bind("p");
        let n = b.bind("n");
        with alloc = blaze_own::testing::heap().alloc() {
            b.params.0.push(p);
            b.params.0.push(n);
        }

        let a = b.bind("a");
        let nl1 = b.local(n);
        let k1 = b.int(1, None);
        let s0 = Stmt::Let { pat: a, ty: None, init: Some(b.bin(BinOp::Add, nl1, k1)), else_: None };

        // Mid-region drop of generic `p: T`:
        let pl = b.local(p);
        let drop_call = b.call("drop_generic", &[pl]);
        let s1 = Stmt::Expr { expr: drop_call, semi: true };

        let al = b.local(a);
        let k2 = b.int(2, None);
        let tail = b.bin(BinOp::Add, al, k2);
        let root = b.block(&[s0, s1], Some(tail));
        let checked = check_body(&w, &b, ItemKey(732), root);
        let Some(sig) = w.sig(ItemKey(732)) else { panic!("missing fixture signature") };
        let view = b.view(ItemKey(732), root);
        let exec = match crate::exec_body(&view, &checked, blaze_own::Alloc::global()) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        let plan = match crate::plan_mono_outlines(&exec, &sig, &opts, blaze_own::testing::heap().alloc()) {
            Ok(value) => value,
            Err(err) => panic!("plan monomorphic outlines: {err:?}"),
        };
        assert_eq!(plan.stats.outlined_regions, 0, "mid-region drop of generic T must never be outlined");
    }
}
