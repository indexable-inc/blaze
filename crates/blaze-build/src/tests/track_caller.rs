//! `#[track_caller]`: the hidden last parameter, made at an untracked
//! caller and forwarded by a tracked one.
//!
//! The world (keys in brackets):
//! ```text
//! struct Location { filename: &str, line: u32, col: u32 }   // [20], `Adts::location_adt`
//! fn main(x: u32) -> u32 { callee(x) }                       // [1], tracked or not by case
//! #[track_caller] fn callee(x: u32) -> u32;                  // [3]
//! ```
//! The Reference ("The `track_caller` attribute"): the attribute "allows code within the
//! function to get a hint of the Location of the top-most tracked call that led to the
//! function's invocation". So an untracked `main`'s call of `callee` passes a `Location` of the
//! call's place, and a tracked `main` passes its own, which it took as its last parameter.

use super::{
    Alloc, BodyBuf, Built, DROP_IN_PLACE, Expr, G_DROP, Global, InferCtx, Instance, ItemKey, List, MAIN, Mutbl,
    Needs, Outcome, PNode, PortableTys, Range, SigId, Stmt, String, Subst, TRACK_SITE, TestAdts, TestWorld, Ty,
    U32, UNIT, UintTy, build, format, g_world, has_call_sig, own_sig, vec_of,
};

const DROP_SITE: crate::CallerSite<'static> =
    crate::CallerSite { file: "core/src/ptr/mod.rs", item: DROP_IN_PLACE, offset: 42 };

const LOCATION: ItemKey = ItemKey(20);
const CALLEE: ItemKey = ItemKey(3);

/// `main` (tracked when `tracked_main`) calling `callee(x)`, built.
fn build_main(tracked_main: bool) -> Result<Built<Global>, String> {
    let mut w = TestWorld::new();
    let str_ref = w.ref_(Mutbl::Not, PNode::Str);
    w.strukt(20, "Location", &[("filename", str_ref), ("line", U32), ("col", U32)]);
    w.location = Some(LOCATION);
    w.func(1, "main", &[U32], U32);
    w.func(3, "callee", &[U32], U32);
    with alloc = blaze_own::testing::heap().alloc() {
        w.tracked.0.push(CALLEE);
    }
    if tracked_main {
        with alloc = blaze_own::testing::heap().alloc() {
            w.tracked.0.push(MAIN);
        }
    }
    let mut b = BodyBuf::new();
    let x = b.bind("x");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(x);
    }
    let x_e = b.local(x);
    let root = b.call("callee", &[x_e]);
    b.expr_ranges.0[root.ix()] = Range { start: TRACK_SITE.offset, end: TRACK_SITE.offset + 1 };
    build(&w, &b, root)
}

/// An untracked `main`: its call of `callee` passes a `Location` row of [`TRACK_SITE`]
/// (item-relative: file, item, offset), whose line and column are two source positions of
/// that site, their bytes zero (never an absolute line). A tracked `main`: it takes the pointer
/// as its own last parameter and passes it on with no row of its own.
///
/// A builder that writes the row with a line fails the zero-bytes `assert`; one without the
/// hidden parameter fails a call-signature `assert` (the call is `(i32) -> i32`); one that
/// makes a row in a tracked fn instead of forwarding fails the last.
/// Prints `track caller: an untracked caller passes a row of two source positions, a tracked one forwards its own`.
#[test]
fn a_tracked_call_passes_its_location_last() {
    let main = build_main(false).unwrap_or_else(|e| panic!("{e}"));
    let view = main.func.view();
    let text = blaze_lir::print(view);
    assert!(has_call_sig(&main, &[Ty::I32, Ty::PTR], &[Ty::I32]), "{text}");
    let Ok(data_count) = u32::try_from(view.datas.len()) else { panic!("fixture index") };
    let with = (0..data_count).map(blaze_lir::func::DataId).find(|&d| !view.data_positions_of(d).is_empty());
    let row = with.unwrap_or_else(|| panic!("no `Location` row with source positions: {text}"));
    let positions = view.data_positions_of(row);
    assert_eq!(positions.len(), 2, "a line and a column: {text}");
    for p in positions {
        assert_eq!((p.item_key(), p.site), (TRACK_SITE.item.0, TRACK_SITE.offset), "{text}");
        let bytes = view.data_bytes_of(row);
        assert_eq!(&bytes[crate::u32_to_usize(p.offset)..crate::u32_to_usize(p.offset) + 4], &[0; 4], "no absolute line or column: {text}");
    }

    let main = build_main(true).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(main.func.view());
    assert_eq!(own_sig(&main), (vec_of(&[Ty::I32, Ty::PTR]), vec_of(&[Ty::I32])), "{text}");
    assert!(has_call_sig(&main, &[Ty::I32, Ty::PTR], &[Ty::I32]), "{text}");
    assert!(main.func.view().datas.is_empty(), "a tracked fn forwards, it makes no row: {text}");
    println!("track caller: an untracked caller passes a row of two source positions, a tracked one forwards its own");
}

/// `FnMut::call_mut`, the item a `Fn*` shim's body is named by (`Adts::fn_trait_method`).
const CALL_MUT: ItemKey = ItemKey(21);
/// Where `call_mut` is defined (`Adts::def_site`): core's `ops/function.rs`, item-relative.
const CALL_MUT_SITE: crate::CallerSite<'static> = crate::CallerSite { file: "core/src/ops/function.rs", item: CALL_MUT, offset: 52 };

/// The `FnMut` shim of fn item `callee` (tracked when `tracked`; `def_site` answered when
/// `site`): clap 4.5's `.map(unwrap_downcast_into::<T>)` (arg_matches.rs:1893), a tracked fn
/// passed where `F: FnMut(..)` is bound, reduced to `callee(x: u32) -> u32`.
fn build_shim(tracked: bool, site: bool) -> Result<Built<Global>, String> {
    let mut w = TestWorld::new();
    let str_ref = w.ref_(Mutbl::Not, PNode::Str);
    w.strukt(20, "Location", &[("filename", str_ref), ("line", U32), ("col", U32)]);
    w.location = Some(LOCATION);
    w.func(3, "callee", &[U32], U32);
    if tracked {
        with alloc = blaze_own::testing::heap().alloc() {
            w.tracked.0.push(CALLEE);
        }
    }
    w.fn_trait_method = Some(CALL_MUT);
    w.def_site = site.then_some(CALL_MUT_SITE);
    let mut ground = PortableTys::new_in(Alloc::global());
    let u32_ = ground.intern(U32).map_err(|error| format!("intern u32: {error:?}"))?;
    let inputs = ground.intern_list(&[u32_]).map_err(|error| format!("intern inputs: {error:?}"))?;
    let tuple = ground.intern(PNode::Tuple(inputs)).map_err(|error| format!("intern tuple: {error:?}"))?;
    let callee = ground.intern(PNode::FnDef(CALLEE, List::EMPTY)).map_err(|error| format!("intern callee: {error:?}"))?;
    let sig = w.sig(CALLEE).ok_or_else(|| String::from("callee's signature"))?;
    let body = BodyBuf::new();
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: Alloc::global() };
    let built = crate::build_fn_shim(callee, tuple, crate::FnTrait::FnMut, Some(&sig), &mut subst, &TestAdts { world: &w, body: &body }, Global)
        .map_err(|error| format!("{error}"))?;
    blaze_lir::verify(built.func.view()).map_err(|error| format!("does not verify: {error}"))?;
    Ok(built)
}

/// rustc_mir_transform shim.rs `build_call_shim`: a fn item's `Fn*` shim calls the fn at a
/// span that is `tcx.def_span` of the `Fn*` method, and the shim is not tracked (rustc_middle
/// instance.rs `requires_caller_location`: `false` for a `FnPtr` shim), so a tracked fn
/// called through it is passed a `Location` of that definition: a row whose two source
/// positions are `def_site`'s (item-relative, zero bytes), passed LAST.
///
/// The twin: an untracked fn item's shim passes nothing and makes no row. The control: with
/// no `def_site` the shim is refused by name (the tracked fn's item), never built with no
/// location (which would be a call of the wrong signature) or with another place. Before
/// this change every tracked fn item's shim was refused ("the shim ... is not built yet":
/// 35 of tempo's tests NOT RUN at t1800).
/// Prints `track caller: a fn item's Fn* shim passes its Fn* method's definition site`.
#[test]
fn a_fn_shim_passes_its_fn_methods_definition_site() {
    let shim = build_shim(true, true).unwrap_or_else(|e| panic!("{e}"));
    let view = shim.func.view();
    let text = blaze_lir::print(view);
    assert!(has_call_sig(&shim, &[Ty::I32, Ty::PTR], &[Ty::I32]), "the location passed last: {text}");
    let rows: Vec<_, Global> = {
        let mut v = Vec::new_in(Global);
        let Ok(data_count) = u32::try_from(view.datas.len()) else { panic!("fixture index") };
        v.extend((0..data_count).map(blaze_lir::func::DataId).filter(|&d| !view.data_positions_of(d).is_empty()));
        v
    };
    assert_eq!(rows.len(), 1, "one `Location` row: {text}");
    let positions = view.data_positions_of(rows[0]);
    assert_eq!(positions.len(), 2, "a line and a column: {text}");
    for p in positions {
        assert_eq!((p.item_key(), p.site), (CALL_MUT_SITE.item.0, CALL_MUT_SITE.offset), "the `Fn*` method's site: {text}");
    }

    let plain = build_shim(false, true).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(plain.func.view());
    assert!(has_call_sig(&plain, &[Ty::I32], &[Ty::I32]), "{text}");
    assert!(!has_call_sig(&plain, &[Ty::I32, Ty::PTR], &[Ty::I32]), "an untracked fn is passed no location: {text}");
    assert!(plain.func.view().datas.is_empty(), "no row for an untracked fn: {text}");

    let Err(refused) = build_shim(true, false) else { panic!("a tracked fn's shim with no definition site must be refused") };
    assert!(refused.contains("`Adts::def_site`"), "{refused}");
    println!("track caller: a fn item's Fn* shim passes its Fn* method's definition site");
}

/// Where `callee` is defined (`Adts::def_site`): item-relative.
const CALLEE_DEF_SITE: crate::CallerSite<'static> = crate::CallerSite { file: "src/lib.rs", item: CALLEE, offset: 17 };

/// Builds `ReifyShim` for `CALLEE` (`fn(u32) -> u32`) using `blaze_own::testing::heap().alloc()`.
fn build_reify(tracked: bool, site: bool) -> Result<Built<blaze_own::Alloc<'static>>, crate::BuildError> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut w = TestWorld::new();
    let str_ref = w.ref_(Mutbl::Not, PNode::Str);
    w.strukt(20, "Location", &[("filename", str_ref), ("line", U32), ("col", U32)]);
    w.location = Some(LOCATION);
    w.func(3, "callee", &[U32], U32);
    if tracked {
        with alloc = blaze_own::testing::heap().alloc() {
            w.tracked.0.push(CALLEE);
        }
    }
    w.def_site = site.then_some(CALLEE_DEF_SITE);
    let mut ground = PortableTys::new_in(alloc);
    let Some(sig) = w.sig(CALLEE) else { panic!("callee's signature") };
    let body = BodyBuf::new();
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let built = crate::build_reify_shim(CALLEE, &sig, &mut subst, &TestAdts { world: &w, body: &body }, alloc)?;
    blaze_lir::verify(built.func.view()).unwrap_or_else(|error| panic!("does not verify: {error}"));
    Ok(built)
}

/// Taking a `#[track_caller]` fn as a fn pointer references `REIFY_SHIM_ITEM([FnDef(CALLEE, [])])`
/// instead of `CALLEE` directly; taking an untracked fn references `CALLEE` directly.
#[test]
fn reifying_a_tracked_fn_references_its_reify_shim() {
    let alloc = blaze_own::testing::heap().alloc();
    for tracked in [true, false] {
        let mut w = TestWorld::new();
        let str_ref = w.ref_(Mutbl::Not, PNode::Str);
        w.strukt(20, "Location", &[("filename", str_ref), ("line", U32), ("col", U32)]);
        w.location = Some(LOCATION);
        w.func(1, "main", &[U32], U32);
        w.func(3, "callee", &[U32], U32);
        if tracked {
            with alloc = blaze_own::testing::heap().alloc() {
                w.tracked.0.push(CALLEE);
            }
        }
        let mut b = BodyBuf::new();
        let x = b.bind("x");
        with alloc = blaze_own::testing::heap().alloc() {
            b.params.0.push(x);
        }
        let u32_t = match b.types.intern(U32) {
            Ok(value) => value,
            Err(err) => panic!("intern u32: {err:?}"),
        };
        let fl = match b.types.intern_list(&[u32_t, u32_t]) {
            Ok(value) => value,
            Err(err) => panic!("intern fn ptr list: {err:?}"),
        };
        let fn_ty = match b.types.intern(PNode::FnPtr(fl, blaze_typeck::FnPtrHeader::RUST)) {
            Ok(value) => value,
            Err(err) => panic!("intern fn ptr: {err:?}"),
        };
        let f = b.bind("f");
        let c_path = b.path("callee");
        let c_expr = b.e(Expr::Path(c_path));
        let f_e = b.local(f);
        let x_e = b.local(x);
        let args = b.exprs_list(&[x_e]);
        let call = b.e(Expr::Call { callee: f_e, args });
        let root = b.block(&[Stmt::Let { pat: f, ty: Some(fn_ty), init: Some(c_expr), else_: None }], Some(call));

        let view = b.view(MAIN, root);
        let mut ty = InferCtx::new_in(alloc);
        let checked = match blaze_typeck::check(&view, &w, &mut ty, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("check needed {:?}", n.questions),
            Err(error) => panic!("check failed: {error:?}"),
        };
        assert!(checked.diags.is_empty(), "diags: {:?}", checked.diags);
        let Some(sig) = w.sig(MAIN) else { panic!("main sig") };
        let mut ground = PortableTys::new_in(alloc);
        let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
        let built = crate::build(&view, &checked, &sig, &mut subst, &TestAdts { world: &w, body: &b }, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        if let Err(err) = blaze_lir::verify(built.func.view()) {
            panic!("verifies: {err:?}");
        }
        assert_eq!(built.refs.len(), 1, "one func ref");
        if tracked {
            assert_eq!(built.refs[0].item, crate::REIFY_SHIM_ITEM, "tracked fn reifies to REIFY_SHIM_ITEM");
            let Some(inner) = crate::reify_shim_of(built.refs[0], ground.view()) else {
                panic!("reify_shim_of decodes");
            };
            assert_eq!(inner, Instance { item: CALLEE, args: List::EMPTY });
        } else {
            assert_eq!(built.refs[0], Instance { item: CALLEE, args: List::EMPTY }, "untracked fn reifies directly");
        }
    }
}

/// Checks whether `view`'s own signature has exact `want_params` and `want_rets`.
fn has_own_sig(view: blaze_lir::func::View<'_>, want_params: &[Ty], want_rets: &[Ty]) -> bool {
    let s = view.sig(SigId(view.head.sig));
    s.params.len() == want_params.len()
        && s.params.iter().zip(want_params).all(|(p, &w)| Ty(p.ty) == w)
        && s.rets.len() == want_rets.len()
        && s.rets.iter().zip(want_rets).all(|(r, &w)| Ty(r.ty) == w)
}

/// Checks whether some `Call` / `Invoke` in `view` has exact `want_params` and `want_rets`.
fn has_direct_call_sig(view: blaze_lir::func::View<'_>, want_params: &[Ty], want_rets: &[Ty]) -> bool {
    use blaze_lir::Op;
    (0..view.len()).any(|inst| {
        let mut o = view.operands(inst);
        if !matches!(view.op(inst), Op::Call | Op::Invoke | Op::TailCall) {
            return false;
        }
        let _callee = o.reference();
        let sig = o.sig();
        let s = view.sig(sig);
        s.params.len() == want_params.len()
            && s.params.iter().zip(want_params).all(|(p, &w)| Ty(p.ty) == w)
            && s.rets.len() == want_rets.len()
            && s.rets.iter().zip(want_rets).all(|(r, &w)| Ty(r.ty) == w)
    })
}

/// `build_reify_shim` produces a plain fn-pointer signature (no hidden `Location` param) that
/// materializes a `Location` row for the fn's OWN definition site and calls the tracked fn with
/// that location passed last; refuses with `Adts::def_site` when no definition site is given.
#[test]
fn a_reify_shim_passes_its_fns_own_definition_site() {
    let alloc = blaze_own::testing::heap().alloc();
    let shim = build_reify(true, true).unwrap_or_else(|e| panic!("{e}"));
    let view = shim.func.view();
    let text = blaze_lir::print(view);
    // Own signature has NO hidden location param: `(i32) -> i32`.
    assert!(has_own_sig(view, &[Ty::I32], &[Ty::I32]), "reify shim takes no hidden location: {text}");
    // Direct call to `CALLEE` passes the hidden location LAST: `(i32, ptr) -> i32`.
    assert_eq!(shim.refs.as_slice(), &[Instance { item: CALLEE, args: List::EMPTY }], "{text}");
    assert!(has_direct_call_sig(view, &[Ty::I32, Ty::PTR], &[Ty::I32]), "reify shim calls callee with hidden location last: {text}");
    let mut rows = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
    let Ok(data_count) = u32::try_from(view.datas.len()) else { panic!("fixture index") };
    for d in (0..data_count).map(blaze_lir::func::DataId) {
        if !view.data_positions_of(d).is_empty() {
            with alloc = alloc {
                rows.0.push(d);
            }
        }
    }
    assert_eq!(rows.0.len(), 1, "one `Location` row: {text}");
    let positions = view.data_positions_of(rows.0[0]);
    assert_eq!(positions.len(), 2, "a line and a column: {text}");
    for p in positions {
        assert_eq!((p.item_key(), p.site), (CALLEE_DEF_SITE.item.0, CALLEE_DEF_SITE.offset), "callee's own def site: {text}");
        let bytes = view.data_bytes_of(rows.0[0]);
        assert_eq!(&bytes[crate::u32_to_usize(p.offset)..crate::u32_to_usize(p.offset) + 4], &[0; 4], "no absolute line or column: {text}");
    }

    let Err(refused) = build_reify(true, false) else { panic!("a tracked fn's reify shim with no def_site must be refused") };
    assert!(format!("{refused}").contains("`Adts::def_site`"), "{refused}");

    // Also verify a generic `#[track_caller]` fn with aggregate parameter and sret aggregate return.
    let mut w = TestWorld::new();
    let str_ref = w.ref_(Mutbl::Not, PNode::Str);
    w.strukt(20, "Location", &[("filename", str_ref), ("line", U32), ("col", U32)]);
    w.location = Some(LOCATION);
    w.strukt(25, "Pair", &[("a", PNode::Uint(UintTy::U64)), ("b", PNode::Uint(UintTy::U64))]);
    let pair = PNode::Adt(ItemKey(25), List::EMPTY);
    w.generic_func(3, "gen_callee", 1, &[PNode::Param(0)], PNode::Param(0));
    with alloc = blaze_own::testing::heap().alloc() {
        w.tracked.0.push(CALLEE);
    }
    w.def_site = Some(CALLEE_DEF_SITE);
    let mut ground = PortableTys::new_in(alloc);
    let pair_g = match ground.intern(pair) {
        Ok(value) => value,
        Err(err) => panic!("intern pair: {err:?}"),
    };
    let Some(sig) = w.sig(CALLEE) else { panic!("gen_callee sig") };
    let body = BodyBuf::new();
    let mut subst = Subst { args: &[pair_g], ground: &mut ground, scratch: alloc };
    let gen_shim = crate::build_reify_shim(CALLEE, &sig, &mut subst, &TestAdts { world: &w, body: &body }, alloc)
        .unwrap_or_else(|e| panic!("generic agg reify shim failed: {e}"));
    if let Err(err) = blaze_lir::verify(gen_shim.func.view()) {
        panic!("generic agg reify shim verifies: {err:?}");
    }
    let gview = gen_shim.func.view();
    let gtext = blaze_lir::print(gview);
    // Own sig: `(sret: ptr, arg: ptr) -> ()`; call sig: `(sret: ptr, arg: ptr, loc: ptr) -> ()`.
    assert!(has_own_sig(gview, &[Ty::PTR, Ty::PTR], &[]), "sret + agg arg, no location: {gtext}");
    assert!(has_direct_call_sig(gview, &[Ty::PTR, Ty::PTR, Ty::PTR], &[]), "generic agg reify shim calls callee with (sret, arg, loc): {gtext}");
}

/// `build_test_report_shim` (test.md, piece 8) builds an `extern "C" fn(i32, ptr) -> i32` shim
/// that calls a monomorphic `#[test]` fn, forwards its returned value (scalar, pair, or sret
/// aggregate) to `<R as Termination>::report`, and returns the resulting 1-byte `ExitCode`
/// zero-extended to `i32`; diverging (`-> !`) tests emit `AfterDivergingCall` unreachable.
#[test]
fn test_report_shim_builds_for_exit_code_sret_and_never() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut w = TestWorld::new();
    // 1-byte `ExitCode(u8)` struct matching `std::process::ExitCode`.
    w.strukt(30, "ExitCode", &[("code", PNode::Uint(UintTy::U8))]);
    let exit_code = PNode::Adt(ItemKey(30), List::EMPTY);
    // 24-byte aggregate (sret on AArch64), matching `Result<(), String>`.
    w.strukt(31, "BigResult", &[
        ("a", PNode::Uint(UintTy::U64)),
        ("b", PNode::Uint(UintTy::U64)),
        ("c", PNode::Uint(UintTy::U64)),
    ]);
    let big_result = PNode::Adt(ItemKey(31), List::EMPTY);
    // `trait Termination { fn report(self) -> ExitCode; }`
    let report_item = ItemKey(40);
    w.generic_func(40, "report", 1, &[PNode::Param(0)], exit_code);
    // Test returning `ExitCode` (1-byte scalar agg)
    let test_exit = ItemKey(41);
    w.generic_func(41, "test_exit", 0, &[], exit_code);
    // Test returning `BigResult` (24-byte sret agg)
    let test_big = ItemKey(42);
    w.generic_func(42, "test_big", 0, &[], big_result);
    // Diverging test returning `!`
    let test_never = ItemKey(43);
    w.generic_func(43, "test_never", 0, &[], PNode::Never);

    let body = BodyBuf::new();
    let Some(report_sig) = w.sig(report_item) else { panic!("report sig") };

    // 1. 1-byte `ExitCode` return.
    let mut ground = PortableTys::new_in(alloc);
    let Some(exit_sig) = w.sig(test_exit) else { panic!("test_exit sig") };
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let built_exit = crate::build_test_report_shim(test_exit, &exit_sig, report_item, &report_sig, &mut subst, &TestAdts { world: &w, body: &body }, alloc)
        .unwrap_or_else(|e| panic!("test_exit report shim failed: {e}"));
    if let Err(err) = blaze_lir::verify(built_exit.func.view()) {
        panic!("test_exit report shim verifies: {err:?}");
    }
    let exit_text = blaze_lir::print(built_exit.func.view());
    assert!(has_own_sig(built_exit.func.view(), &[Ty::I32, Ty::PTR], &[Ty::I32]), "c-main sig: {exit_text}");
    assert_eq!(built_exit.refs.len(), 2, "calls test and Termination::report: {exit_text}");
    assert_eq!(built_exit.refs[0], Instance { item: test_exit, args: List::EMPTY });
    assert_eq!(built_exit.refs[1].item, report_item);

    // 2. 24-byte sret aggregate return.
    let mut ground = PortableTys::new_in(alloc);
    let Some(big_sig) = w.sig(test_big) else { panic!("test_big sig") };
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let built_big = crate::build_test_report_shim(test_big, &big_sig, report_item, &report_sig, &mut subst, &TestAdts { world: &w, body: &body }, alloc)
        .unwrap_or_else(|e| panic!("test_big report shim failed: {e}"));
    if let Err(err) = blaze_lir::verify(built_big.func.view()) {
        panic!("test_big report shim verifies: {err:?}");
    }
    let big_text = blaze_lir::print(built_big.func.view());
    assert!(has_own_sig(built_big.func.view(), &[Ty::I32, Ty::PTR], &[Ty::I32]), "c-main sig: {big_text}");
    assert_eq!(built_big.refs.len(), 2, "calls test_big and Termination::report: {big_text}");
    assert_eq!(built_big.refs[0], Instance { item: test_big, args: List::EMPTY });
    assert_eq!(built_big.refs[1].item, report_item);

    // 3. Diverging `-> !` return does not call `Termination::report` (unreachable after test call).
    let mut ground = PortableTys::new_in(alloc);
    let Some(never_sig) = w.sig(test_never) else { panic!("test_never sig") };
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let built_never = crate::build_test_report_shim(test_never, &never_sig, report_item, &report_sig, &mut subst, &TestAdts { world: &w, body: &body }, alloc)
        .unwrap_or_else(|e| panic!("test_never report shim failed: {e}"));
    if let Err(err) = blaze_lir::verify(built_never.func.view()) {
        panic!("test_never report shim verifies: {err:?}");
    }
    assert_eq!(built_never.refs.as_slice(), &[Instance { item: test_never, args: List::EMPTY }]);
}

/// `build_drop_glue` calling a `#[track_caller]` `Drop::drop` impl passes a `Location` row of
/// `drop_in_place`'s definition site (`Adts::def_site`) as the hidden last parameter (matching
/// rustc's `build_drop_shim`), while keeping `drop_in_place`'s own signature as `(ptr) -> ()`.
/// Untracked `Drop::drop` passes no location; missing `def_site` refuses by name.
#[test]
fn drop_glue_passes_def_site_to_tracked_drop_impl() {
    let alloc = blaze_own::testing::heap().alloc();

    let build_glue = |tracked: bool, site: bool| -> Result<Built<blaze_own::Alloc<'static>>, crate::BuildError> {
        let mut w = TestWorld::new();
        let loc_key = ItemKey(29);
        let str_ref = w.ref_(Mutbl::Not, PNode::Str);
        w.strukt(loc_key.0, "Location", &[("filename", str_ref), ("line", U32), ("col", U32)]);
        w.location = Some(loc_key);
        let g_node = g_world(&mut w);
        let g_ref = w.ref_(Mutbl::Mut, g_node);
        w.func(G_DROP.0, "g_drop", &[g_ref], UNIT);
        if tracked {
            with alloc = blaze_own::testing::heap().alloc() {
                w.tracked.0.push(G_DROP);
            }
        }
        w.def_site = site.then_some(DROP_SITE);

        let mut gb = BodyBuf::new();
        let p = gb.bind("p");
        with alloc = blaze_own::testing::heap().alloc() {
            gb.params.0.push(p);
        }
        let root = gb.block(&[], None);
        let view = gb.view(DROP_IN_PLACE, root);
        let mut ty = InferCtx::new_in(alloc);
        let checked = match blaze_typeck::check(&view, &w, &mut ty, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("check needed {:?}", n.questions),
            Err(error) => panic!("check failed: {error:?}"),
        };
        let Some(sig) = w.sig(DROP_IN_PLACE) else { panic!("drop_in_place sig") };
        let mut ground = PortableTys::new_in(alloc);
        let g = match ground.intern(g_node) {
            Ok(value) => value,
            Err(err) => panic!("intern G: {err:?}"),
        };
        let mut subst = Subst { args: &[g], ground: &mut ground, scratch: alloc };
        let built = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &TestAdts { world: &w, body: &gb }, alloc)?;
        blaze_lir::verify(built.func.view()).unwrap_or_else(|e| panic!("does not verify: {e}"));
        Ok(built)
    };

    // 1. Tracked `Drop::drop` with `def_site`: own sig `(ptr) -> ()`, calls `Drop::drop` with `(ptr, ptr) -> ()`.
    let built = build_glue(true, true).unwrap_or_else(|e| panic!("tracked drop_glue failed: {e}"));
    let view = built.func.view();
    let text = blaze_lir::print(view);
    assert!(has_own_sig(view, &[Ty::PTR], &[]), "drop_in_place takes no hidden location: {text}");
    assert!(has_direct_call_sig(view, &[Ty::PTR, Ty::PTR], &[]), "drop_glue passes location last to tracked Drop::drop: {text}");
    let mut rows = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
    let Ok(data_count) = u32::try_from(view.datas.len()) else { panic!("fixture index") };
    for d in (0..data_count).map(blaze_lir::func::DataId) {
        if !view.data_positions_of(d).is_empty() {
            with alloc = alloc {
                rows.0.push(d);
            }
        }
    }
    assert_eq!(rows.0.len(), 1, "one `Location` row: {text}");
    let positions = view.data_positions_of(rows.0[0]);
    assert_eq!(positions.len(), 2, "a line and a column: {text}");
    for p in positions {
        assert_eq!((p.item_key(), p.site), (DROP_SITE.item.0, DROP_SITE.offset), "drop_in_place def site: {text}");
        let bytes = view.data_bytes_of(rows.0[0]);
        assert_eq!(&bytes[crate::u32_to_usize(p.offset)..crate::u32_to_usize(p.offset) + 4], &[0; 4], "no absolute line or column: {text}");
    }

    // 2. Untracked `Drop::drop`: calls with `(ptr) -> ()` and makes no `Location` row.
    let plain = build_glue(false, true).unwrap_or_else(|e| panic!("untracked drop_glue failed: {e}"));
    let ptext = blaze_lir::print(plain.func.view());
    assert!(has_direct_call_sig(plain.func.view(), &[Ty::PTR], &[]), "{ptext}");
    assert!(!has_direct_call_sig(plain.func.view(), &[Ty::PTR, Ty::PTR], &[]), "untracked Drop::drop takes no location: {ptext}");
    assert!(plain.func.view().datas.is_empty(), "no Location row for untracked Drop::drop: {ptext}");

    // 3. Tracked `Drop::drop` with no `def_site`: refused by name.
    let Err(refused) = build_glue(true, false) else { panic!("tracked drop_glue without def_site must be refused") };
    assert!(format!("{refused}").contains("`Adts::def_site`"), "{refused}");

    // 4. Even if `drop_in_place` itself is marked `#[track_caller]`, `drop_at` calls to
    // `drop_in_place` keep the 1-pointer `(ptr) -> ()` ABI (matching `Kind::DropGlue`'s own sig),
    // while `DropStep::Impl` calls to a `#[track_caller]` `Drop::drop` still pass `(ptr, ptr) -> ()`.
    let mut w = TestWorld::new();
    let loc_key = ItemKey(29);
    let str_ref = w.ref_(Mutbl::Not, PNode::Str);
    w.strukt(loc_key.0, "Location", &[("filename", str_ref), ("line", U32), ("col", U32)]);
    w.location = Some(loc_key);
    let g_node = g_world(&mut w);
    let g_ref = w.ref_(Mutbl::Mut, g_node);
    w.func(G_DROP.0, "g_drop", &[g_ref], UNIT);
    w.strukt(28, "Wrap", &[("g", g_node)]);
    let wrap_node = PNode::Adt(ItemKey(28), List::EMPTY);
    w.func(1, "main", &[g_node], UNIT);
    with alloc = blaze_own::testing::heap().alloc() {
        w.tracked.0.push(DROP_IN_PLACE);
        w.tracked.0.push(G_DROP);
    }
    w.def_site = Some(DROP_SITE);

    // 4a. `drop_in_place::<Wrap>` drops field `g: G` via `drop_at` -> 1-pointer call `(ptr) -> ()`.
    let mut gb = BodyBuf::new();
    let p = gb.bind("p");
    with alloc = blaze_own::testing::heap().alloc() {
        gb.params.0.push(p);
    }
    let groot = gb.block(&[], None);
    let gview = gb.view(DROP_IN_PLACE, groot);
    let mut ty = InferCtx::new_in(alloc);
    let gchecked = match blaze_typeck::check(&gview, &w, &mut ty, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(c)) => c,
        Ok(Outcome::Need(n)) => panic!("check needed {:?}", n.questions),
        Err(error) => panic!("check failed: {error:?}"),
    };
    let Some(dip_sig) = w.sig(DROP_IN_PLACE) else { panic!("drop_in_place sig") };
    let mut ground = PortableTys::new_in(alloc);
    let wrap_g = match ground.intern(wrap_node) {
        Ok(value) => value,
        Err(err) => panic!("intern Wrap: {err:?}"),
    };
    let mut subst = Subst { args: &[wrap_g], ground: &mut ground, scratch: alloc };
    let wrap_glue = crate::build_drop_glue(&gview, &gchecked, &dip_sig, &mut subst, &TestAdts { world: &w, body: &gb }, alloc)
        .unwrap_or_else(|e| panic!("Wrap drop_glue failed: {e}"));
    if let Err(err) = blaze_lir::verify(wrap_glue.func.view()) {
        panic!("Wrap drop_glue verifies: {err:?}");
    }
    let wtext = blaze_lir::print(wrap_glue.func.view());
    assert!(has_own_sig(wrap_glue.func.view(), &[Ty::PTR], &[]), "Wrap drop_in_place own sig is (ptr): {wtext}");
    assert!(has_direct_call_sig(wrap_glue.func.view(), &[Ty::PTR], &[]), "drop_at calls drop_in_place::<G> with (ptr): {wtext}");
    assert!(!has_direct_call_sig(wrap_glue.func.view(), &[Ty::PTR, Ty::PTR], &[]), "drop_at must not pass location to drop_in_place: {wtext}");
    assert!(wrap_glue.func.view().datas.is_empty(), "drop_at to drop_in_place makes no Location row: {wtext}");

    // 4b. `fn main(x: G)` drops `x` at scope exit via `drop_at` -> 1-pointer call `(ptr) -> ()`.
    let mut mb = BodyBuf::new();
    let x = mb.bind("x");
    with alloc = blaze_own::testing::heap().alloc() {
        mb.params.0.push(x);
    }
    let mroot = mb.block(&[], None);
    let mview = mb.view(MAIN, mroot);
    let mut ty = InferCtx::new_in(alloc);
    let mchecked = match blaze_typeck::check(&mview, &w, &mut ty, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(c)) => c,
        Ok(Outcome::Need(n)) => panic!("check needed {:?}", n.questions),
        Err(error) => panic!("check failed: {error:?}"),
    };
    let Some(main_sig) = w.sig(MAIN) else { panic!("main sig") };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let built_main = crate::build(&mview, &mchecked, &main_sig, &mut subst, &TestAdts { world: &w, body: &mb }, alloc)
        .unwrap_or_else(|e| panic!("main drop failed: {e}"));
    if let Err(err) = blaze_lir::verify(built_main.func.view()) {
        panic!("main verifies: {err:?}");
    }
    let mtext = blaze_lir::print(built_main.func.view());
    assert!(has_direct_call_sig(built_main.func.view(), &[Ty::PTR], &[]), "scope drop calls drop_in_place with (ptr): {mtext}");
    assert!(!has_direct_call_sig(built_main.func.view(), &[Ty::PTR, Ty::PTR], &[]), "scope drop must not pass location to drop_in_place: {mtext}");

    // 4c. `drop_in_place::<G>` itself still passes `(ptr, ptr) -> ()` to tracked `G_DROP`.
    let mut ground = PortableTys::new_in(alloc);
    let g_ty = match ground.intern(g_node) {
        Ok(value) => value,
        Err(err) => panic!("intern G: {err:?}"),
    };
    let mut subst = Subst { args: &[g_ty], ground: &mut ground, scratch: alloc };
    let g_glue = crate::build_drop_glue(&gview, &gchecked, &dip_sig, &mut subst, &TestAdts { world: &w, body: &gb }, alloc)
        .unwrap_or_else(|e| panic!("G drop_glue failed: {e}"));
    if let Err(err) = blaze_lir::verify(g_glue.func.view()) {
        panic!("G drop_glue verifies: {err:?}");
    }
    let gtext = blaze_lir::print(g_glue.func.view());
    assert!(has_own_sig(g_glue.func.view(), &[Ty::PTR], &[]), "G drop_in_place own sig is (ptr): {gtext}");
    assert!(has_direct_call_sig(g_glue.func.view(), &[Ty::PTR, Ty::PTR], &[]), "DropStep::Impl passes (ptr, ptr) to tracked G_DROP: {gtext}");
}
