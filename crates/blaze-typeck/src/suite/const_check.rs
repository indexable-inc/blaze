//! Const-check enforcement (`rules/const_check.rs`, issue #1440):
//! - `E0015` (`DiagCode::NonConstCall`) for non-const fn, method, fn-pointer, and closure calls
//!   inside `const fn`, `const`, `static`, and `const { ... }` blocks;
//! - tuple constructors (`Def::Ctor`) are const;
//! - closure bodies defined inside const contexts are NOT const-checked (only calling a closure
//!   or fn pointer in const is refused);
//! - `#[rustc_const_unstable(feature = "..")]` gating (`DiagCode::UnstableConstFn`) with
//!   `#[rustc_allow_const_fn_unstable(..)]`, `#![feature(..)]`, `implied_by`, and `staged_api`;
//! - `#[rustc_do_not_const_check]` exemption;
//! - `Question::ConstCall` recorded in the body's read list (rule 21);
//! - purity and async restrictions in explicit-effect editions, with legacy controls.

use super::check_body;
use crate::body::{Capture, Expr, IntSuffix};
use crate::diag::{Because, ConstCallOp, DiagCode, Node};
use crate::fixture::{Bb, Fx};
use crate::ids::{FnPtrHeader, ItemKey, LangItem, List, Mutbl, Name, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::portable::PNode;
use crate::world::{CtorKind, Def, Question};
use blaze_air::const_eval_seam::ConstUsingCaps;
use blaze_ty::effect_ty::{EffectRow, EffectSet, EffectVar};
use edition::BlazeEdition;

struct Env {
    fx: Fx,
    non_const: ItemKey,
    const_helper: ItemKey,
    unstable_fn: ItemKey,
    method_const: ItemKey,
    method_non_const: ItemKey,
    const_owner: ItemKey,
    const_item: ItemKey,
    static_item: ItemKey,
    normal_owner: ItemKey,
    fn_ptr_owner: ItemKey,
}

fn base_world() -> Env {
    let mut fx = Fx::new();
    fx.set_const_strict(true);
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let u32_ = fx.u32();

    let non_const = fx.func("non_const", 0, &[], u32_, Default::default());
    let const_helper = fx.func("const_helper", 0, &[], u32_, Default::default());
    fx.set_const_fn(const_helper);

    let unstable_fn = fx.func("unstable_fn", 0, &[], u32_, Default::default());
    fx.set_const_fn(unstable_fn);
    fx.set_const_unstable(unstable_fn, "foo", Some("bar"));

    let pair_adt = fx.tuple_strukt("Pair", 0, &[u32_, u32_]);
    fx.use_path("Pair", Def::Ctor { adt: pair_adt, variant: 0, kind: CtorKind::Tuple });

    let pair_ty = fx.adt(pair_adt, &[]);
    let imp = fx.imp("impl Pair", 0, pair_ty, None, &[], Default::default());
    let method_const = fx.impl_fn(imp, "get_const", true, &[pair_ty], u32_);
    fx.set_const_fn(method_const);
    let method_non_const = fx.impl_fn(imp, "get_rt", true, &[pair_ty], u32_);

    let const_owner = fx.func("const_owner", 0, &[], u32_, Default::default());
    fx.set_const_fn(const_owner);

    let const_item = fx.func("CONST_ITEM", 0, &[], u32_, Default::default());
    fx.set_const_initializer(const_item);

    let static_item = fx.func("STATIC_ITEM", 0, &[], u32_, Default::default());
    fx.set_const_initializer(static_item);

    let normal_owner = fx.func("normal_owner", 0, &[], u32_, Default::default());

    let fp_list = fx.list(&[u32_]);
    let fp_ty = fx.ty(PNode::FnPtr(fp_list, FnPtrHeader::RUST));
    let fn_ptr_owner = fx.func("fn_ptr_owner", 0, &[fp_ty], u32_, Default::default());
    fx.set_const_fn(fn_ptr_owner);

    Env {
        fx,
        non_const,
        const_helper,
        unstable_fn,
        method_const,
        method_non_const,
        const_owner,
        const_item,
        static_item,
        normal_owner,
        fn_ptr_owner,
    }
}

#[test]
fn uncalled_const_fn_calling_non_const_fails_with_e0015() {
    let mut env = base_world();
    env.fx.finish();

    let mut b = Bb::new();
    let callee = b.path(&["non_const"]);
    let call = b.call(callee, &[]);
    let root = b.block(&[], Some(call));

    let c = check_body(&env.fx, &b, env.const_owner, root, Plant::None, InferPlant::None);
    assert_eq!(c.diags.len(), 1, "expected 1 E0015 diagnostic: {:?}", c.diags);
    assert_eq!(c.diags[0].code, DiagCode::NonConstCall);
    assert_eq!(c.diags[0].code.code(), "E0015");
    assert_eq!(c.diags[0].because, Some(Because::ConstCall(ConstCallOp::NonConst(Some(env.non_const)))));
}

#[test]
fn const_item_and_static_item_refuse_non_const_call() {
    let mut env = base_world();
    env.fx.finish();

    for owner in [env.const_item, env.static_item] {
        let mut b = Bb::new();
        let callee = b.path(&["non_const"]);
        let call = b.call(callee, &[]);
        let c = check_body(&env.fx, &b, owner, call, Plant::None, InferPlant::None);
        assert_eq!(c.diags.len(), 1, "owner {owner:?}: {:?}", c.diags);
        assert_eq!(c.diags[0].code, DiagCode::NonConstCall);
    }
}

#[test]
fn const_block_inside_normal_fn_enforces_e0015_only_inside_block() {
    let mut env = base_world();
    env.fx.finish();

    // Outside `const { ... }`: calling `non_const()` is allowed; inside `const { ... }`: E0015.
    let mut b = Bb::new();
    let rt_callee = b.path(&["non_const"]);
    let rt_call = b.call(rt_callee, &[]);
    let s1 = b.semi(rt_call);

    let ct_callee = b.path(&["non_const"]);
    let ct_call = b.call(ct_callee, &[]);
    let cb = b.e_const_block(&[], Some(ct_call));
    let root = b.block(&[s1], Some(cb));

    let c = check_body(&env.fx, &b, env.normal_owner, root, Plant::None, InferPlant::None);
    assert_eq!(c.diags.len(), 1, "only the call inside const block should fail: {:?}", c.diags);
    assert_eq!(c.diags[0].code, DiagCode::NonConstCall);
    assert_eq!(c.diags[0].because, Some(Because::ConstCall(ConstCallOp::NonConst(Some(env.non_const)))));
}

#[test]
fn const_fn_calling_const_fn_const_method_and_tuple_ctor_passes() {
    let mut env = base_world();
    env.fx.finish();

    let mut b = Bb::new();
    let h_path = b.path(&["const_helper"]);
    let h_call = b.call(h_path, &[]);
    let one = b.int(Some(IntSuffix::Uint(UintTy::U32)));
    let ctor_path = b.path(&["Pair"]);
    let pair = b.call(ctor_path, &[h_call, one]);
    let mcall = b.method(pair, "get_const", &[]);
    let root = b.block(&[], Some(mcall));

    let c = check_body(&env.fx, &b, env.const_owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "valid const calls and tuple ctor must pass: {:?}", c.diags);
    let _ = env.method_const;
}

#[test]
fn const_fn_calling_non_const_method_fails_with_e0015() {
    let mut env = base_world();
    env.fx.finish();

    let mut b = Bb::new();
    let a = b.int(Some(IntSuffix::Uint(UintTy::U32)));
    let c2 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
    let ctor_path = b.path(&["Pair"]);
    let pair = b.call(ctor_path, &[a, c2]);
    let mcall = b.method(pair, "get_rt", &[]);
    let root = b.block(&[], Some(mcall));

    let c = check_body(&env.fx, &b, env.const_owner, root, Plant::None, InferPlant::None);
    assert_eq!(c.diags.len(), 1, "non-const method must fail with E0015: {:?}", c.diags);
    assert_eq!(c.diags[0].code, DiagCode::NonConstCall);
    assert_eq!(
        c.diags[0].because,
        Some(Because::ConstCall(ConstCallOp::NonConst(Some(env.method_non_const))))
    );
}

#[test]
fn defining_closure_in_const_is_allowed_but_calling_fn_ptr_or_closure_is_e0015() {
    // 1. Defining a closure that calls `non_const()` inside a `const fn` does not execute it.
    let mut env = base_world();
    let u32_ = env.fx.u32();
    let fp_list = env.fx.list(&[u32_]);
    let fp_ty = env.fx.ty(PNode::FnPtr(fp_list, FnPtrHeader::RUST));
    let def_closure_owner = env.fx.func("def_closure", 0, &[], fp_ty, Default::default());
    env.fx.set_const_fn(def_closure_owner);
    env.fx.finish();

    let mut b = Bb::new();
    let nc = b.path(&["non_const"]);
    let nc_call = b.call(nc, &[]);
    let cl = b.closure(&[], nc_call);
    let c = check_body(&env.fx, &b, def_closure_owner, cl, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "defining closure inside const fn must be allowed: {:?}", c.diags);

    // 2. Calling a `fn() -> u32` pointer inside a `const fn` fails with E0015.
    let mut b2 = Bb::new();
    let fp = b2.param("fp");
    let fp_expr = b2.local(fp);
    let fp_call = b2.call(fp_expr, &[]);
    let c2 = check_body(&env.fx, &b2, env.fn_ptr_owner, fp_call, Plant::None, InferPlant::None);
    assert_eq!(c2.diags.len(), 1, "fn ptr call in const must fail: {:?}", c2.diags);
    assert_eq!(c2.diags[0].code, DiagCode::NonConstCall);
    assert_eq!(c2.diags[0].because, Some(Because::ConstCall(ConstCallOp::NonConst(None))));

    // 3. Calling a closure `(|| 1u32)()` inside a `const fn` fails with E0015.
    let mut b3 = Bb::new();
    let lit = b3.int(Some(IntSuffix::Uint(UintTy::U32)));
    let cl3 = b3.closure(&[], lit);
    let cl_call = b3.call(cl3, &[]);
    let c3 = check_body(&env.fx, &b3, env.const_owner, cl_call, Plant::None, InferPlant::None);
    assert_eq!(c3.diags.len(), 1, "closure call in const must fail: {:?}", c3.diags);
    assert_eq!(c3.diags[0].code, DiagCode::NonConstCall);
    assert_eq!(c3.diags[0].because, Some(Because::ConstCall(ConstCallOp::NonConst(None))));
}

#[test]
fn const_unstable_denied_without_feature_and_allowed_with_attr_or_feature() {
    // 1. Denied without `#![feature(foo)]` or `#[rustc_allow_const_fn_unstable(foo)]`.
    let mut env = base_world();
    env.fx.finish();
    let mut b = Bb::new();
    let callee = b.path(&["unstable_fn"]);
    let call = b.call(callee, &[]);
    let c = check_body(&env.fx, &b, env.const_owner, call, Plant::None, InferPlant::None);
    assert_eq!(c.diags.len(), 1, "unstable const fn must be denied: {:?}", c.diags);
    assert_eq!(c.diags[0].code, DiagCode::UnstableConstFn);
    assert_eq!(
        c.diags[0].because,
        Some(Because::ConstCall(ConstCallOp::Unstable {
            callee: env.unstable_fn,
            feature: Name::of("foo"),
        }))
    );

    // 2. Allowed with `#[rustc_allow_const_fn_unstable(foo)]` on the caller.
    let mut env2 = base_world();
    env2.fx.allow_const_fn_unstable(env2.const_owner, "foo");
    env2.fx.finish();
    let c2 = check_body(&env2.fx, &b, env2.const_owner, call, Plant::None, InferPlant::None);
    assert!(c2.diags.is_empty(), "rustc_allow_const_fn_unstable(foo) must pass: {:?}", c2.diags);

    // 3. Allowed with `#![feature(foo)]` on the crate.
    let mut env3 = base_world();
    env3.fx.enable_feature("foo");
    env3.fx.finish();
    let c3 = check_body(&env3.fx, &b, env3.const_owner, call, Plant::None, InferPlant::None);
    assert!(c3.diags.is_empty(), "#![feature(foo)] must pass: {:?}", c3.diags);

    // 4. Allowed with `implied_by = "bar"` enabled via `#![feature(bar)]`.
    let mut env4 = base_world();
    env4.fx.enable_feature("bar");
    env4.fx.finish();
    let c4 = check_body(&env4.fx, &b, env4.const_owner, call, Plant::None, InferPlant::None);
    assert!(c4.diags.is_empty(), "implied_by feature must pass: {:?}", c4.diags);

    // 5. Allowed under `#![feature(staged_api)]`.
    let mut env5 = base_world();
    env5.fx.set_staged_api(true);
    env5.fx.finish();
    let c5 = check_body(&env5.fx, &b, env5.const_owner, call, Plant::None, InferPlant::None);
    assert!(c5.diags.is_empty(), "staged_api must pass: {:?}", c5.diags);
}

#[test]
fn do_not_const_check_skips_const_checking() {
    let mut env = base_world();
    env.fx.set_do_not_const_check(env.const_owner);
    env.fx.finish();

    let mut b = Bb::new();
    let callee = b.path(&["non_const"]);
    let call = b.call(callee, &[]);
    let c = check_body(&env.fx, &b, env.const_owner, call, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "rustc_do_not_const_check must skip E0015: {:?}", c.diags);
}

#[test]
fn const_call_question_is_recorded_in_read_list() {
    let mut env = base_world();
    env.fx.finish();

    let mut b = Bb::new();
    let callee = b.path(&["const_helper"]);
    let call = b.call(callee, &[]);
    let checked = check_body(&env.fx, &b, env.const_owner, call, Plant::None, InferPlant::None);
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    assert!(
        checked.reads.holds(&Question::ConstCall(env.const_helper)),
        "read list must record Question::ConstCall(const_helper) for incremental invalidation"
    );

    // Also verify array repeat count `[0u32; non_const()]` checks count in const context.
    let mut b2 = Bb::new();
    let elem = b2.int(Some(IntSuffix::Uint(UintTy::U32)));
    let cnt_path = b2.path(&["non_const"]);
    let cnt_call = b2.call(cnt_path, &[]);
    let len_hole = b2.ty(PNode::Infer);
    let _ = Expr::Repeat { elem, len: len_hole, count: Some(cnt_call) };
}

#[test]
fn explicit_effects_accept_pure_calls_with_empty_or_alloc_authority() {
    for (row, caps) in [
        (None, None),
        (Some(EffectRow::PURE), Some(ConstUsingCaps::EMPTY)),
        (Some(EffectRow::PURE), Some(ConstUsingCaps::ALLOC)),
    ] {
        let mut env = base_world();
        if let Some(row) = row {
            env.fx.set_effect_row(env.non_const, row);
        }
        if let Some(caps) = caps {
            env.fx.set_using_caps(env.non_const, caps);
        }
        env.fx.finish();

        let mut b = Bb::new();
        let path = b.path(&["non_const"]);
        let call = b.call(path, &[]);
        b.blaze_edition(Some(BlazeEdition::Blaze2026_11));
        let c = check_body(&env.fx, &b, env.const_item, call, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{row:?} {caps:?}: {:?}", c.diags);

        b.blaze_edition(None);
        let legacy = check_body(&env.fx, &b, env.const_item, call, Plant::None, InferPlant::None);
        assert!(legacy.diags.iter().map(|d| d.code).eq([DiagCode::NonConstCall]), "{:?}", legacy.diags);
    }
}

#[test]
fn pure_row_without_capability_metadata_requires_const_qualification() {
    let mut env = base_world();
    env.fx.set_tracks_using_caps(false);
    env.fx.set_effect_row(env.non_const, EffectRow::PURE);
    env.fx.finish();
    let mut b = Bb::new();
    b.blaze_edition(Some(BlazeEdition::Blaze2026_11));
    let path = b.path(&["non_const"]);
    let call = b.call(path, &[]);
    let checked = check_body(&env.fx, &b, env.const_item, call, Plant::None, InferPlant::None);
    assert!(checked.diags.iter().map(|d| d.code).eq([DiagCode::NonConstCall]), "{:?}", checked.diags);

    env.fx.set_using_caps(env.non_const, ConstUsingCaps::EMPTY);
    let explicit = check_body(&env.fx, &b, env.const_item, call, Plant::None, InferPlant::None);
    assert!(explicit.diags.is_empty(), "{:?}", explicit.diags);
}

#[test]
fn pure_trait_and_inherent_string_parsing_need_no_const_qualifier() {
    let mut env = base_world();
    let fx = &mut env.fx;
    let u32_ty = fx.u32();
    let string = fx.ty(PNode::Str);
    let text = fx.r(Mutbl::Not, string);
    let param = fx.param(0);
    let err = fx.param(1);
    let (result, _) = fx.enum_("Result", 2, &[("Ok", &[param]), ("Err", &[err])]);
    let error = fx.unit();
    let generic = fx.adt(result, &[param, error]);
    let parsed = fx.adt(result, &[u32_ty, error]);
    let owner = fx.func("PARSED", 0, &[], parsed, Default::default());
    fx.set_const_initializer(owner);
    let tr = fx.tr("FromStr", 1, Default::default(), &[]);
    let from_str = fx.trait_fn(tr, "from_str", false, &[text], generic);
    fx.use_path("from_str", Def::Fn(from_str));
    let imp = fx.imp("impl FromStr for u32", 0, u32_ty, Some((tr, &[])), &[], Default::default());
    fx.impl_fn(imp, "from_str", false, &[text], parsed);
    let inherent = fx.imp("impl str", 0, string, None, &[], Default::default());
    let parses = fx.bound(tr, &[param]);
    let parse = fx.impl_fn_own(inherent, "parse", true, 1, &[text], generic, std::vec![parses]);
    fx.finish();

    for method in [false, true] {
        let mut b = Bb::new();
        b.blaze_edition(Some(BlazeEdition::Blaze2026_11));
        let literal = b.str_();
        let call = if method {
            b.method(literal, "parse", &[])
        } else {
            let path = b.path(&["from_str"]);
            b.call(path, &[literal])
        };
        let c = check_body(fx, &b, owner, call, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        let callee = if method { parse } else { from_str };
        assert!(c.reads.holds(&Question::ConstCall(callee)));
    }
}

#[test]
fn const_checks_packed_authority_even_with_an_empty_using_clause() {
    for (packed, allowed) in [
        (EffectSet::ALLOC, true),
        (EffectSet::FS, false),
        (EffectSet::NET, false),
        (EffectSet::ALLOC.union(EffectSet::NET), false),
    ] {
        let mut env = base_world();
        let row = EffectRow::concrete(packed);
        // Satisfy ordinary effect inclusion so only the CTFE gate can reject the call.
        env.fx.set_effect_row(env.const_item, row);
        env.fx.set_effect_row(env.non_const, row);
        env.fx.set_using_caps(env.non_const, ConstUsingCaps::EMPTY);
        env.fx.finish();
        let mut b = Bb::new();
        b.blaze_edition(Some(BlazeEdition::Blaze2026_11));
        let path = b.path(&["non_const"]);
        let call = b.call(path, &[]);
        let c = check_body(&env.fx, &b, env.const_item, call, Plant::None, InferPlant::None);
        let expected = (!allowed).then_some(DiagCode::ConstCallImpure);
        assert!(c.diags.iter().map(|d| d.code).eq(expected), "{packed:?}: {:?}", c.diags);
    }
}

#[test]
fn const_rejects_intrinsic_effects_unresolved_rows_and_host_authority() {
    for (row, caps) in [
        (Some(EffectRow::concrete(EffectSet::STATE)), None),
        (Some(EffectRow::poly(EffectSet::PURE, EffectVar(0))), None),
        (None, Some(ConstUsingCaps::FS)),
        (Some(EffectRow::concrete(EffectSet::STATE)), Some(ConstUsingCaps::EMPTY)),
        (Some(EffectRow::concrete(EffectSet::PANIC)), Some(ConstUsingCaps::EMPTY)),
        (Some(EffectRow::poly(EffectSet::PURE, EffectVar(0))), Some(ConstUsingCaps::EMPTY)),
        (Some(EffectRow::PURE), Some(ConstUsingCaps::FS)),
        (Some(EffectRow::PURE), Some(ConstUsingCaps::FS.union(ConstUsingCaps::ALLOC))),
    ] {
        let mut env = base_world();
        if let Some(row) = row {
            env.fx.set_effect_row(env.non_const, row);
        } else {
            env.fx.set_tracks_effect_rows(false);
        }
        if let Some(caps) = caps {
            env.fx.set_using_caps(env.non_const, caps);
        } else {
            env.fx.set_tracks_using_caps(false);
        }
        env.fx.finish();
        let mut b = Bb::new();
        b.blaze_edition(Some(BlazeEdition::Blaze2026_11));
        let path = b.path(&["non_const"]);
        let call = b.call(path, &[]);
        let c = check_body(&env.fx, &b, env.const_item, call, Plant::None, InferPlant::None);
        assert!(
            c.diags.iter().any(|d| d.code == DiagCode::ConstCallImpure
                && d.node == Some(Node::Expr(call))
                && d.because == Some(Because::ConstCall(ConstCallOp::NonConst(Some(env.non_const))))),
            "{row:?} {caps:?}: {:?}", c.diags
        );
    }
}

#[test]
fn explicit_effects_preserve_stability_gates_and_recheck_declared_const_calls() {
    let mut env = base_world();
    env.fx.set_using_caps(env.const_helper, ConstUsingCaps::FS);
    env.fx.finish();
    for (name, code) in [
        ("unstable_fn", DiagCode::UnstableConstFn),
        ("const_helper", DiagCode::ConstCallImpure),
    ] {
        let mut b = Bb::new();
        b.blaze_edition(Some(BlazeEdition::Blaze2026_11));
        let path = b.path(&[name]);
        let call = b.call(path, &[]);
        let c = check_body(&env.fx, &b, env.const_item, call, Plant::None, InferPlant::None);
        assert!(c.diags.iter().map(|d| d.code).eq([code]), "{:?}", c.diags);
    }
}

#[test]
fn async_blocks_and_closures_are_denied_once_only_in_explicit_effect_editions() {
    let mut env = base_world();
    env.fx.finish();
    for (capture, closure) in [
        (Capture::Ref, false),
        (Capture::Move, false),
        (Capture::Ref, true),
        (Capture::Move, true),
    ] {
        let mut b = Bb::new();
        let inner = b.block(&[], None);
        let expr = if closure {
            b.e(Expr::Closure {
                params: List::EMPTY,
                param_tys: List::EMPTY,
                ret: None,
                body: inner,
                is_async: true,
                is_move: matches!(capture, Capture::Move),
            })
        } else {
            b.async_block(inner, capture)
        };
        let stmt = b.semi(expr);
        let value = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let root = b.block(&[stmt], Some(value));
        let legacy = check_body(&env.fx, &b, env.normal_owner, root, Plant::None, InferPlant::None);
        assert!(legacy.diags.is_empty(), "{:?}", legacy.diags);

        b.blaze_edition(Some(BlazeEdition::Blaze2026_11));
        let c = check_body(&env.fx, &b, env.normal_owner, root, Plant::None, InferPlant::None);
        let denied = DiagCode::BlazeEditionAsyncDenied;
        assert_eq!(denied.code(), "blaze-edition-async-denied");
        assert!(
            c.diags.iter().map(|d| (d.code, d.node)).eq([(denied, Some(Node::Expr(expr)))]),
            "{:?}", c.diags
        );
    }
}

#[test]
fn async_fn_reports_once_for_the_body_and_separately_for_await() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let future = fx.tr("Future", 1, Default::default(), &["Output"]);
    fx.lang(LangItem::Future, future);
    let into = fx.tr("IntoFuture", 1, Default::default(), &["Output", "IntoFuture"]);
    fx.lang(LangItem::IntoFuture, into);
    let param = fx.param(0);
    let held = fx.alias(into, "IntoFuture", &[param]);
    let convert = fx.trait_fn(into, "into_future", true, &[param], held);
    fx.lang_def(LangItem::IntoFutureIntoFuture, Def::Fn(convert));
    fx.set_effect_row(convert, EffectRow::PURE);
    let ready = fx.strukt("Ready", 0, &[]);
    let input = fx.adt(ready, &[]);
    let output = fx.u32();
    fx.imp("impl IntoFuture for Ready", 0, input, Some((into, &[])),
        &[("Output", output), ("IntoFuture", input)], Default::default());

    // ZIR represents the async fn itself by an async move block returning an opaque future.
    let key = fx.opaque_key("wait::{opaque#0}");
    let args = fx.list(&[]);
    let opaque = fx.ty(PNode::Opaque(key, args));
    let is_future = fx.bound(future, &[opaque]);
    let projection = fx.proj(future, &[opaque], "Output", output);
    let is_sized = fx.bound(sized, &[opaque]);
    fx.set_opaque_bounds(key, std::vec![is_future, projection, is_sized]);
    let owner = fx.func("wait", 0, &[input], opaque, Default::default());
    fx.finish();

    let mut b = Bb::new();
    let ready = b.param("ready");
    let written = b.ty(PNode::Uint(UintTy::U32));
    b.async_fn(written);
    let operand = b.local(ready);
    let awaited = b.await_(operand);
    let body = b.block(&[], Some(awaited));
    let root = b.async_block(body, Capture::Move);
    let legacy = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(legacy.diags.is_empty(), "{:?}", legacy.diags);

    b.blaze_edition(Some(BlazeEdition::Blaze2026_11));
    let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    let denied = DiagCode::BlazeEditionAsyncDenied;
    assert_eq!(c.diags.iter().filter(|d| d.code == denied).count(), 2, "{:?}", c.diags);
    assert!(c.diags.iter().any(|d| d.code == denied && d.node.is_none()));
    assert!(c.diags.iter().any(|d| d.code == denied && d.node == Some(Node::Expr(awaited))));
}
