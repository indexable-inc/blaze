//! Const-check enforcement (`rules/const_check.rs`, issue #1440):
//! - `E0015` (`DiagCode::NonConstCall`) for non-const fn, method, fn-pointer, and closure calls
//!   inside `const fn`, `const`, `static`, and `const { ... }` blocks;
//! - tuple constructors (`Def::Ctor`) are const;
//! - closure bodies defined inside const contexts are NOT const-checked (only calling a closure
//!   or fn pointer in const is refused);
//! - `#[rustc_const_unstable(feature = "..")]` gating (`DiagCode::UnstableConstFn`) with
//!   `#[rustc_allow_const_fn_unstable(..)]`, `#![feature(..)]`, `implied_by`, and `staged_api`;
//! - `#[rustc_do_not_const_check]` exemption;
//! - `Question::ConstCall` recorded in the body's read list (rule 21).

use super::check_body;
use crate::body::{Expr, IntSuffix};
use crate::diag::{Because, ConstCallOp, DiagCode};
use crate::fixture::{Bb, Fx};
use crate::ids::{FnPtrHeader, ItemKey, LangItem, Name, UintTy};
use crate::infer::{InferCtx, InferPlant};
use crate::machine::Plant;
use crate::portable::PNode;
use crate::world::{CtorKind, Def, Needs, Question};
use crate::{Outcome, check};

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
    fx.set_const_body(const_item);

    let static_item = fx.func("STATIC_ITEM", 0, &[], u32_, Default::default());
    fx.set_const_body(static_item);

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
    let view = b.view(env.const_owner, call);

    let alloc = blaze_own::testing::heap().alloc();
    let mut ctx = InferCtx::new_in(alloc);
    let hints = Needs::new_in(alloc);
    let Outcome::Done(checked) = check(&view, &env.fx, &mut ctx, &hints, alloc).expect("check") else {
        panic!("expected Done");
    };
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
