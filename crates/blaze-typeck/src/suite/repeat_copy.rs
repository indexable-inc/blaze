//! The `Copy` requirement of an array repeat (rules/adt.rs `check_repeat_exprs`).
//!
//! The Reference, "Array expressions": "If the length operand has a value greater than 1 then
//! this requires the type of the repeat operand to be `Copy` or that it must be a path to a
//! constant item." A length of 0 makes no element and 1 moves the operand into the one; a
//! constant (a `const` item, an inline `const { .. }`) is evaluated afresh per element; a
//! generic length may be more than 1. Without the rule the builder stores one `String` twice
//! and the program frees its buffer twice.
//!
//! The world (`S` stands for `String`: no `Copy` impl):
//! ```text
//! #[lang = "sized"] trait Sized {}
//! #[lang = "copy"] trait Copy {}
//! struct S {}
//! struct C {}
//! impl Copy for C {}
//! const NONCOPY: S;
//! fn mk() -> S;
//! fn mk_c() -> C;
//! fn f(v: S);                    // the cases with a fixed length
//! fn g<const N: usize>(v: S);    // the cases with the length `N`
//! ```
//! Each case is the body `{ let a = <repeat>; }` of `f` or `g`.

use std::vec::Vec;

use super::check_body;
use crate::body::{Expr, IntSuffix};
use crate::columns::Checked;
use crate::diag::{Because, DiagCode, Node, UnmetGoal};
use crate::fixture::{show, Bb, Fx};
use crate::ids::{ExprId, ItemKey, LangItem, List, PatId, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::portable::{PNode, PTy};

struct World {
    fx: Fx,
    copy: ItemKey,
    f: ItemKey,
    g: ItemKey,
}

fn world() -> World {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let copy = fx.tr("Copy", 1, Default::default(), &[]);
    fx.lang(LangItem::Copy, copy);
    let s = fx.strukt("S", 0, &[]);
    let s_ty = fx.adt(s, &[]);
    let c = fx.strukt("C", 0, &[]);
    let c_ty = fx.adt(c, &[]);
    fx.imp("impl Copy for C", 0, c_ty, Some((copy, &[])), &[], Vec::new());
    fx.konst("NONCOPY", s_ty);
    let unit = fx.unit();
    fx.func("mk", 0, &[], s_ty, Vec::new());
    fx.func("mk_c", 0, &[], c_ty, Vec::new());
    let f = fx.func("f", 0, &[s_ty], unit, Vec::new());
    let g = fx.func("g", 1, &[s_ty], unit, Vec::new());
    let usize_ = fx.usize();
    fx.const_param(g, 0, usize_);
    fx.finish();
    World { fx, copy, f, g }
}

/// One case: `fn owner(v: S) { let a: <ann> = <repeat>; }`, the repeat built by `make` from
/// the local `v`, which returns the repeat and its operand.
struct Case {
    checked: Checked<'static>,
    repeat: ExprId,
    elem: ExprId,
}

fn case(w: &World, owner: ItemKey, ann: Option<fn(&mut Bb, &Fx) -> PTy>, make: fn(&mut Bb, PatId) -> (ExprId, ExprId)) -> Case {
    let mut b = Bb::new();
    let v = b.param("v");
    let (repeat, elem) = make(&mut b, v);
    let ty = ann.map(|ann| ann(&mut b, &w.fx));
    let a = b.bind("a");
    let s = b.let_(a, ty, repeat);
    let root = b.block(&[s], None);
    Case { checked: check_body(&w.fx, &b, owner, root, Plant::None, InferPlant::None), repeat, elem }
}

/// `mk()`, the stand-in for `String::new()`.
fn mk(b: &mut Bb) -> ExprId {
    let callee = b.path(&["mk"]);
    b.call(callee, &[])
}

/// `[elem; n]`, the length a value.
fn rep_n(b: &mut Bb, elem: ExprId, n: u64) -> ExprId {
    let len = b.t.usize_value(n).expect("intern");
    b.e(Expr::Repeat { elem, len, count: None })
}

/// `[elem; N]`, the length `g`'s const parameter.
fn rep_generic(b: &mut Bb, elem: ExprId) -> ExprId {
    let len = b.ty(PNode::ConstParam(0));
    b.e(Expr::Repeat { elem, len, count: None })
}

/// The case's one finding is E0277 `S: Copy` at the repeat's operand; else a panic naming
/// what was found instead.
fn assert_copy_unmet_at_operand(w: &World, c: &Case) {
    let diags = &c.checked.diags;
    assert_eq!(diags.len(), 1, "one finding: {diags:?}");
    let d = &diags[0];
    assert_eq!(d.code, DiagCode::Unsatisfied, "E0277: {d:?}");
    assert_eq!(d.code.code(), "E0277");
    assert_eq!(d.node, Some(Node::Expr(c.elem)), "at the repeat's operand: {d:?}");
    match d.because {
        Some(Because::Unmet { goal: UnmetGoal::Trait { trait_, .. }, .. }) => assert_eq!(trait_, w.copy, "the unmet bound is `Copy`: {d:?}"),
        other => panic!("not an unmet trait bound: {other:?}"),
    }
    let found = d.found.expect("the operand's type");
    assert_eq!(show(&w.fx, c.checked.types.view(), found), "S");
}

/// `[mk(); 2]`: E0277 `S: Copy` at `mk()`. Removing the `register_trait` line of
/// rules/adt.rs `check_repeat_exprs` (or its call in rules/fallback.rs `end_sequence`)
/// leaves this body with no finding and fails this test: the bound is all that refuses it.
///
/// Prints: `test suite::repeat_copy::a_non_copy_repeat_of_two_is_e0277_at_the_operand ... ok`
#[test]
fn a_non_copy_repeat_of_two_is_e0277_at_the_operand() {
    let w = world();
    let c = case(&w, w.f, None, |b, _| {
        let elem = mk(b);
        (rep_n(b, elem, 2), elem)
    });
    assert_copy_unmet_at_operand(&w, &c);
}

/// `fn g<const N: usize>(v: S) { let a = [v; N]; }`: `N` may be more than 1, so `S: Copy` is
/// required: E0277 at `v`. The same line removal flips it.
///
/// Prints: `test suite::repeat_copy::a_non_copy_repeat_of_a_generic_length_is_e0277 ... ok`
#[test]
fn a_non_copy_repeat_of_a_generic_length_is_e0277() {
    let w = world();
    let c = case(&w, w.g, None, |b, v| {
        let v_e = b.local(v);
        (rep_generic(b, v_e), v_e)
    });
    assert_copy_unmet_at_operand(&w, &c);
}

/// The near misses: each is accepted with no finding, and the repeat has the array type
/// shown. `[mk(); 1]` (the operand moved), `[v; 0]` (no element), `[NONCOPY; 3]` and
/// `[(NONCOPY); 3]` (a constant per element), `[const { mk() }; 4]` (an inline constant),
/// `[mk_c(); 2]` (`C: Copy` by its impl), `[0u8; N]` (a numeric type, generic length), and
/// `let a: [S; 1] = [mk(); _]`: the length `_` is fixed to 1 by the annotation only when the
/// coercion relates the two after the repeat is walked, so a check made at the repeat itself
/// would refuse it.
///
/// Prints: `test suite::repeat_copy::repeats_that_need_no_copy_are_accepted ... ok`
#[test]
fn repeats_that_need_no_copy_are_accepted() {
    let w = world();
    type Make = fn(&mut Bb, PatId) -> (ExprId, ExprId);
    let cases: [(&str, ItemKey, Make, &str); 7] = [
        ("[mk(); 1]", w.f, |b, _| {
            let e = mk(b);
            (rep_n(b, e, 1), e)
        }, "[S; 1]"),
        ("[v; 0]", w.f, |b, v| {
            let v_e = b.local(v);
            (rep_n(b, v_e, 0), v_e)
        }, "[S; 0]"),
        ("[NONCOPY; 3]", w.f, |b, _| {
            let e = b.path(&["NONCOPY"]);
            (rep_n(b, e, 3), e)
        }, "[S; 3]"),
        ("[(NONCOPY); 3]", w.f, |b, _| {
            let e = b.path(&["NONCOPY"]);
            let p = b.e(Expr::Paren(e));
            (rep_n(b, p, 3), p)
        }, "[S; 3]"),
        ("[const { mk() }; 4]", w.f, |b, _| {
            let e = mk(b);
            let k = b.e_const_block(&[], Some(e));
            (rep_n(b, k, 4), k)
        }, "[S; 4]"),
        ("[mk_c(); 2]", w.f, |b, _| {
            let callee = b.path(&["mk_c"]);
            let e = b.call(callee, &[]);
            (rep_n(b, e, 2), e)
        }, "[C; 2]"),
        ("[0u8; N]", w.g, |b, _| {
            let e = b.int(Some(IntSuffix::Uint(UintTy::U8)));
            (rep_generic(b, e), e)
        }, "[u8; C0]"),
    ];
    for (name, owner, make, want) in cases {
        let c = case(&w, owner, None, make);
        assert!(c.checked.diags.is_empty(), "`{name}`: {:?}", c.checked.diags);
        assert_eq!(show(&w.fx, c.checked.types.view(), c.checked.expr_ty[c.repeat.0 as usize]), want, "`{name}`'s type");
    }

    let c = case(&w, w.f, Some(s_array_of_one), |b, _| {
        let e = mk(b);
        let hole = b.ty(PNode::Infer);
        (b.e(Expr::Repeat { elem: e, len: hole, count: None }), e)
    });
    assert!(c.checked.diags.is_empty(), "`let a: [S; 1] = [mk(); _]`: {:?}", c.checked.diags);
    assert_eq!(show(&w.fx, c.checked.types.view(), c.checked.expr_ty[c.repeat.0 as usize]), "[S; 1]");
}

/// The annotation `[S; 1]`.
fn s_array_of_one(b: &mut Bb, fx: &Fx) -> PTy {
    let s = b.ty(PNode::Adt(fx.key_of("S"), List::EMPTY));
    b.t.array_n(s, 1).expect("intern")
}
