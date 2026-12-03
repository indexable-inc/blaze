//! Direct `blaze-typeck` unit tests for row-polymorphic structural records (`rules/row_poly.rs`):
//! - Open-to-open disjoint unification introducing a fresh join row variable.
//! - Transitive `Lacks` propagation across generic open-record functions.
//! - Exhaustiveness of record patterns on open records (`{ pos, .. }` vs `{ pos }`).
//! - Shared and mutable reborrowing of wider closed records to open record references.

use blaze_own::testing::heap;

use crate::body::Expr;
use crate::diag::DiagCode;
use crate::fixture::{Bb, Fx};
use crate::ids::{FloatTy, IntTy, LangItem, Mutbl, Name};
use crate::infer::InferCtx;
use crate::portable::PNode;
use crate::world::Needs;
use crate::{Outcome, check};

#[test]
fn open_record_pattern_requires_rest_dots() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, core::iter::empty().collect(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unit = fx.unit();
    let f32_t = fx.ty(PNode::Float(FloatTy::F32));
    let r_param = fx.param(0);
    let open_rec = fx.open_record(&[("pos", f32_t)], r_param);
    let f = fx.func("f", 1, &[open_rec], unit, core::iter::empty().collect());
    fx.finish();

    let alloc = heap().alloc();

    // 1. `let { pos, .. } = e;` succeeds!
    {
        let mut b = Bb::new();
        let pe = b.param("e");
        let p_pos = b.bind("pos");
        let rec_pat = b.record_pat(&[("pos", p_pos)], true);
        let init = b.local(pe);
        let st = b.let_(rec_pat, None, init);
        let root = b.block(&[st], None);
        let mut cx = InferCtx::new_in(alloc);
        let Outcome::Done(c) = check(&b.view(f, root), &fx, &mut cx, &Needs::new_in(alloc), alloc).expect("check") else {
            panic!("unexpected need");
        };
        assert!(c.diags.is_empty(), "open record pattern with `..` should pass, got {:?}", c.diags);
    }

    // 2. `let { pos } = e;` (without `..`) fails with `DiagCode::MissingFields`!
    {
        let mut b = Bb::new();
        let pe = b.param("e");
        let p_pos = b.bind("pos");
        let rec_pat = b.record_pat(&[("pos", p_pos)], false);
        let init = b.local(pe);
        let st = b.let_(rec_pat, None, init);
        let root = b.block(&[st], None);
        let mut cx = InferCtx::new_in(alloc);
        let Outcome::Done(c) = check(&b.view(f, root), &fx, &mut cx, &Needs::new_in(alloc), alloc).expect("check") else {
            panic!("unexpected need");
        };
        assert!(
            c.diags.iter().any(|d| d.code == DiagCode::MissingFields),
            "open record pattern without `..` must report MissingFields, got {:?}",
            c.diags
        );
    }
}

#[test]
fn transitive_lacks_forwarding_requires_caller_bound() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, core::iter::empty().collect(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unit = fx.unit();
    let f32_t = fx.ty(PNode::Float(FloatTy::F32));
    let r_param = fx.param(0);
    let open_pos = fx.open_record(&[("pos", f32_t)], r_param);
    let lacks_hp = fx.row_lacks(r_param, "hp");

    // Callee: `fn needs_lacks_hp<R>(e: { pos: f32, ..R }) where R: Lacks<"hp">`
    let _callee = fx.func("needs_lacks_hp", 1, &[open_pos], unit, core::iter::once(lacks_hp).collect());
    // Caller WITH bound: `fn ok_fwd<R>(e: { pos: f32, ..R }) where R: Lacks<"hp">`
    let ok_fwd = fx.func("ok_fwd", 1, &[open_pos], unit, core::iter::once(lacks_hp).collect());
    // Caller WITHOUT bound: `fn bad_fwd<R>(e: { pos: f32, ..R })`
    let bad_fwd = fx.func("bad_fwd", 1, &[open_pos], unit, core::iter::empty().collect());
    fx.finish();

    let alloc = heap().alloc();
    let make_call_body = || {
        let mut b = Bb::new();
        let pe = b.param("e");
        let callee_expr = b.path(&["needs_lacks_hp"]);
        let arg = b.local(pe);
        let call = b.call(callee_expr, &[arg]);
        (b, call)
    };

    // With `where R: Lacks<"hp">` -> CLEAN!
    {
        let (b, root) = make_call_body();
        let mut cx = InferCtx::new_in(alloc);
        let Outcome::Done(c) = check(&b.view(ok_fwd, root), &fx, &mut cx, &Needs::new_in(alloc), alloc).expect("check") else {
            panic!("unexpected need");
        };
        assert!(c.diags.is_empty(), "ok_fwd should pass, got {:?}", c.diags);
    }

    // Without `where R: Lacks<"hp">` -> DiagCode::RowMissingLacksBound naming `"hp"`!
    {
        let (b, root) = make_call_body();
        let mut cx = InferCtx::new_in(alloc);
        let Outcome::Done(c) = check(&b.view(bad_fwd, root), &fx, &mut cx, &Needs::new_in(alloc), alloc).expect("check") else {
            panic!("unexpected need");
        };
        assert!(
            c.diags
                .iter()
                .any(|d| d.code == DiagCode::RowMissingLacksBound && d.name == Some(Name::of("hp"))),
            "bad_fwd must report RowMissingLacksBound naming `hp`, got {:?}",
            c.diags
        );
    }
}

#[test]
fn open_to_open_disjoint_unification_joins_tails_cleanly() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, core::iter::empty().collect(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unit = fx.unit();
    let f32_t = fx.ty(PNode::Float(FloatTy::F32));
    let i32_t = fx.ty(PNode::Int(IntTy::I32));
    let r0 = fx.param(0);
    let r1 = fx.param(1);

    let open_pos = fx.open_record(&[("pos", f32_t)], r0);
    let open_vel = fx.open_record(&[("vel", f32_t)], r1);

    // `fn same_row<R0, R1>(a: { pos: f32, ..R0 }, b: { vel: f32, ..R1 })`
    // and `fn read_pos<R>(e: &{ pos: f32, ..R })`
    let _same = fx.func("same_row", 2, &[open_pos, open_vel], unit, core::iter::empty().collect());
    let ref_open_pos = fx.r(Mutbl::Not, open_pos);
    let _read_pos = fx.func("read_pos", 1, &[ref_open_pos], unit, core::iter::empty().collect());

    let wider = fx.record(&[("hp", i32_t), ("pos", f32_t), ("vel", f32_t)]);
    let mut_wider = fx.r(Mutbl::Mut, wider);
    let caller = fx.func("caller", 0, &[wider, mut_wider], unit, core::iter::empty().collect());
    fx.finish();

    let alloc = heap().alloc();
    let mut b = Bb::new();
    let p_val = b.param("v");
    let p_mut = b.param("m");
    // 1. `same_row(v, v)`: `{ pos, vel, hp }` unifies with both `{ pos, ..?R0 }` and `{ vel, ..?R1 }`!
    let c1 = b.path(&["same_row"]);
    let a1 = b.local(p_val);
    let a2 = b.local(p_val);
    let call1 = b.call(c1, &[a1, a2]);
    let s1 = b.semi(call1);
    // 2. `read_pos(m)`: `&mut { pos, vel, hp }` reborrows to `&{ pos, ..?R }`!
    let c2 = b.path(&["read_pos"]);
    let a3 = b.local(p_mut);
    let call2 = b.call(c2, &[a3]);
    let s2 = b.semi(call2);
    // 3. Direct field read on `m.pos`
    let m_ref = b.local(p_mut);
    let f_pos = b.e(Expr::Field { base: m_ref, name: Name::of("pos") });
    let s3 = b.semi(f_pos);
    let root = b.block(&[s1, s2, s3], None);

    let mut cx = InferCtx::new_in(alloc);
    let Outcome::Done(c) = check(&b.view(caller, root), &fx, &mut cx, &Needs::new_in(alloc), alloc).expect("check") else {
        panic!("unexpected need");
    };
    assert!(c.diags.is_empty(), "open-to-open and mut->shared reborrow should pass, got {:?}", c.diags);
}
