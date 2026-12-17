//! Borrow-checking and partial-move tests for multi-spread structural record literals
//! (`.{ ..a, ..b }` and `.{ ..a, ..b, x: ... }`).

use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{Expr, ItemKey, Name, StructBase};
use std::string::String;
use std::vec::Vec;

use crate::lower::{AdtFacts, CalleeFacts, Facts, Plant, Refusal};
use super::region_fixture::{Decls, FnHead, run};

struct MoveWorld {
    non_copy: ItemKey,
}

impl crate::lower::LowerFacts for MoveWorld {}

impl Facts for MoveWorld {
    fn regions(&self) -> &dyn crate::lower::RegionFacts { &crate::lower::NoRegions }
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> { None }
    fn adt_variances(&self, _: ItemKey) -> Option<&[crate::lower::Variance]> { Some(&[]) }
    fn implied_bounds(&self) -> Option<(&[(u32, crate::lower::Region)], &[(crate::lower::Region, crate::lower::Region)])> { None }
    fn constant_initializer(&self) -> bool { false }
    fn fn_binders(&self) -> bool { true }
    fn closure_bodies_checked(&self) -> bool { false }
    fn closure_requirements(&self, _: blaze_typeck::ExprId) -> &[crate::lower::Requirement] { &[] }
    fn async_bodies_checked(&self) -> bool { false }
    fn is_future(&self, _: blaze_typeck::PTy) -> Option<bool> { None }
    fn shape(&self, _: ItemKey) -> Option<crate::lower::Shape<'_>> { None }
    fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> { None }
    fn call_bounds(&self, _: ItemKey) -> Option<crate::lower::CallBounds<'_>> { None }
    fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> { None }
    fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Option<u32> { None }
    fn ties(&self, _: ItemKey) -> Option<crate::lower::Ties<'_>> { None }
    fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> { None }
    fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<crate::lower::FieldLead> { None }
    fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[crate::lower::FieldRegion]> { None }
    fn adt(&self, k: ItemKey) -> Option<AdtFacts> {
        if k == self.non_copy {
            Some(AdtFacts { copy: false, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false })
        } else {
            None
        }
    }
    fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
        Some(CalleeFacts { writes_lifetimes: false, self_ref: false, c_variadic: false })
    }
    fn field(&self, _: ItemKey, _: u32, _: Name) -> Option<u32> { None }
    fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> { None }
    fn copy_args(&self, _: ItemKey) -> Option<&[bool]> { Some(&[]) }
    fn drop_args(&self, _: ItemKey) -> Option<&[bool]> { Some(&[]) }
    fn drop_strict(&self, _: ItemKey) -> Option<&[bool]> { Some(&[]) }
    fn param_copy(&self, _: u32) -> bool { false }
}

fn run_multi_spread_case(use_field_after: &str, override_x: bool) -> Result<Vec<String>, Refusal> {
    let mut fx = Fx::new();
    let u32_t = fx.u32();
    let unit = fx.unit();
    let nc_adt = fx.strukt("Owned", 0, &[]);
    let nc_ty = fx.adt(nc_adt, &[]);
    let a_ty = fx.record(&[("x", nc_ty), ("y", nc_ty)]);
    let b_ty = fx.record(&[("y", u32_t), ("z", u32_t)]);
    let take_nc = fx.func("take_nc", 0, &[nc_ty], unit, Vec::new());
    let mk_nc = fx.func("mk_nc", 0, &[], nc_ty, Vec::new());
    let f = fx.func("f", 0, &[a_ty, b_ty], unit, Vec::new());
    fx.finish();

    let mut decls = Decls::new();
    decls.adt(nc_adt, 0);
    decls.func(take_nc, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[nc_ty], output: unit, slots: &[] });
    decls.func(mk_nc, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: nc_ty, slots: &[] });
    decls.func(f, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[a_ty, b_ty], output: unit, slots: &[] });

    let mut b = Bb::new();
    let pa = b.param("a");
    let pb = b.param("b");
    let la = b.local(pa);
    let lb = b.local(pb);
    let spreads_tuple = b.tuple(&[la, lb]);
    let rec = if override_x {
        let p_mk = b.path(&["mk_nc"]);
        let call_mk = b.call(p_mk, &[]);
        b.record_lit(&[("x", call_mk)], false)
    } else {
        b.record_lit(&[], false)
    };
    let pr = b.bind("_r");
    let s_let = b.let_(pr, None, rec);

    let la2 = b.local(pa);
    let field_use = b.field_expr(la2, use_field_after);
    let p_take = b.path(&["take_nc"]);
    let call_take = b.call(p_take, &[field_use]);
    let s_take = b.semi(call_take);
    let root = b.block(&[s_let, s_take], None);

    let mut view = b.view(f, root);
    let mut exprs = view.exprs.to_vec();
    let Expr::Record { fields, .. } = exprs[rec.ix()] else {
        panic!("expected Expr::Record");
    };
    exprs[rec.ix()] = Expr::Record { fields, base: StructBase::Expr(spreads_tuple) };
    view.exprs = &exprs;
    let schemas = [(rec, blaze_typeck::zir::MULTI_SPREAD_RECORD_SCHEMA)];
    view.record_expr_schemas = &schemas;

    run(&fx, &view, &MoveWorld { non_copy: nc_adt }, &decls, Plant::None).map(|r| r.lines)
}

#[test]
fn multi_spread_partial_moves_only_winning_fields_and_keeps_overridden_fields_live() {
    // POSITIVE: `b.y` overrides `a.y`, so `a.y` is NOT moved by `.{ ..a, ..b }` and stays usable.
    let kept = crate::must_ok(run_multi_spread_case("y", false), "borrow check runs");
    assert!(kept.is_empty(), "overridden field `a.y` must remain usable after multi-spread: {kept:?}");

    // NEGATIVE CONTROL (rule 23): `a.x` WAS taken by `.{ ..a, ..b }`, so reusing `a.x` must error.
    let moved = crate::must_ok(run_multi_spread_case("x", false), "borrow check runs");
    assert!(!moved.is_empty(), "winning moved field `a.x` must be rejected on reuse");

    // POSITIVE: when explicit `x: mk_nc()` also overrides `a.x`, `a.x` is not moved either.
    let explicit_override = crate::must_ok(run_multi_spread_case("x", true), "borrow check runs");
    assert!(
        explicit_override.is_empty(),
        "explicit field override `x: mk_nc()` must leave `a.x` unmoved: {explicit_override:?}"
    );
}

#[test]
fn multi_spread_preserves_lifetimes_when_spread_order_differs_from_canonical_field_order() {
    use blaze_typeck::Mutbl;
    use super::region_fixture::P0;

    // `a: { z: &'a u32 }`, `b: { a: u32 }`, target `{ a: u32, z: &'a u32 }`.
    // Spread 0 (`a`) supplies canonical field 1 (`z`), spread 1 (`b`) supplies canonical field 0
    // (`a`). Returning `.{ ..local_a, ..b }` where `local_a.z` borrows a local `u32` MUST be
    // rejected (dangling reference), proving `Lower::aggregate` maps operands to canonical slots
    // instead of zipping positionally.
    let mut fx = Fx::new();
    let u32_t = fx.u32();
    let ref_u32 = fx.r(Mutbl::Not, u32_t);
    let a_ty = fx.record(&[("z", ref_u32)]);
    let b_ty = fx.record(&[("a", u32_t)]);
    let merged_ty = fx.record(&[("a", u32_t), ("z", ref_u32)]);
    let f_dangle = fx.func("dangle", 0, &[b_ty], merged_ty, Vec::new());
    let f_ok = fx.func("ok", 0, &[a_ty, b_ty], merged_ty, Vec::new());
    fx.finish();

    let mut decls = Decls::new();
    decls.func(f_dangle, FnHead { lifetimes: 1, late: &[], outlives: &[], inputs: &[b_ty], output: merged_ty, slots: &[P0] });
    decls.func(f_ok, FnHead { lifetimes: 1, late: &[], outlives: &[], inputs: &[a_ty, b_ty], output: merged_ty, slots: &[P0, P0] });

    // Negative control: `a.z` borrows a local variable; returning `.{ ..local_a, ..b }` must error.
    {
        let mut b = Bb::new();
        let pb = b.param("b");
        let p_local = b.bind("local");
        let lit = b.int(Some(blaze_typeck::IntSuffix::Uint(blaze_typeck::UintTy::U32)));
        let s_local = b.let_(p_local, None, lit);
        let l_local = b.local(p_local);
        let r_local = b.borrow(Mutbl::Not, l_local);
        let a_lit = b.record_lit(&[("z", r_local)], true);
        let p_a = b.bind("local_a");
        let s_a = b.let_(p_a, None, a_lit);
        let la = b.local(p_a);
        let lb = b.local(pb);
        let spreads_tuple = b.tuple(&[la, lb]);
        let rec = b.record_lit(&[], false);
        let root = b.block(&[s_local, s_a], Some(rec));

        let mut view = b.view(f_dangle, root);
        let mut exprs = view.exprs.to_vec();
        let Expr::Record { fields, .. } = exprs[rec.ix()] else {
            panic!("expected Expr::Record");
        };
        exprs[rec.ix()] = Expr::Record { fields, base: StructBase::Expr(spreads_tuple) };
        view.exprs = &exprs;
        let mut schemas = view.record_expr_schemas.to_vec();
        schemas.push((rec, blaze_typeck::zir::MULTI_SPREAD_RECORD_SCHEMA));
        schemas.sort_by_key(|&(id, _)| id);
        view.record_expr_schemas = &schemas;

        let diags = crate::must_ok(
            run(&fx, &view, &MoveWorld { non_copy: ItemKey(9999) }, &decls, Plant::None),
            "borrow check runs",
        ).lines;
        assert!(
            !diags.is_empty(),
            "returning multi-spread `.{{ ..local_a, ..b }}` with a borrowed local in reversed field `z` must fail borrowck"
        );
    }

    // Positive: `a.z` carries input lifetime `'0`; returning `.{ ..a, ..b }` passes cleanly.
    {
        let mut b = Bb::new();
        let pa = b.param("a");
        let pb = b.param("b");
        let la = b.local(pa);
        let lb = b.local(pb);
        let spreads_tuple = b.tuple(&[la, lb]);
        let rec = b.record_lit(&[], false);
        let root = b.block(&[], Some(rec));

        let mut view = b.view(f_ok, root);
        let mut exprs = view.exprs.to_vec();
        let Expr::Record { fields, .. } = exprs[rec.ix()] else {
            panic!("expected Expr::Record");
        };
        exprs[rec.ix()] = Expr::Record { fields, base: StructBase::Expr(spreads_tuple) };
        view.exprs = &exprs;
        let schemas = [(rec, blaze_typeck::zir::MULTI_SPREAD_RECORD_SCHEMA)];
        view.record_expr_schemas = &schemas;

        let diags = crate::must_ok(
            run(&fx, &view, &MoveWorld { non_copy: ItemKey(9999) }, &decls, Plant::None),
            "borrow check runs",
        ).lines;
        assert!(diags.is_empty(), "returning multi-spread with input lifetime `'0` must pass: {diags:?}");
    }
}
