//! Adversarial safe-Rust soundness regression suite for `blaze-borrow's lowering` + `blaze-flow`:
//!
//! 1. **Variance & Interior Mutability:**
//!    - Covariant `&mut T` misuse (`&mut &'b T` -> `&mut &'a T` with `'b: 'a` rejected!).
//!    - Covariant `UnsafeCell<T>` / `Cell<T>` misuse (`&Cell<&'b T>` -> `&Cell<&'a T>` rejected!).
//!    - Contravariant `fn(&'a T)` misuse (`fn(&'b T)` -> `fn(&'a T)` rejected; `fn(&'a T)` -> `fn(&'b T)` accepted!).
//!    - `&out &'a T` variance & slot count (`PNode::OutRef` counts both outer & inner slots, rejects covariant inner lifetime!).
//! 2. **Borrowck / Polonius corner cases & uninitialized local across branch merge:**
//!    - Two-phase borrow aliasing conflict (mutating receiver while two-phase borrow is reserved).
//!    - Reborrow outliving parent borrow (`&'a mut &'b mut S` reborrowed as `&'a mut S`).
//!    - Partial move + use-after-move of whole struct.
//!    - Mutable borrow through `DerefMut` while shared ref active.
//!    - Closure capturing `&mut` while outer uses field.
//!    - Reading uninitialized local across branch merge (`let x: S; if cond { x = make(); } use(x)`).
//! 3. **`#[blaze::linear]` soundness:**
//!    - Dropping `#[blaze::linear]` on early `break` -> `LinearKind::Dropped`.
//!    - Overwriting live `#[blaze::linear]` local without `DropWith` -> `LinearKind::Overwritten`.
//!    - Passing `#[blaze::linear]` to unmarked generic sink `fn sink<T>(x: T)` -> `LinearKind::GenericSink`.
//!    - Passing `#[blaze::linear]` to `mem::forget` -> `LinearKind::Forgotten`.
//!    - Capturing `#[blaze::linear]` by value in an `Fn` / `FnMut` closure -> `LinearKind::HeldByFnClosure`.

use std::string::String;
use std::vec;

use blaze_own::{DropWith, LinearGuard, cap};
use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{ExprId, FnPtrHeader, IntSuffix, ItemKey, LangItem, List, Mutbl, Name, PNode, PTy, UintTy};

use crate::lower::linear::{
    Callee as LinCallee, Holds, LinearAdt, LinearFacts, LinearKind, LinearOutcome, Mark, check_linear,
};
use crate::lower::{AdtFacts, CalleeFacts, Facts, Plant, Region, Variance};
use super::region_fixture::{Decls, FnHead, P0, P1, WithRegions, checked, findings};

/// Own the patched column until the fixture's borrowed view is finished.
fn fixture_copy<T: Clone>(values: &[T]) -> LinearGuard<cap::Vec<T>, fn(cap::Vec<T>)> {
    let copy = crate::must_ok(
        with alloc = blaze_own::testing::heap().alloc() { cap::Vec::try_from_slice(values) },
        "fixture column",
    );
    LinearGuard::new(copy, |rows: cap::Vec<T>| rows.drop_with(blaze_own::testing::heap().alloc()))
}

#[derive(Default)]
pub(super) struct AdvFacts {
    copy_adts: vec::Vec<ItemKey>,
    drop_adts: [Option<ItemKey>; 2],
    cell_adt: Option<ItemKey>,
    covariant_adt: Option<ItemKey>,
    pub(super) s_adt: Option<ItemKey>,
    pub(super) pair_adt: Option<ItemKey>,
    solve_result: Option<ItemKey>,
    error_slot: Option<ItemKey>,
    deref_mut_adt: Option<ItemKey>,
}

impl crate::lower::LowerFacts for AdvFacts {}

#[test]
fn callable_coercion_keeps_capture_loans_and_exclusive_ownership() -> Result<(), crate::lower::Refusal> {
    let mut fx = Fx::new();
    let key = fx.strukt("Token", 0, &[]);
    let token = fx.adt(key, &[]);
    let unit = fx.unit();
    let owner = fx.func("owner", 0, &[token, token], unit, Default::default());
    fx.finish();
    let mut decls = Decls::new();
    decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[token, token], output: unit, slots: &[] });

    // let c = || { &mut x; }; x = y; c; c;
    // The signature has no regions. Only the environment can keep x borrowed.
    for (mode, owned) in [(None, false), (Some(Mutbl::Not), false), (Some(Mutbl::Mut), false), (Some(Mutbl::Not), true)] {
        let mut b = Bb::new();
        let x = b.param_mut("x");
        let y = b.param("y");
        let body = if let Some(m) = mode {
            let place = b.local(x);
            let borrow = b.borrow(m, place);
            let stmt = b.semi(borrow);
            b.block(&[stmt], None)
        } else {
            b.tuple(&[])
        };
        let closure = if owned { b.move_closure(&[], body) } else { b.closure(&[], body) };
        let c = b.bind("c");
        let init = b.let_(c, None, closure);
        let lhs = b.local(x);
        let rhs = b.local(y);
        let write = b.assign_expr(lhs, rhs);
        let set = b.semi(write);
        let first = b.local(c);
        let read = b.semi(first);
        let second = b.local(c);
        let reuse = b.semi(second);
        let root = b.block(&[init, set, read, reuse], None);
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        // Fx's callable contracts are typeck-private. Supply the committed
        // adjustment and its result types, retaining typeck's real captures.
        let ptr = crate::must_some(ck.closures.column::<2>().first().copied(), "closure signature");
        assert!(ck.adjusts.is_empty());
        ck.adjusts.push((closure, blaze_typeck::AdjustKind::ClosureFnPointer, ptr));
        *crate::must_some(ck.pat_ty.get_mut(c.ix()), "pattern") = ptr;
        *crate::must_some(ck.local_ty.get_mut(c.ix()), "binding") = ptr;
        for expr in [first, second] {
            *crate::must_some(ck.expr_ty.get_mut(expr.ix()), "read") = ptr;
        }
        let run = super::region_fixture::lower(&fx, &view, &mut ck, &AdvFacts::default(), &decls, Plant::None)?;
        assert_eq!(run.lines.iter().any(|s| s.starts_with("borrow Invalidated")), mode.is_some() && !owned, "{:?}", run.lines);
        assert_eq!(run.lines.iter().any(|s| s.contains("UseOfMoved")), owned || mode == Some(Mutbl::Mut), "{:?}", run.lines);
        assert!(mode.is_some() || run.lines.is_empty(), "{:?}", run.lines);
    }
    Ok(())
}

impl Facts for AdvFacts {
    fn regions(&self) -> &dyn crate::lower::RegionFacts {
        &crate::lower::NoRegions
    }
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> {
        None
    }
    fn implied_bounds(&self) -> Option<(&[(u32, Region)], &[(Region, Region)])> {
        None
    }
    fn constant_initializer(&self) -> bool {
        false
    }
    fn fn_binders(&self) -> bool {
        true
    }
    fn closure_bodies_checked(&self) -> bool {
        true
    }
    fn closure_requirements(&self, _: ExprId) -> &[crate::lower::Requirement] {
        &[]
    }
    fn async_bodies_checked(&self) -> bool {
        false
    }
    fn is_future(&self, _: PTy) -> Option<bool> {
        None
    }
    fn shape(&self, _: ItemKey) -> Option<crate::lower::Shape<'_>> {
        None
    }
    fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> {
        Some(false)
    }
    fn call_bounds(&self, _: ItemKey) -> Option<crate::lower::CallBounds<'_>> {
        None
    }
    fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> {
        Some(0)
    }
    fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Option<u32> {
        Some(0)
    }
    fn ties(&self, _: ItemKey) -> Option<crate::lower::Ties<'_>> {
        None
    }
    fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> {
        None
    }
    fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<crate::lower::FieldLead> {
        None
    }
    fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[crate::lower::FieldRegion]> {
        None
    }
    fn copy_args(&self, _: ItemKey) -> Option<&[bool]> {
        None
    }
    fn adt(&self, k: ItemKey) -> Option<AdtFacts> {
        let is_copy = self.copy_adts.contains(&k);
        Some(AdtFacts {
            copy: is_copy,
            drop_impl: self.drop_adts.contains(&Some(k)),
            needs_drop: self.drop_adts.contains(&Some(k)),
            lifetimes: 0,
            union: false,
            is_enum: self.solve_result == Some(k) || self.error_slot == Some(k),
            is_box: false,
        })
    }
    fn drop_args(&self, k: ItemKey) -> Option<&[bool]> {
        if self.cell_adt == Some(k) {
            Some(&[false])
        } else {
            Some(&[])
        }
    }
    fn inst_needs_drop(&self, _: PTy) -> Option<bool> {
        Some(false)
    }
    fn drop_strict(&self, k: ItemKey) -> Option<&[bool]> {
        if self.cell_adt == Some(k) && self.drop_adts.contains(&Some(k)) {
            Some(&[true])
        } else if self.cell_adt == Some(k) {
            Some(&[false])
        } else {
            Some(&[])
        }
    }
    fn drop_lifetimes(&self, _: ItemKey) -> Option<&[bool]> {
        Some(&[])
    }
    fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
        Some(CalleeFacts { writes_lifetimes: false, self_ref: false, c_variadic: false })
    }
    fn adt_variances(&self, k: ItemKey) -> Option<&[Variance]> {
        if self.cell_adt == Some(k) {
            Some(&[Variance::In])
        } else if self.covariant_adt == Some(k) {
            Some(&[Variance::Co])
        } else {
            Some(&[])
        }
    }
    fn field(&self, k: ItemKey, v: u32, name: Name) -> Option<u32> {
        if self.error_slot == Some(k) {
            return (v == 1 && name == Name::of_index(0)).then_some(0);
        }
        if self.cell_adt == Some(k) && self.drop_adts.contains(&Some(k)) && name == Name::of_index(0) {
            return Some(0);
        }
        if self.solve_result == Some(k) {
            if v == 0 && name == Name::of("order") {
                return Some(0);
            }
            return (v < 2 && name == Name::of("steps")).then_some(u32::from(v == 0));
        }
        if self.pair_adt == Some(k) || self.s_adt == Some(k) {
            if name == Name::of("a") {
                return Some(0);
            }
            if name == Name::of("b") {
                return Some(1);
            }
        }
        let _ = self.deref_mut_adt;
        None
    }
    fn field_count(&self, k: ItemKey, v: u32) -> Option<u32> {
        if self.error_slot == Some(k) {
            return (v < 2).then_some(v);
        }
        if self.cell_adt == Some(k) && self.drop_adts.contains(&Some(k)) {
            return Some(1);
        }
        if self.solve_result == Some(k) {
            return [2, 1].get(crate::index32(v)).copied();
        }
        if self.pair_adt == Some(k) || self.s_adt == Some(k) {
            Some(2)
        } else {
            Some(0)
        }
    }
    fn param_copy(&self, _: u32) -> bool {
        false
    }
}

fn has_unproven_outlives(lines: &[String]) -> bool {
    lines.iter().any(|l| l.contains("UnprovenOutlives"))
}

// =================================================================================================
// 1. Variance & Interior Mutability (`&mut T`, `UnsafeCell`/`Cell`, `fn(&'a T)`, `&out &'a T`)
// =================================================================================================

#[test]
fn shared_container_view_shortens_elements_only_in_covariant_storage() {
    let mut fx = Fx::new();
    let t = fx.param(0);
    let storage = fx.strukt("Storage", 1, &[("element", t)]);
    let u = fx.u32();
    let element = fx.r(Mutbl::Not, u);
    let container = fx.adt(storage, &[element]);
    let view = fx.r(Mutbl::Not, container);
    let shorten = fx.func("shorten", 0, &[view], view, vec::Vec::new());
    let extend = fx.func("extend", 0, &[view], view, vec::Vec::new());
    fx.finish();

    let mut decls = Decls::new();
    decls.adt(storage, 0);
    for (owner, slots) in [(shorten, [P0, P1, P0, P0]), (extend, [P0, P0, P0, P1])] {
        decls.func(owner, FnHead {
            lifetimes: 2, late: &[], outlives: &[(P1, P0)],
            inputs: &[view], output: view, slots: &slots,
        });
    }
    let mut b = Bb::new();
    let x = b.param("x");
    let value = b.local(x);
    let root = b.block(&[], Some(value));
    let check = |owner, facts: &AdvFacts| {
        crate::must_ok(findings(&fx, &b, owner, root, facts, &decls, Plant::None), "storage view lowered")
    };
    let owned = AdvFacts { covariant_adt: Some(storage), ..Default::default() };
    let cell = AdvFacts { cell_adt: Some(storage), ..Default::default() };
    assert!(check(shorten, &owned).is_empty());
    assert!(has_unproven_outlives(&check(extend, &owned)));
    assert!(has_unproven_outlives(&check(shorten, &cell)));
    // An unknown variance makes the relation coarse. A finding then refuses
    // the body instead of reporting a definitive lifetime error.
    let refusal = crate::must_err(findings(&fx, &b, shorten, root, &AdvFacts::default(), &decls, Plant::None), "missing storage variance cannot prove shortening");
    assert!(matches!(refusal.form, crate::lower::Form::Unified {
        why: crate::lower::Unified::VarianceUnknown { adt }
    } if adt == storage));
}

#[test]
fn adversarial_variance_mut_ref_cell_fn_ptr_and_out_ref() {
    let mut fx = Fx::new();
    let unit = fx.unit();
    let s_k = fx.strukt("S", 0, &[]);
    let s_ty = fx.adt(s_k, &[]);
    let p0 = fx.param(0);
    // `struct Cell<T> { value: T }` (invariant in T, modeling `UnsafeCell<T>`).
    let cell_k = fx.strukt("Cell", 1, &[("value", p0)]);

    let ref_s = fx.r(Mutbl::Not, s_ty);
    let mut_ref_s = fx.r(Mutbl::Mut, ref_s);
    let cell_ref_s = fx.adt(cell_k, &[ref_s]);
    let ref_cell_ref_s = fx.r(Mutbl::Not, cell_ref_s);
    let fp_list = fx.list(&[ref_s, unit]);
    let fn_ptr_ref_s = fx.ty(PNode::FnPtr(fp_list, FnPtrHeader::RUST));
    let out_ref_s = fx.ty(PNode::OutRef(ref_s));

    let f_mut_cov = fx.func("mut_cov", 0, &[mut_ref_s], mut_ref_s, vec::Vec::new());
    let f_cell_cov = fx.func("cell_cov", 0, &[ref_cell_ref_s], ref_cell_ref_s, vec::Vec::new());
    let f_fn_cov = fx.func("fn_cov", 0, &[fn_ptr_ref_s], fn_ptr_ref_s, vec::Vec::new());
    let f_fn_contra = fx.func("fn_contra", 0, &[fn_ptr_ref_s], fn_ptr_ref_s, vec::Vec::new());
    let f_out_cov = fx.func("out_cov", 0, &[out_ref_s, ref_s], out_ref_s, vec::Vec::new());
    fx.finish();

    let mut decls = Decls::new();
    decls.adt(s_k, 0);
    decls.adt(cell_k, 0);

    // 1. `&'a mut &'b S -> &'a mut &'a S` (with `'b: 'a`): MUST BE REJECTED!
    decls.func(
        f_mut_cov,
        FnHead {
            lifetimes: 2,
            late: &[],
            outlives: &[(P1, P0)],
            inputs: &[mut_ref_s],
            output: mut_ref_s,
            slots: &[P0, P1, P0, P0],
        },
    );
    // 2. `&'a Cell<&'b S> -> &'a Cell<&'a S>` (with `'b: 'a`): MUST BE REJECTED!
    decls.func(
        f_cell_cov,
        FnHead {
            lifetimes: 2,
            late: &[],
            outlives: &[(P1, P0)],
            inputs: &[ref_cell_ref_s],
            output: ref_cell_ref_s,
            slots: &[P0, P1, P0, P0],
        },
    );
    // 3. `fn(&'b S) -> fn(&'a S)` (with `'b: 'a`): MUST BE REJECTED (contravariance prevents lifetime laundering)!
    decls.func(
        f_fn_cov,
        FnHead {
            lifetimes: 2,
            late: &[],
            outlives: &[(P1, P0)],
            inputs: &[fn_ptr_ref_s],
            output: fn_ptr_ref_s,
            slots: &[P1, P0],
        },
    );
    // 4. Control: `fn(&'a S) -> fn(&'b S)` (with `'b: 'a`): ACCEPTED!
    decls.func(
        f_fn_contra,
        FnHead {
            lifetimes: 2,
            late: &[],
            outlives: &[(P1, P0)],
            inputs: &[fn_ptr_ref_s],
            output: fn_ptr_ref_s,
            slots: &[P0, P1],
        },
    );
    // 5. `fn out_cov<'a, 'b: 'a>(x: &'a out &'b S, s: &'b S) -> &'a out &'a S { *x = s; x }`:
    //    MUST BE REJECTED (`&out T` is invariant in `T`, without Form::Malformed)!
    decls.func(
        f_out_cov,
        FnHead {
            lifetimes: 2,
            late: &[],
            outlives: &[(P1, P0)],
            inputs: &[out_ref_s, ref_s],
            output: out_ref_s,
            slots: &[P0, P1, P1, P0, P0],
        },
    );

    let facts = AdvFacts { cell_adt: Some(cell_k), s_adt: Some(s_k), ..Default::default() };

    let run_id = |f: ItemKey| {
        let mut b = Bb::new();
        let x = b.param("x");
        let xe = b.local(x);
        let root = b.block(&[], Some(xe));
        findings(&fx, &b, f, root, &facts, &decls, Plant::None)
    };

    let mut_res = crate::must_ok(run_id(f_mut_cov), "mut_cov lowered");
    assert!(
        has_unproven_outlives(&mut_res),
        "covariant &mut T misuse MUST be rejected with UnprovenOutlives, got {mut_res:?}"
    );

    let cell_res = crate::must_ok(run_id(f_cell_cov), "cell_cov lowered");
    assert!(
        has_unproven_outlives(&cell_res),
        "covariant Cell<T>/UnsafeCell<T> misuse MUST be rejected with UnprovenOutlives, got {cell_res:?}"
    );

    let fn_bad = crate::must_ok(run_id(f_fn_cov), "fn_cov lowered");
    assert!(
        has_unproven_outlives(&fn_bad),
        "covariant fn(&'b S) -> fn(&'a S) lifetime laundering MUST be rejected, got {fn_bad:?}"
    );

    let fn_ok = crate::must_ok(run_id(f_fn_contra), "fn_contra lowered");
    assert!(fn_ok.is_empty(), "contravariant fn(&'a S) -> fn(&'b S) must be accepted, got {fn_ok:?}");

    let out_bad = {
        let mut b = Bb::new();
        let x = b.param("x");
        let s = b.param("s");
        let lx1 = b.local(x);
        let dx = b.deref_expr(lx1);
        let ls = b.local(s);
        let asgn = b.assign_expr(dx, ls);
        let st = b.semi(asgn);
        let lx2 = b.local(x);
        let root = b.block(&[st], Some(lx2));
        crate::must_ok(findings(&fx, &b, f_out_cov, root, &facts, &decls, Plant::None), "out_cov lowered without Form::Malformed")
    };
    assert!(
        has_unproven_outlives(&out_bad),
        "covariant &out &'b S -> &out &'a S MUST be rejected with UnprovenOutlives, got {out_bad:?}"
    );
}

// =================================================================================================
// 2. Borrowck / Polonius Corner Cases & Uninitialized Local Across Branch Merge
// =================================================================================================

#[test]
fn nested_variant_zero_selects_char_in_the_residual_union() -> Result<(), crate::lower::Refusal> {
    check_nested_char(false)
}

#[test]
fn residual_at_binding_excludes_the_inner_variant_from_the_fallback() -> Result<(), crate::lower::Refusal> {
    check_nested_char(true)
}

fn check_nested_char(with_wide: bool) -> Result<(), crate::lower::Refusal> {
    use blaze_typeck::UnionPat;
    use crate::lower::{Form, Refusal};

    let mut fx = Fx::new();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let number = fx.u32();
    let members = if with_wide {
        let wide = fx.ty(PNode::Uint(UintTy::U64));
        fx.list(&[flag, letter, number, wide])
    } else {
        fx.list(&[flag, letter, number])
    };
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, vec::Vec::new());
    fx.finish();
    let mut decls = Decls::new();
    decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[union], output: unit, slots: &[] });

    let mut b = Bb::new();
    let x = b.param("x");
    let input = b.local(x);
    let bool_ty = b.ty(PNode::Bool);
    let char_ty = b.ty(PNode::Char);
    let first = b.bind_typed("a", bool_ty);
    let inner = b.bind_typed("b", char_ty);
    let rest = b.bind_sub("rest", inner);
    let last = b.bind("c");
    let arms = [first, rest, last].map(|pat| (pat, b.tuple(&[])));
    let root = b.match_(input, &arms);
    let view = b.view(owner, root);
    let mut ck = checked(&fx, &view);
    assert_eq!(ck.union_pat_of(first), Some(UnionPat::Variant(0)));
    assert_eq!(ck.union_pat_of(rest), Some(UnionPat::Residual));
    assert_eq!(ck.union_pat_of(inner), Some(UnionPat::Variant(0)));
    let facts = AdvFacts::default();
    let run = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None)?;
    assert!(run.lines.is_empty(), "{:?}", run.lines);
    if with_wide {
        assert_eq!(ck.union_pat_of(last), Some(UnionPat::Residual));
        let letter = crate::must_ok(ck.types.intern(PNode::Char), "checked char");
        let number = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U32)), "checked u32");
        let wide = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U64)), "checked u64");
        let list = crate::must_ok(ck.types.intern_list(&[number, wide]), "remaining members");
        let expected = crate::must_ok(ck.types.intern(PNode::Union(list)), "valid fallback");
        assert_eq!(ck.pat_ty.get(last.ix()), Some(&expected));
        assert_eq!(ck.local_ty.get(last.ix()), Some(&expected));

        // Keep both columns consistent and the same width, but reintroduce char.
        let list = crate::must_ok(ck.types.intern_list(&[letter, number]), "consumed member");
        let bad = crate::must_ok(ck.types.intern(PNode::Union(list)), "corrupt fallback");
        *crate::must_some(ck.pat_ty.get_mut(last.ix()), "fallback pattern") = bad;
        *crate::must_some(ck.local_ty.get_mut(last.ix()), "fallback binding") = bad;
        let range = crate::must_some(view.pat_ranges.get(last.ix()).copied(), "fallback span");
        let result = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None);
        assert_eq!(result.err(), Some(Refusal { form: Form::Malformed, range }));
    }
    Ok(())
}

#[test]
fn residual_binding_requires_the_exact_remaining_members() -> Result<(), crate::lower::Refusal> {
    check_char_residual(&[])
}

#[test]
fn untyped_at_bindings_preserve_the_consumed_char_tag() -> Result<(), crate::lower::Refusal> {
    check_char_residual(&["outer"])?;
    check_char_residual(&["inner", "middle", "outer"])
}

fn check_char_residual(wrappers: &[&str]) -> Result<(), crate::lower::Refusal> {
    use blaze_typeck::UnionPat;
    use crate::lower::{Form, Refusal};

    let mut fx = Fx::new();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let number = fx.u32();
    let members = fx.list(&[flag, letter, number]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, vec::Vec::new());
    fx.finish();
    let mut decls = Decls::new();
    decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[union], output: unit, slots: &[] });

    let mut b = Bb::new();
    let x = b.param("x");
    let input = b.local(x);
    let char_ty = b.ty(PNode::Char);
    let c = b.bind_typed("c", char_ty);
    let mut first = c;
    for &name in wrappers {
        first = b.bind_sub(name, first);
    }
    let rest = b.bind("rest");
    let arms = [first, rest].map(|pat| (pat, b.tuple(&[])));
    let root = b.match_(input, &arms);
    let view = b.view(owner, root);
    let mut ck = checked(&fx, &view);
    assert_eq!(ck.union_pat_of(c), Some(UnionPat::Variant(1)));
    if first != c {
        assert_eq!(ck.union_pat_of(first), None);
    }
    assert_eq!(ck.union_pat_of(rest), Some(UnionPat::Residual));
    let facts = AdvFacts::default();
    let run = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None)?;
    assert!(run.lines.is_empty(), "{:?}", run.lines);

    // Corrupt only the catch-all binding. No nested variant can mask a missed validation.
    let flag = crate::must_ok(ck.types.intern(PNode::Bool), "checked bool");
    let letter = crate::must_ok(ck.types.intern(PNode::Char), "checked char");
    let number = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U32)), "checked u32");
    let other = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U8)), "nonmember");
    let range = crate::must_some(view.pat_ranges.get(rest.ix()).copied(), "residual span");
    for bad in [[flag, letter].as_slice(), &[number, flag], &[flag, flag], &[flag, other], &[flag, letter, number]] {
        let list = crate::must_ok(ck.types.intern_list(bad), "malformed members");
        let ty = crate::must_ok(ck.types.intern(PNode::Union(list)), "malformed residual");
        *crate::must_some(ck.local_ty.get_mut(rest.ix()), "residual binding") = ty;
        let result = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None);
        assert_eq!(result.err(), Some(Refusal { form: Form::Malformed, range }), "{bad:?}");
    }

    // Agreement between both columns cannot put a consumed tag back in the union.
    let list = crate::must_ok(ck.types.intern_list(&[flag, letter]), "wrong remaining members");
    let ty = crate::must_ok(ck.types.intern(PNode::Union(list)), "wrong residual");
    *crate::must_some(ck.pat_ty.get_mut(rest.ix()), "residual pattern") = ty;
    *crate::must_some(ck.local_ty.get_mut(rest.ix()), "residual binding") = ty;
    let result = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None);
    assert_eq!(result.err(), Some(Refusal { form: Form::Malformed, range }));
    Ok(())
}

#[test]
fn literal_payloads_preserve_consumed_and_untouched_union_tags() -> Result<(), crate::lower::Refusal> {
    use blaze_typeck::{Lit, UnionPat};
    use crate::lower::{Form, Refusal};

    #[derive(Clone, Copy)]
    enum Arms {
        BothBools,
        BothBoolsAndZero,
        ZeroAndChar,
        ZeroAndCharWithU64,
        TrueAndChar,
        TrueAndCharWithU64,
        UnsignedZeroAndChar(UintTy),
        UnsignedZeroAndCharWithU64(UintTy),
    }

    let u4 = crate::must_some(UintTy::bits(4), "u4 width");
    for case in [
        Arms::BothBools,
        Arms::BothBoolsAndZero,
        Arms::ZeroAndChar,
        Arms::ZeroAndCharWithU64,
        Arms::TrueAndChar,
        Arms::TrueAndCharWithU64,
        Arms::UnsignedZeroAndChar(UintTy::U8),
        Arms::UnsignedZeroAndChar(UintTy::Usize),
        Arms::UnsignedZeroAndChar(u4),
        Arms::UnsignedZeroAndCharWithU64(UintTy::U8),
        Arms::UnsignedZeroAndCharWithU64(UintTy::Usize),
        Arms::UnsignedZeroAndCharWithU64(u4),
    ] {
        let mut fx = Fx::new();
        let first_node = if let Arms::UnsignedZeroAndChar(kind) | Arms::UnsignedZeroAndCharWithU64(kind) = case {
            PNode::Uint(kind)
        } else {
            PNode::Bool
        };
        let head = fx.ty(first_node);
        let letter = fx.ty(PNode::Char);
        let number = fx.u32();
        let members = if matches!(
            case, Arms::ZeroAndCharWithU64 | Arms::TrueAndCharWithU64 | Arms::UnsignedZeroAndCharWithU64(_)
        ) {
            let wide = fx.ty(PNode::Uint(UintTy::U64));
            fx.list(&[head, letter, number, wide])
        } else {
            fx.list(&[head, letter, number])
        };
        let union = fx.ty(PNode::Union(members));
        let unit = fx.unit();
        let owner = fx.func("consume", 0, &[union], unit, vec::Vec::new());
        fx.finish();
        let mut decls = Decls::new();
        decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[union], output: unit, slots: &[] });

        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let zero_arm = |b: &mut Bb, kind| {
            let ty = b.ty(PNode::Uint(kind));
            let zero = crate::must_ok(b.int_pat_value(0), "zero payload");
            b.bind_typed_sub("n", ty, Some(zero))
        };
        let (first, second, tags) = match case {
            Arms::BothBools | Arms::BothBoolsAndZero => {
                let ty = b.ty(PNode::Bool);
                let yes = b.lit_pat(Lit::Bool(true));
                let no = b.lit_pat(Lit::Bool(false));
                (b.bind_typed_sub("a", ty, Some(yes)), b.bind_typed_sub("b", ty, Some(no)), [0, 0])
            }
            Arms::ZeroAndChar | Arms::ZeroAndCharWithU64 => {
                let char_ty = b.ty(PNode::Char);
                (zero_arm(&mut b, UintTy::U32), b.bind_typed("c", char_ty), [2, 1])
            }
            Arms::UnsignedZeroAndChar(kind) | Arms::UnsignedZeroAndCharWithU64(kind) => {
                let char_ty = b.ty(PNode::Char);
                (zero_arm(&mut b, kind), b.bind_typed("c", char_ty), [0, 1])
            }
            Arms::TrueAndChar | Arms::TrueAndCharWithU64 => {
                let ty = b.ty(PNode::Bool);
                let yes = b.lit_pat(Lit::Bool(true));
                let char_ty = b.ty(PNode::Char);
                (b.bind_typed_sub("a", ty, Some(yes)), b.bind_typed("c", char_ty), [0, 1])
            }
        };
        let rest = b.bind("rest");
        let root = if matches!(case, Arms::BothBoolsAndZero) {
            // Both bool values are covered, but nonzero u32 values remain.
            let arms = [first, second, zero_arm(&mut b, UintTy::U32), rest].map(|pat| (pat, b.tuple(&[])));
            b.match_(input, &arms)
        } else {
            let arms = [first, second, rest].map(|pat| (pat, b.tuple(&[])));
            b.match_(input, &arms)
        };
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        assert_eq!([first, second].map(|p| ck.union_pat_of(p)), tags.map(|t| Some(UnionPat::Variant(t))));
        assert_eq!(ck.union_pat_of(rest), Some(UnionPat::Residual));
        let head = crate::must_ok(ck.types.intern(first_node), "checked first member");
        let letter = crate::must_ok(ck.types.intern(PNode::Char), "checked char");
        let number = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U32)), "checked u32");
        let (members, corrupt, omission) = match case {
            Arms::BothBools | Arms::BothBoolsAndZero => {
                (ck.types.intern_list(&[letter, number]), [[head, letter], [head, number]], None)
            }
            Arms::ZeroAndChar | Arms::TrueAndChar | Arms::UnsignedZeroAndChar(_) => {
                (ck.types.intern_list(&[head, number]), [[letter, number], [head, letter]], None)
            }
            Arms::ZeroAndCharWithU64 | Arms::TrueAndCharWithU64 | Arms::UnsignedZeroAndCharWithU64(_) => {
                // Each omission leaves two ordered tags and keeps the consumed char absent.
                // In particular, [u32, u64] drops all nonzero values of the first unsigned tag.
                let wide = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U64)), "checked u64");
                (ck.types.intern_list(&[head, number, wide]), [[head, number], [number, wide]], Some([head, wide]))
            }
        };
        let list = crate::must_ok(members, "remaining members");
        let expected = crate::must_ok(ck.types.intern(PNode::Union(list)), "valid residual");
        assert_eq!(ck.pat_ty.get(rest.ix()), Some(&expected));
        assert_eq!(ck.local_ty.get(rest.ix()), Some(&expected));
        let facts = AdvFacts::default();
        let run = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None)?;
        assert!(run.lines.is_empty(), "{:?}", run.lines);

        let range = crate::must_some(view.pat_ranges.get(rest.ix()).copied(), "residual span");
        for bad in corrupt.into_iter().chain(omission) {
            let list = crate::must_ok(ck.types.intern_list(&bad), "corrupt members");
            let ty = crate::must_ok(ck.types.intern(PNode::Union(list)), "corrupt residual");
            *crate::must_some(ck.pat_ty.get_mut(rest.ix()), "residual pattern") = ty;
            *crate::must_some(ck.local_ty.get_mut(rest.ix()), "residual binding") = ty;
            let result = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None);
            assert_eq!(result.err(), Some(Refusal { form: Form::Malformed, range }), "{bad:?}");
        }
    }
    Ok(())
}

#[test]
fn empty_byte_string_still_requires_the_slice_tag() -> Result<(), crate::lower::Refusal> {
    use blaze_typeck::{Lit, UnionPat};
    use crate::lower::{Form, Refusal};

    // With u64 present, omitting the slice still leaves a well-formed two-member union.
    for extra in [false, true] {
        let mut fx = Fx::new();
        let byte = fx.ty(PNode::Uint(UintTy::U8));
        let slice = fx.ty(PNode::Slice(byte));
        let bytes = fx.r(Mutbl::Not, slice);
        let letter = fx.ty(PNode::Char);
        let number = fx.u32();
        let members = if extra {
            let wide = fx.ty(PNode::Uint(UintTy::U64));
            fx.list(&[bytes, letter, number, wide])
        } else {
            fx.list(&[bytes, letter, number])
        };
        let union = fx.ty(PNode::Union(members));
        let unit = fx.unit();
        let owner = fx.func("consume", 0, &[union], unit, vec::Vec::new());
        fx.finish();
        let mut decls = Decls::new();
        decls.func(owner, FnHead {
            lifetimes: 0, late: &[], outlives: &[], inputs: &[union], output: unit, slots: &[Region::Static],
        });

        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let byte = b.ty(PNode::Uint(UintTy::U8));
        let slice = b.ty(PNode::Slice(byte));
        let bytes = b.ty(PNode::Ref(Mutbl::Not, slice));
        let empty = b.lit_pat(Lit::ByteStr(0));
        let partial = b.bind_typed_sub("bytes", bytes, Some(empty));
        let letter = b.ty(PNode::Char);
        let consumed = b.bind_typed("c", letter);
        let rest = b.bind("rest");
        let arms = [partial, consumed, rest].map(|pat| (pat, b.tuple(&[])));
        let root = b.match_(input, &arms);
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        assert_eq!(ck.union_pat_of(partial), Some(UnionPat::Variant(0)));
        assert_eq!(ck.union_pat_of(consumed), Some(UnionPat::Variant(1)));
        assert_eq!(ck.union_pat_of(rest), Some(UnionPat::Residual));
        let bytes = crate::must_some(ck.local_ty.get(partial.ix()).copied(), "checked byte slice");
        let number = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U32)), "checked u32");
        let (valid, bad) = if extra {
            let wide = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U64)), "checked u64");
            (ck.types.intern_list(&[bytes, number, wide]), ck.types.intern_list(&[number, wide]))
        } else {
            (ck.types.intern_list(&[bytes, number]), ck.types.intern_list(&[number]))
        };
        let valid = crate::must_ok(valid, "remaining members");
        let expected = crate::must_ok(ck.types.intern(PNode::Union(valid)), "valid residual");
        assert_eq!(ck.pat_ty.get(rest.ix()), Some(&expected));
        assert_eq!(ck.local_ty.get(rest.ix()), Some(&expected));
        let facts = AdvFacts::default();
        let run = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None)?;
        assert!(run.lines.is_empty(), "{:?}", run.lines);

        let bad = crate::must_ok(bad, "members missing the slice");
        let ty = crate::must_ok(ck.types.intern(PNode::Union(bad)), "corrupt residual");
        *crate::must_some(ck.pat_ty.get_mut(rest.ix()), "residual pattern") = ty;
        *crate::must_some(ck.local_ty.get_mut(rest.ix()), "residual binding") = ty;
        let range = crate::must_some(view.pat_ranges.get(rest.ix()).copied(), "residual span");
        let result = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None);
        assert_eq!(result.err(), Some(Refusal { form: Form::Malformed, range }));
    }
    Ok(())
}

#[test]
fn sixteen_zero_arms_still_require_u4() -> Result<(), crate::lower::Refusal> {
    check_scalar_residual(ScalarArms::Unsigned { width: 4, values: &[0; 16] }, false)
}

#[test]
fn four_distinct_arms_exclude_u2() -> Result<(), crate::lower::Refusal> {
    check_scalar_residual(ScalarArms::Unsigned { width: 2, values: &[0, 1, 2, 3] }, true)
}

#[test]
fn partial_byte_range_still_requires_u8_after_consuming_u64() -> Result<(), crate::lower::Refusal> {
    check_scalar_residual(ScalarArms::Ranges(UintTy::U8, &[(Some(0), Some(1))]), false)
}

#[test]
fn only_the_unbounded_range_exhausts_usize() -> Result<(), crate::lower::Refusal> {
    for end in [None, Some(1), Some(u128::from(u64::MAX))] {
        check_scalar_residual(ScalarArms::Ranges(UintTy::Usize, &[(Some(0), end)]), false)?;
    }
    check_scalar_residual(ScalarArms::Ranges(UintTy::Usize, &[(None, None)]), true)
}

#[test]
fn adjacent_half_ranges_exclude_u8_from_the_residual() -> Result<(), crate::lower::Refusal> {
    let halves = [(Some(0), Some(127)), (Some(128), Some(255))];
    check_scalar_residual(ScalarArms::Ranges(UintTy::U8, &halves), true)
}

#[test]
fn bridging_the_last_gap_excludes_u16_from_the_residual() -> Result<(), crate::lower::Refusal> {
    let edges = [(Some(20), Some(65535)), (Some(0), Some(9))];
    check_scalar_residual(ScalarArms::Ranges(UintTy::U16, &edges), false)?;
    let [upper, lower] = edges;
    check_scalar_residual(ScalarArms::Ranges(UintTy::U16, &[upper, lower, (Some(10), Some(19))]), true)
}

#[test]
fn true_alone_still_requires_the_bool_reference() -> Result<(), crate::lower::Refusal> {
    check_scalar_residual(ScalarArms::BoolRef(&[true]), false)
}

#[test]
fn both_bool_values_exclude_the_bool_reference() -> Result<(), crate::lower::Refusal> {
    check_scalar_residual(ScalarArms::BoolRef(&[true, false]), true)
}

#[test]
fn typed_alias_at_zero_keeps_the_other_bytes_in_the_residual() -> Result<(), crate::lower::Refusal> {
    check_scalar_residual(ScalarArms::TypedByteAlias(Some(0)), false)
}

#[test]
fn typed_alias_without_a_subpattern_exhausts_u8() -> Result<(), crate::lower::Refusal> {
    check_scalar_residual(ScalarArms::TypedByteAlias(None), true)
}

#[test]
fn empty_byte_string_exhausts_the_zero_length_array_tag() -> Result<(), crate::lower::Refusal> {
    check_scalar_residual(ScalarArms::EmptyByteArrayRef, true)
}

#[derive(Clone, Copy)]
enum ScalarArms<'a> {
    TypedByteAlias(Option<u8>),
    Unsigned { width: u8, values: &'a [u128] },
    Ranges(UintTy, &'a [(Option<u128>, Option<u128>)]),
    BoolRef(&'a [bool]),
    EmptyByteArrayRef,
}

fn check_scalar_residual(case: ScalarArms<'_>, exhausted: bool) -> Result<(), crate::lower::Refusal> {
    use blaze_typeck::{Lit, Pat, UnionPat};
    use crate::lower::{Form, Refusal};

    let scalar = match case {
        ScalarArms::Unsigned { width, .. } => PNode::Uint(crate::must_some(UintTy::bits(width), "small integer width")),
        ScalarArms::BoolRef(_) => PNode::Bool,
        ScalarArms::Ranges(kind, _) => PNode::Uint(kind),
        ScalarArms::TypedByteAlias(_) | ScalarArms::EmptyByteArrayRef => PNode::Uint(UintTy::U8),
    };
    // With a fourth tag both corruptions remain proper unions and pass the size check.
    for extra in [false, true] {
        let mut fx = Fx::new();
        let inner = fx.ty(scalar);
        let (head, slots): (_, &[Region]) = match case {
            ScalarArms::TypedByteAlias(_) | ScalarArms::Unsigned { .. } | ScalarArms::Ranges(..) => (inner, &[]),
            ScalarArms::BoolRef(_) => (fx.r(Mutbl::Not, inner), &[Region::Static]),
            ScalarArms::EmptyByteArrayRef => {
                let array = fx.array(inner, 0);
                (fx.r(Mutbl::Not, array), &[Region::Static])
            }
        };
        let letter = fx.ty(PNode::Char);
        let number = fx.u32();
        let members = if extra {
            let wide = fx.ty(PNode::Uint(UintTy::U64));
            fx.list(&[head, letter, number, wide])
        } else {
            fx.list(&[head, letter, number])
        };
        let union = fx.ty(PNode::Union(members));
        let unit = fx.unit();
        let owner = fx.func("consume", 0, &[union], unit, vec::Vec::new());
        fx.finish();
        let mut decls = Decls::new();
        decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[union], output: unit, slots });

        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let inner = b.ty(scalar);
        let ty = match case {
            ScalarArms::TypedByteAlias(_) | ScalarArms::Unsigned { .. } | ScalarArms::Ranges(..) => inner,
            ScalarArms::BoolRef(_) => b.ty(PNode::Ref(Mutbl::Not, inner)),
            ScalarArms::EmptyByteArrayRef => {
                let size = b.ty(PNode::Uint(UintTy::Usize));
                let zero = b.ty(PNode::ConstValue { ty: size, bits: 0 });
                let array = b.ty(PNode::Array(inner, zero));
                b.ty(PNode::Ref(Mutbl::Not, array))
            }
        };
        let heap = blaze_own::testing::heap().alloc();
        let mut arms = LinearGuard::new(cap::Vec::new(), move |rows: cap::Vec<_>| rows.drop_with(heap));
        let mut ranges = LinearGuard::new(cap::Vec::new(), move |rows: cap::Vec<_>| rows.drop_with(heap));
        {
            let mut push_literal = |b: &mut Bb, point| {
                let pat = b.bind_typed_sub("n", ty, Some(point));
                crate::must_ok(with alloc = heap { arms.try_push((pat, b.tuple(&[]))) }, "literal arm");
            };
            match case {
                ScalarArms::TypedByteAlias(value) => {
                    // The outer binding selects u8. An inner (alias: u8) @ 0 leaves 1..=255 live.
                    let sub = value.map(|n| crate::must_ok(b.int_pat_value(u128::from(n)), "byte payload"));
                    let alias = b.bind_typed_sub("alias", ty, sub);
                    push_literal(&mut b, alias);
                }
                ScalarArms::Unsigned { values, .. } => {
                    for &value in values {
                        let point = crate::must_ok(b.int_pat_value(value), "integer payload");
                        push_literal(&mut b, point);
                    }
                }
                ScalarArms::Ranges(_, bounds) => {
                    for &(start, end) in bounds {
                        let lo = start.map(|n| crate::must_ok(b.int_pat_value(n), "lower endpoint"));
                        let hi = end.map(|n| crate::must_ok(b.int_pat_value(n), "upper endpoint"));
                        // Bb's general pattern builder is private to typeck.
                        let slot = b.wild();
                        let range = Pat::Range { lo, hi, inclusive: hi.is_some() };
                        crate::must_ok(with alloc = heap { ranges.try_push((slot, range)) }, "range pattern");
                        push_literal(&mut b, slot);
                    }
                }
                ScalarArms::BoolRef(values) => {
                    for &value in values {
                        let point = b.lit_pat(Lit::Bool(value));
                        push_literal(&mut b, point);
                    }
                }
                ScalarArms::EmptyByteArrayRef => {
                    let point = b.lit_pat(Lit::ByteStr(0));
                    push_literal(&mut b, point);
                }
            }
        }
        let consume_wide = extra && (exhausted || matches!(case, ScalarArms::TypedByteAlias(_) | ScalarArms::Ranges(..)));
        if !exhausted || extra {
            let other = b.ty(if consume_wide { PNode::Uint(UintTy::U64) } else { PNode::Char });
            let pat = b.bind_typed("other", other);
            crate::must_ok(with alloc = heap { arms.try_push((pat, b.tuple(&[]))) }, "consumed member");
        }
        let rest = b.bind("rest");
        crate::must_ok(with alloc = heap { arms.try_push((rest, b.tuple(&[]))) }, "residual arm");
        let root = b.match_(input, &arms);
        let mut view = b.view(owner, root);
        let mut pats = fixture_copy(view.pats);
        for &(slot, range) in ranges.iter() {
            *crate::must_some(pats.get_mut(slot.ix()), "range slot") = range;
        }
        view.pats = &pats;
        let mut ck = checked(&fx, &view);
        assert_eq!(ck.union_pat_of(rest), Some(UnionPat::Residual));
        let first = crate::must_some(arms.first(), "first literal arm").0;
        assert_eq!(ck.union_pat_of(first), Some(UnionPat::Variant(0)));
        let head = crate::must_some(ck.local_ty.get(first.ix()).copied(), "checked scalar member");
        let letter = crate::must_ok(ck.types.intern(PNode::Char), "checked char");
        let number = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U32)), "checked u32");
        let (valid, bad) = if exhausted {
            (ck.types.intern_list(&[letter, number]), ck.types.intern_list(&[head, letter, number]))
        } else if consume_wide {
            (ck.types.intern_list(&[head, letter, number]), ck.types.intern_list(&[letter, number]))
        } else if extra {
            let wide = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U64)), "checked u64");
            (ck.types.intern_list(&[head, number, wide]), ck.types.intern_list(&[number, wide]))
        } else {
            (ck.types.intern_list(&[head, number]), ck.types.intern_list(&[number]))
        };
        let valid = crate::must_ok(valid, "remaining members");
        let expected = crate::must_ok(ck.types.intern(PNode::Union(valid)), "valid residual");
        assert_eq!(ck.pat_ty.get(rest.ix()), Some(&expected));
        assert_eq!(ck.local_ty.get(rest.ix()), Some(&expected));
        let facts = AdvFacts::default();
        let run = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None)?;
        assert!(run.lines.is_empty(), "{:?}", run.lines);

        // Restoring the exhausted tag alone preserves both required tags. Also try
        // replacing either required tag while keeping the valid residual's size.
        let replacements = if exhausted && !extra {
            Some([ck.types.intern_list(&[head, letter]), ck.types.intern_list(&[head, number])])
        } else {
            None
        };
        let range = crate::must_some(view.pat_ranges.get(rest.ix()).copied(), "residual span");
        for members in core::iter::once(bad).chain(replacements.into_iter().flatten()) {
            let list = crate::must_ok(members, "corrupt members");
            let ty = crate::must_ok(ck.types.intern(PNode::Union(list)), "corrupt residual");
            *crate::must_some(ck.pat_ty.get_mut(rest.ix()), "residual pattern") = ty;
            *crate::must_some(ck.local_ty.get_mut(rest.ix()), "residual binding") = ty;
            let result = super::region_fixture::lower(&fx, &view, &mut ck, &facts, &decls, Plant::None);
            assert_eq!(result.err(), Some(Refusal { form: Form::Malformed, range }), "{list:?}");
        }
    }
    Ok(())
}

#[test]
fn guarded_variant_remains_in_the_catch_all_union() -> Result<(), crate::lower::Refusal> {
    use blaze_typeck::UnionPat;

    let mut fx = Fx::new();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let number = fx.u32();
    let members = fx.list(&[flag, letter, number]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let inputs = [union, flag];
    let owner = fx.func("consume", 0, &inputs, unit, vec::Vec::new());
    fx.finish();
    let mut decls = Decls::new();
    decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &inputs, output: unit, slots: &[] });

    for consume_number in [false, true] {
        let mut b = Bb::new();
        let x = b.param("x");
        let cond = b.param("cond");
        let input = b.local(x);
        let guard = b.local(cond);
        let char_ty = b.ty(PNode::Char);
        let first = b.bind_typed("c", char_ty);
        let guarded = (first, Some(guard), b.tuple(&[]));
        let rest = b.bind("rest");
        let fallback = (rest, None, b.tuple(&[]));
        let root = if consume_number {
            let bool_ty = b.ty(PNode::Bool);
            let literal = b.lit_pat(blaze_typeck::Lit::Bool(true));
            let partial = b.bind_typed_sub("flag", bool_ty, Some(literal));
            let bool_arm = (partial, None, b.tuple(&[]));
            let number_ty = b.ty(PNode::Uint(UintTy::U32));
            let number_arm = (b.bind_typed("n", number_ty), None, b.tuple(&[]));
            b.match_guarded(input, &[guarded, bool_arm, number_arm, fallback])
        } else {
            b.match_guarded(input, &[guarded, fallback])
        };
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        assert_eq!(ck.union_pat_of(first), Some(UnionPat::Variant(1)));
        assert_eq!(ck.union_pat_of(rest), consume_number.then_some(UnionPat::Residual));
        let flag = crate::must_ok(ck.types.intern(PNode::Bool), "checked bool");
        let letter = crate::must_ok(ck.types.intern(PNode::Char), "checked char");
        let number = crate::must_ok(ck.types.intern(PNode::Uint(UintTy::U32)), "checked u32");
        let list = if consume_number {
            ck.types.intern_list(&[flag, letter])
        } else {
            ck.types.intern_list(&[flag, letter, number])
        };
        let list = crate::must_ok(list, "remaining members");
        let expected = crate::must_ok(ck.types.intern(PNode::Union(list)), "catch-all union");
        assert_eq!(ck.local_ty.get(rest.ix()), Some(&expected));
        let run = super::region_fixture::lower(&fx, &view, &mut ck, &AdvFacts::default(), &decls, Plant::None)?;
        assert!(run.lines.is_empty(), "{:?}", run.lines);
    }
    Ok(())
}

#[test]
fn adversarial_borrowck_two_phase_reborrow_partial_move_deref_mut_closure_and_uninit() {
    let mut fx = Fx::new();
    let copy_tr = fx.tr("Copy", 1, vec::Vec::new(), &[]);
    fx.lang(LangItem::Copy, copy_tr);
    let deref_tr = fx.tr("Deref", 1, vec::Vec::new(), &["Target"]);
    fx.lang(LangItem::Deref, deref_tr);
    let deref_mut_tr = fx.tr("DerefMut", 1, vec::Vec::new(), &[]);
    fx.lang(LangItem::DerefMut, deref_mut_tr);

    let u32_t = fx.u32();
    let bool_t = fx.ty(PNode::Bool);
    let unit = fx.unit();
    fx.imp("impl Copy for u32", 0, u32_t, Some((copy_tr, &[])), &[], vec::Vec::new());
    fx.imp("impl Copy for bool", 0, bool_t, Some((copy_tr, &[])), &[], vec::Vec::new());

    let s_k = fx.strukt("S", 0, &[("a", u32_t), ("b", u32_t)]);
    let s_ty = fx.adt(s_k, &[]);
    let ref_s = fx.r(Mutbl::Not, s_ty);
    let mut_s = fx.r(Mutbl::Mut, s_ty);
    let mut_mut_s = fx.r(Mutbl::Mut, mut_s);

    let pair_k = fx.strukt("Pair", 0, &[("a", s_ty), ("b", s_ty)]);
    let pair_ty = fx.adt(pair_k, &[]);

    let box_k = fx.strukt("MyBox", 0, &[]);
    let box_ty = fx.adt(box_k, &[]);
    let ref_box = fx.r(Mutbl::Not, box_ty);
    let mut_box = fx.r(Mutbl::Mut, box_ty);
    let imp_deref = fx.imp("impl Deref for MyBox", 0, box_ty, Some((deref_tr, &[])), &[("Target", s_ty)], vec::Vec::new());
    let deref_fn = fx.impl_fn(imp_deref, "deref", true, &[ref_box], ref_s);
    let imp_deref_mut = fx.imp("impl DerefMut for MyBox", 0, box_ty, Some((deref_mut_tr, &[])), &[], vec::Vec::new());
    let deref_mut_fn = fx.impl_fn(imp_deref_mut, "deref_mut", true, &[mut_box], mut_s);

    let imp_s = fx.imp("impl S", 0, s_ty, None, &[], vec::Vec::new());
    let s_push = fx.impl_fn(imp_s, "push", true, &[mut_s, u32_t], unit);

    let take_mut_s = fx.func("take_mut_s", 0, &[mut_s], u32_t, vec::Vec::new());
    let use_ref_s = fx.func("use_ref_s", 0, &[ref_s], unit, vec::Vec::new());
    let use_mut_s = fx.func("use_mut_s", 0, &[mut_s], unit, vec::Vec::new());
    let use_s = fx.func("use_s", 0, &[s_ty], unit, vec::Vec::new());
    let use_pair = fx.func("use_pair", 0, &[pair_ty], unit, vec::Vec::new());
    let ref_u32 = fx.r(Mutbl::Not, u32_t);
    let use_ref_u32 = fx.func("use_ref_u32", 0, &[ref_u32], unit, vec::Vec::new());
    let make_s = fx.func("make_s", 0, &[], s_ty, vec::Vec::new());

    let f_two_phase = fx.func("bad_two_phase", 0, &[s_ty], unit, vec::Vec::new());
    let f_reborrow = fx.func("bad_reborrow", 0, &[mut_mut_s], mut_s, vec::Vec::new());
    let f_partial = fx.func("bad_partial_move", 0, &[pair_ty], unit, vec::Vec::new());
    let f_deref_mut = fx.func("bad_deref_mut", 0, &[box_ty], unit, vec::Vec::new());
    let f_closure = fx.func("bad_closure_mut", 0, &[s_ty], unit, vec::Vec::new());
    let f_uninit = fx.func("bad_uninit_merge", 0, &[bool_t], unit, vec::Vec::new());
    fx.finish();

    let mut decls = Decls::new();
    decls.adt(s_k, 0);
    decls.adt(pair_k, 0);
    decls.adt(box_k, 0);
    decls.func(deref_fn, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_box], output: ref_s, slots: &[P0, P0] });
    decls.func(deref_mut_fn, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[mut_box], output: mut_s, slots: &[P0, P0] });
    decls.func(s_push, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[mut_s, u32_t], output: unit, slots: &[P0] });
    decls.func(take_mut_s, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[mut_s], output: u32_t, slots: &[P0] });
    decls.func(use_ref_s, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_s], output: unit, slots: &[P0] });
    decls.func(use_mut_s, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[mut_s], output: unit, slots: &[P0] });
    decls.func(use_s, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[s_ty], output: unit, slots: &[] });
    decls.func(use_pair, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[pair_ty], output: unit, slots: &[] });
    decls.func(use_ref_u32, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_u32], output: unit, slots: &[P0] });
    decls.func(make_s, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: s_ty, slots: &[] });

    decls.func(f_two_phase, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[s_ty], output: unit, slots: &[] });
    decls.func(f_reborrow, FnHead { lifetimes: 2, late: &[], outlives: &[], inputs: &[mut_mut_s], output: mut_s, slots: &[P0, P1, P1] });
    decls.func(f_partial, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[pair_ty], output: unit, slots: &[] });
    decls.func(f_deref_mut, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[box_ty], output: unit, slots: &[] });
    decls.func(f_closure, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[s_ty], output: unit, slots: &[] });
    decls.func(f_uninit, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[bool_t], output: unit, slots: &[] });

    let facts = AdvFacts {
        s_adt: Some(s_k),
        pair_adt: Some(pair_k),
        deref_mut_adt: Some(box_k),
        ..Default::default()
    };

    // 1. Two-phase borrow aliasing conflict: `v.push(take_mut_s(&mut v))` -> rejected!
    {
        let mut b = Bb::new();
        let v = b.param_mut("v");
        let v1 = b.local(v);
        let v2 = b.local(v);
        let mv2 = b.borrow(Mutbl::Mut, v2);
        let fn_t = b.path(&["take_mut_s"]);
        let arg = b.call(fn_t, &[mv2]);
        let call = b.method(v1, "push", &[arg]);
        let fs = crate::must_ok(findings(&fx, &b, f_two_phase, call, &facts, &decls, Plant::None), "lowered");
        assert!(
            !fs.is_empty(),
            "two-phase borrow aliasing `v.push(take_mut_s(&mut v))` MUST be rejected, got {fs:?}"
        );
    }

    // 2. Reborrow outliving parent borrow: `fn bad<'a, 'b>(r: &'a mut &'b mut S) -> &'a mut S { &mut **r }` -> UnprovenOutlives!
    {
        let mut b = Bb::new();
        let r = b.param("r");
        let lr = b.local(r);
        let d1 = b.deref_expr(lr);
        let d2 = b.deref_expr(d1);
        let rb = b.borrow(Mutbl::Mut, d2);
        let fs = crate::must_ok(findings(&fx, &b, f_reborrow, rb, &facts, &decls, Plant::None), "lowered");
        assert!(
            has_unproven_outlives(&fs),
            "reborrow `&mut **r` outliving parent `'b` MUST fail with UnprovenOutlives, got {fs:?}"
        );
    }

    // 3. Partial move + use-after-move of whole struct: `use_s(p.a); use_pair(p);` -> UseOfMoved!
    {
        let mut b = Bb::new();
        let p = b.param("p");
        let p1 = b.local(p);
        let pa = b.field_expr(p1, "a");
        let f1 = b.path(&["use_s"]);
        let c1 = b.call(f1, &[pa]);
        let s1 = b.semi(c1);
        let p2 = b.local(p);
        let f2 = b.path(&["use_pair"]);
        let c2 = b.call(f2, &[p2]);
        let s2 = b.semi(c2);
        let root = b.block(&[s1, s2], None);
        let fs = crate::must_ok(findings(&fx, &b, f_partial, root, &facts, &decls, Plant::None), "lowered");
        assert!(
            !fs.is_empty(),
            "partial move `use_s(p.a); use_pair(p);` MUST be rejected, got {fs:?}"
        );
    }

    // 4. Mutable borrow through `DerefMut` while shared ref active -> rejected!
    {
        let mut b = Bb::new();
        let bx = b.param_mut("bx");
        let bx1 = b.local(bx);
        let d1 = b.deref_expr(bx1);
        let r_init = b.borrow(Mutbl::Not, d1);
        let r = b.bind("r");
        let s1 = b.let_(r, None, r_init);
        let bx2 = b.local(bx);
        let d2 = b.deref_expr(bx2);
        let m_bx = b.borrow(Mutbl::Mut, d2);
        let f_mut = b.path(&["use_mut_s"]);
        let c_mut = b.call(f_mut, &[m_bx]);
        let s2 = b.semi(c_mut);
        let lr = b.local(r);
        let f_ref = b.path(&["use_ref_s"]);
        let c_ref = b.call(f_ref, &[lr]);
        let s3 = b.semi(c_ref);
        let root = b.block(&[s1, s2, s3], None);
        let fs = crate::must_ok(findings(&fx, &b, f_deref_mut, root, &facts, &decls, Plant::None), "lowered");
        assert!(
            !fs.is_empty(),
            "DerefMut while shared ref `&*bx` is live MUST be rejected, got {fs:?}"
        );
    }

    // 5. Closure capturing `&mut s.a` while outer reads `&s.a` -> rejected!
    {
        let mut b = Bb::new();
        let s = b.param_mut("s");
        let s_in = b.local(s);
        let sa_in = b.field_expr(s_in, "a");
        let one = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let asgn = b.assign_expr(sa_in, one);
        let cl = b.closure(&[], asgn);
        let c_pat = b.bind_mut("c");
        let s1 = b.let_(c_pat, None, cl);

        let s_out = b.local(s);
        let sa_out = b.field_expr(s_out, "a");
        let r_sa = b.borrow(Mutbl::Not, sa_out);
        let f_u = b.path(&["use_ref_u32"]);
        let c_u = b.call(f_u, &[r_sa]);
        let s2 = b.semi(c_u);

        let lc = b.local(c_pat);
        let c_call = b.call(lc, &[]);
        let s3 = b.semi(c_call);
        let root = b.block(&[s1, s2, s3], None);
        let fs = crate::must_ok(findings(&fx, &b, f_closure, root, &facts, &decls, Plant::None), "lowered");
        assert!(
            !fs.is_empty(),
            "closure holding `&mut s.a` while outer uses `&s.a` MUST be rejected, got {fs:?}"
        );
    }

    // 6. Reading uninitialized local across branch merge -> rejected!
    {
        let mut b = Bb::new();
        let cond = b.param("cond");
        let s_ty_b = b.ty(PNode::Adt(s_k, List::EMPTY));
        let x = b.bind_mut("x");
        let s1 = b.let_uninit(x, Some(s_ty_b));
        let ce = b.local(cond);
        let lx1 = b.local(x);
        let ms = b.path(&["make_s"]);
        let call_m = b.call(ms, &[]);
        let asgn = b.assign_expr(lx1, call_m);
        let st_a = b.semi(asgn);
        let then_b = b.block(&[st_a], None);
        let if_e = b.if_(ce, then_b, None);
        let s2 = b.semi(if_e);
        let lx2 = b.local(x);
        let us = b.path(&["use_s"]);
        let call_u = b.call(us, &[lx2]);
        let s3 = b.semi(call_u);
        let root = b.block(&[s1, s2, s3], None);
        let fs = crate::must_ok(findings(&fx, &b, f_uninit, root, &facts, &decls, Plant::None), "lowered");
        assert!(
            !fs.is_empty(),
            "reading possibly-uninitialized local `x` after branch merge MUST be rejected, got {fs:?}"
        );
    }
}

// =================================================================================================
// 3. `#[blaze::linear]` Soundness (break, overwrite, generic sink, forget, Fn closure)
// =================================================================================================

#[test]
fn adversarial_linear_drops_overwrites_generic_sink_forget_and_fn_closure_rejected() {
    let mut fx = Fx::new();
    let copy_tr = fx.tr("Copy", 1, vec::Vec::new(), &[]);
    fx.lang(LangItem::Copy, copy_tr);
    let bool_t = fx.ty(PNode::Bool);
    let unit = fx.unit();
    fx.imp("impl Copy for bool", 0, bool_t, Some((copy_tr, &[])), &[], vec::Vec::new());

    let tok_k = fx.strukt("LinTok", 0, &[]);
    let tok_t = fx.adt(tok_k, &[]);
    let holder = fx.strukt("BorrowedHolder", 0, &[("a", bool_t), ("b", tok_t)]);
    let holder_ty = fx.adt(holder, &[]);
    let borrowed = fx.r(Mutbl::Mut, holder_ty);
    let f_borrowed = fx.func("lin_borrowed", 0, &[borrowed, tok_t], unit, vec::Vec::new());
    let p0 = fx.param(0);

    let f_make = fx.func("make_tok", 0, &[], tok_t, vec::Vec::new());
    let f_consume = fx.func("consume_tok", 0, &[tok_t], unit, vec::Vec::new());
    let f_forget = fx.func("forget_tok", 0, &[tok_t], unit, vec::Vec::new());
    let f_sink = fx.func("generic_sink", 1, &[p0], unit, vec::Vec::new());

    let f_break = fx.func("lin_break", 0, &[bool_t], unit, vec::Vec::new());
    let f_overwrite = fx.func("lin_overwrite", 0, &[], unit, vec::Vec::new());
    let f_call_sink = fx.func("lin_generic_sink", 0, &[tok_t], unit, vec::Vec::new());
    let f_call_forget = fx.func("lin_forget", 0, &[tok_t], unit, vec::Vec::new());
    let f_fn_closure = fx.func("lin_fn_closure", 0, &[tok_t], unit, vec::Vec::new());
    fx.finish();

    let mut decls = Decls::new();
    decls.adt(tok_k, 0);
    decls.adt(holder, 0);
    decls.field(holder, 0, 0, bool_t, &[]);
    decls.field(holder, 0, 1, tok_t, &[]);
    decls.func(f_borrowed, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[borrowed, tok_t], output: unit, slots: &[P0] });
    decls.func(f_make, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: tok_t, slots: &[] });
    decls.func(f_consume, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tok_t], output: unit, slots: &[] });
    decls.func(f_forget, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tok_t], output: unit, slots: &[] });
    decls.func(f_sink, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[p0], output: unit, slots: &[] });
    decls.func(f_break, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[bool_t], output: unit, slots: &[] });
    decls.func(f_overwrite, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] });
    decls.func(f_call_sink, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tok_t], output: unit, slots: &[] });
    decls.func(f_call_forget, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tok_t], output: unit, slots: &[] });
    decls.func(f_fn_closure, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tok_t], output: unit, slots: &[] });

    let facts = AdvFacts { s_adt: Some(holder), ..Default::default() };

    struct LinF {
        tok_k: ItemKey,
        f_forget: ItemKey,
        f_sink: ItemKey,
        mark: Mark,
    }
    impl LinearFacts for LinF {
        fn adt(&self, adt: ItemKey) -> Option<LinearAdt> {
            if adt == self.tok_k {
                Some(LinearAdt {
                    mark: self.mark,
                    drop_boundary: false,
                    holds: Holds::default(),
                    is_enum: false,
                    variants: 1,
                    boxed: false,
                    holder: false,
                })
            } else {
                None
            }
        }
        fn field(&self, _: ItemKey, _: u32, _: u32) -> Option<Holds> {
            None
        }
        fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> {
            Some(0)
        }
        fn callee(&self, callee: ItemKey) -> LinCallee {
            if callee == self.f_forget {
                LinCallee::Forgets
            } else if callee == self.f_sink {
                LinCallee::Generic { unmarked_input_params: 1 }
            } else {
                LinCallee::Plain
            }
        }
        fn owner_consumes(&self) -> bool {
            false
        }
    }
    let run_marked = |owner: ItemKey, b: &Bb, root: ExprId, mark: Mark| -> vec::Vec<LinearKind> {
        let lin = LinF { tok_k, f_forget, f_sink, mark };
        let alloc = blaze_own::testing::heap().alloc();
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let with = WithRegions { base: &facts, regions: &regions };
        match crate::must_ok(check_linear(&view, &ck, &with, &lin, None, alloc), "check_linear") {
            LinearOutcome::Checked(fs) => {
                assert!(fs.iter().all(|f| f.must_handle == (mark == Mark::MustHandle)));
                fs.iter().map(|f| f.kind).collect()
            }
            LinearOutcome::NoLinear => panic!("expected linear check to run"),
        }
    };
    let run_lin = |owner, b: &Bb, root| run_marked(owner, b, root, Mark::Linear);

    // LinF deliberately lacks the summary of BorrowedHolder. Reading
    // through its reference needs none, but overwriting its token must
    // still check that field's obligation.
    for overwrite in [false, true] {
        let mut b = Bb::new();
        let receiver = b.param("receiver");
        let tok = b.param("tok");
        let base = b.local(receiver);
        let flag = b.field_expr(base, "a");
        let read = b.semi(flag);
        let value = b.local(tok);
        let end = if overwrite {
            let base = b.local(receiver);
            let field = b.field_expr(base, "b");
            b.assign_expr(field, value)
        } else {
            let sink = b.path(&["consume_tok"]);
            b.call(sink, &[value])
        };
        let root = b.block(&[read], Some(end));
        let findings = run_lin(f_borrowed, &b, root);
        if overwrite {
            assert!(findings.contains(&LinearKind::BehindRef), "{findings:?}");
        } else {
            assert!(findings.is_empty(), "{findings:?}");
        }
    }

    // Like run_own, many scalar locals and branches surround a few
    // obligations. At least 2049 locals x 4098 blocks x 2 bytes used to
    // exceed the 16 MiB bound before the first transfer. The token crosses
    // all the joins inside an aggregate and leaves through a projection.
    for (mark, consume, count) in [
        (Mark::Linear, true, 2049),
        (Mark::Linear, false, 2049),
        (Mark::MustHandle, true, 2),
        (Mark::MustHandle, false, 2),
    ] {
        let mut b = Bb::new();
        let cond = b.param("cond");
        let pair = b.bind("pair");
        let make = b.path(&["make_tok"]);
        let token = b.call(make, &[]);
        let flag = b.bool();
        let tuple = b.tuple(&[token, flag]);
        let mut stmts = vec::Vec::new();
        stmts.push(b.let_(pair, None, tuple));
        for _ in 0..count {
            let scratch = b.bind("scratch");
            let value = b.local(cond);
            stmts.push(b.let_(scratch, None, value));
            let test = b.local(scratch);
            let then = b.block(&[], None);
            let branch = b.if_(test, then, None);
            stmts.push(b.semi(branch));
        }
        let base = b.local(pair);
        let first = b.field_expr(base, "0");
        b.exprs[first.ix()] = blaze_typeck::Expr::TupleField { base, index: 0 };
        let sink = b.path(&["consume_tok"]);
        let call = b.call(sink, &[first]);
        let end = if consume {
            call
        } else {
            let test = b.local(cond);
            let then = b.block(&[], Some(call));
            b.if_(test, then, None)
        };
        let root = b.block(&stmts, Some(end));
        let findings = run_marked(f_break, &b, root, mark);
        if consume {
            assert!(findings.is_empty(), "consumed projection: {findings:?}");
        } else {
            assert!(findings.contains(&LinearKind::Dropped), "projection lost on one edge: {findings:?}");
        }
    }

    // 1. Dropping `#[blaze::linear]` on `break` out of a loop -> LinearKind::Dropped!
    {
        let mut b = Bb::new();
        let cond = b.param("cond");
        let tok = b.bind("tok");
        let mk = b.path(&["make_tok"]);
        let call_m = b.call(mk, &[]);
        let s_tok = b.let_(tok, None, call_m);

        let ce = b.local(cond);
        let brk = b.break_(ExprId(0));
        let s_brk = b.semi(brk);
        let then_b = b.block(&[s_brk], None);
        let if_e = b.if_(ce, then_b, None);
        let s_if = b.semi(if_e);

        let lt = b.local(tok);
        let cons = b.path(&["consume_tok"]);
        let c_cons = b.call(cons, &[lt]);
        let s_cons = b.semi(c_cons);
        let brk2 = b.break_(ExprId(0));
        let s_brk2 = b.semi(brk2);
        let lbody = b.block(&[s_tok, s_if, s_cons, s_brk2], None);
        let lp = b.loop_(lbody);
        b.patch_break_target(brk, lp);
        b.patch_break_target(brk2, lp);

        let ks = run_lin(f_break, &b, lp);
        assert!(
            ks.contains(&LinearKind::Dropped),
            "dropping linear value on `break` MUST report LinearKind::Dropped, got {ks:?}"
        );
    }

    // 2. Overwriting a live `#[blaze::linear]` local without `DropWith` -> LinearKind::Overwritten!
    {
        let mut b = Bb::new();
        let tok = b.bind_mut("tok");
        let mk1 = b.path(&["make_tok"]);
        let c1 = b.call(mk1, &[]);
        let s1 = b.let_(tok, None, c1);
        let lt1 = b.local(tok);
        let mk2 = b.path(&["make_tok"]);
        let c2 = b.call(mk2, &[]);
        let asgn = b.assign_expr(lt1, c2);
        let s2 = b.semi(asgn);
        let lt2 = b.local(tok);
        let cons = b.path(&["consume_tok"]);
        let c3 = b.call(cons, &[lt2]);
        let s3 = b.semi(c3);
        let root = b.block(&[s1, s2, s3], None);
        let ks = run_lin(f_overwrite, &b, root);
        assert!(
            ks.contains(&LinearKind::Overwritten),
            "overwriting live linear local MUST report LinearKind::Overwritten, got {ks:?}"
        );
    }

    // 3. Passing `#[blaze::linear]` to unmarked generic sink `generic_sink<T>(x: T)` -> LinearKind::GenericSink!
    {
        let mut b = Bb::new();
        let tok = b.param("tok");
        let lt = b.local(tok);
        let sink = b.path(&["generic_sink"]);
        let call = b.call(sink, &[lt]);
        let ks = run_lin(f_call_sink, &b, call);
        assert!(
            ks.contains(&LinearKind::GenericSink),
            "passing linear value to generic sink MUST report LinearKind::GenericSink, got {ks:?}"
        );
    }

    // 4. Passing `#[blaze::linear]` to `mem::forget` -> LinearKind::Forgotten!
    {
        let mut b = Bb::new();
        let tok = b.param("tok");
        let lt = b.local(tok);
        let fgt = b.path(&["forget_tok"]);
        let call = b.call(fgt, &[lt]);
        let ks = run_lin(f_call_forget, &b, call);
        assert!(
            ks.contains(&LinearKind::Forgotten),
            "forgetting linear value MUST report LinearKind::Forgotten, got {ks:?}"
        );
    }

    // 5. Capturing `#[blaze::linear]` by value into an `Fn` closure -> HeldByFnClosure / Dropped!
    {
        let mut b = Bb::new();
        let tok = b.param("tok");
        let lt = b.local(tok);
        let r_tok = b.borrow(Mutbl::Not, lt);
        let s_r = b.semi(r_tok);
        let body = b.block(&[s_r], None);
        let cl = b.move_closure(&[], body);
        let s_cl = b.semi(cl);
        let root = b.block(&[s_cl], None);
        let ks = run_lin(f_fn_closure, &b, root);
        assert!(
            ks.contains(&LinearKind::HeldByFnClosure) || ks.contains(&LinearKind::Dropped),
            "capturing linear value by value into Fn closure MUST be rejected, got {ks:?}"
        );
    }
}

#[test]
fn linear_drop_with_requires_the_capability_at_exit_and_generic_calls() {
    use blaze_typeck::drop_with::{BindingForm, BorrowState};
    use blaze_typeck::{PTys, UsingParam};
    use crate::lower::linear::DropWithCandidate;

    // Supply the head facts normally read by front2. The flow computes every candidate.
    struct Heads<'a> {
        using_params: &'a [UsingParam],
        cap: ItemKey,
        alloc: ItemKey,
        direct_allocators: [ItemKey; 2],
        provider: ItemKey,
        guard: ItemKey,
        guarded: ItemKey,
        option: ItemKey,
        wrapper: ItemKey,
        sink: ItemKey,
        borrow_sink: ItemKey,
        replace_sink: ItemKey,
    }
    impl LinearFacts for Heads<'_> {
        fn owner_using_params(&self) -> &[UsingParam] {
            self.using_params
        }
        fn adt(&self, k: ItemKey) -> Option<LinearAdt> {
            let option = k == self.option;
            let marked = k == self.cap || k == self.guard;
            let wrapper = k == self.wrapper || k == self.guarded;
            if !marked && !option && !wrapper && k != self.alloc && !self.direct_allocators.contains(&k) && k != self.provider {
                return None;
            }
            let mark = if marked { Mark::Linear } else { Mark::None };
            let drop_boundary = LinearAdt::drop_boundary(mark, k == self.guard || k == self.guarded, k == self.cap);
            Some(LinearAdt {
                mark,
                drop_boundary,
                holds: if (option || wrapper) && !drop_boundary {
                    Holds { fixed: 0, args: 1, args_m: u64::from(option) }
                } else {
                    Holds::default()
                },
                is_enum: option,
                variants: if option { 2 } else { 1 },
                boxed: false,
                holder: false,
            })
        }
        fn field(&self, k: ItemKey, variant: u32, field: u32) -> Option<Holds> {
            (field < self.field_count(k, variant)?).then_some(self.adt(k)?.holds)
        }
        fn field_count(&self, k: ItemKey, variant: u32) -> Option<u32> {
            Some(u32::from((k == self.option && variant == 1) || ((k == self.wrapper || k == self.guarded) && variant == 0)))
        }
        fn callee(&self, k: ItemKey) -> LinCallee {
            if k == self.sink || k == self.borrow_sink || k == self.replace_sink {
                LinCallee::Generic { unmarked_input_params: 1 }
            } else {
                LinCallee::Plain
            }
        }
        fn owner_consumes(&self) -> bool {
            false
        }
        fn may_have_drop_with(&self, tys: PTys<'_>, ty: PTy) -> bool {
            if let Ok(PNode::Tuple(list)) = tys.node(ty) {
                let Ok([id, text]) = tys.list(list) else { return false };
                return matches!(tys.node(*id), Ok(PNode::Uint(UintTy::U32)))
                    && matches!(tys.node(*text), Ok(PNode::Adt(k, _)) if k == self.cap);
            }
            let Ok(PNode::Adt(k, args)) = tys.node(ty) else { return false };
            if k == self.option || k == self.wrapper {
                let Ok([inner]) = tys.list(args) else { return false };
                return matches!(tys.node(*inner), Ok(PNode::Adt(key, _)) if key == self.cap);
            }
            k == self.cap
        }
        fn resolve_drop_with(
            &self, tys: PTys<'_>, ty: PTy, candidates: &[DropWithCandidate],
        ) -> Option<Result<(), LinearKind>> {
            if !self.may_have_drop_with(tys, ty) {
                return None;
            }
            for tier in DropWithCandidate::tiers(candidates) {
                let mut bindings = tier.iter().filter(|c| {
                    c.form == BindingForm::Owned
                        && matches!(tys.node(c.base_ty), Ok(PNode::Adt(k, _)) if k == self.alloc || self.direct_allocators.contains(&k))
                });
                let Some(binding) = bindings.next() else { continue };
                return Some(if bindings.next().is_some() {
                    Err(LinearKind::DropWithAmbiguous)
                } else if !binding.initialized {
                    Err(LinearKind::DropWithUninitialized)
                } else if binding.borrow == BorrowState::MutablyBorrowed {
                    Err(LinearKind::DropWithBlockedByBorrow)
                } else {
                    Ok(())
                });
            }
            Some(Err(LinearKind::DropWithMissing))
        }
    }

    let mut fx = Fx::new();
    let copy = fx.tr("Copy", 1, [].into(), &[]);
    fx.lang(LangItem::Copy, copy);
    let unit = fx.unit();
    let t = fx.param(0);
    let alloc = fx.strukt("Alloc", 0, &[]);
    let alloc_ty = fx.adt(alloc, &[]);
    let alloc_ref = fx.r(Mutbl::Mut, alloc_ty);
    let bump = fx.strukt("Bump", 0, &[]);
    let bump_ty = fx.adt(bump, &[]);
    let make_bump = fx.func("make_bump", 0, &[], bump_ty, [].into());
    let arena = fx.strukt("Arena", 0, &[]);
    let arena_ty = fx.adt(arena, &[]);
    let make_arena = fx.func("make_arena", 0, &[], arena_ty, [].into());
    fx.imp("impl Copy for Alloc", 0, alloc_ty, Some((copy, &[])), &[], [].into());
    // This provider needs a proven Provide conversion to supply Alloc.
    let provider = fx.strukt("Provider", 0, &[]);
    let provider_ty = fx.adt(provider, &[]);
    let provide = fx.tr("Provide", 2, [].into(), &[]);
    fx.lang(LangItem::Provide, provide);
    let context = fx.param(1);
    let receiver = fx.r(Mutbl::Not, t);
    fx.trait_fn(provide, "provide", true, &[receiver], context);
    let imp = fx.imp("impl Provide<Alloc> for Provider", 0, provider_ty, Some((provide, &[alloc_ty])), &[], [].into());
    let receiver = fx.r(Mutbl::Not, provider_ty);
    fx.impl_fn(imp, "provide", true, &[receiver], alloc_ty);
    let use_alloc = fx.func("use_alloc", 0, &[alloc_ty], unit, [].into());
    fx.set_using_params(use_alloc, &[UsingParam { name: Name::of("alloc"), param_index: 0, mutbl: Mutbl::Not }]);
    let cap = fx.strukt("CapVec", 0, &[]);
    let vec_ty = fx.adt(cap, &[]);
    // Synthetic explicitly marked guard. Ordinary Drop cannot erase its own mark
    // or take precedence over a directly implemented DropWith.
    assert!(!LinearAdt::drop_boundary(Mark::None, true, true));
    let guard = fx.strukt("MarkedGuard", 0, &[]);
    let guard_ty = fx.adt(guard, &[]);
    let mixed = fx.tuple(&[vec_ty, guard_ty]);
    let id = fx.ty(PNode::Uint(UintTy::U32));
    let row = fx.tuple(&[id, vec_ty]);
    let (option, _) = fx.enum_("Option", 1, &[("None", &[]), ("Some", &[t])]);
    let wrapped = fx.adt(option, &[vec_ty]);
    let wrapper = fx.tuple_strukt("Wrapper", 1, &[t]);
    let wrapper_ty = fx.adt(wrapper, &[t]);
    let plain_vec = fx.adt(wrapper, &[vec_ty]);
    let guarded = fx.tuple_strukt("Guarded", 1, &[t]);
    fx.use_path("Guarded", blaze_typeck::Def::Ctor { adt: guarded, variant: 0, kind: blaze_typeck::CtorKind::Tuple });
    let guarded_vec = fx.adt(guarded, &[vec_ty]);
    let guarded_option = fx.adt(option, &[guarded_vec]);
    let guarded_row = fx.tuple(&[guarded_vec, id]);
    let wrap = fx.func("wrap", 1, &[t], wrapper_ty, [].into());
    let sink = fx.func("sink", 1, &[t], unit, [].into());
    let nested = fx.func("nested", 0, &[alloc_ty], unit, [].into());
    let siblings = fx.func("siblings", 0, &[alloc_ty, alloc_ty], unit, [].into());
    let make_alloc = fx.func("make_alloc", 0, &[], alloc_ty, [].into());
    let make_provider = fx.func("make_provider", 0, &[], provider_ty, [].into());
    let make_cap = fx.func("make_cap", 0, &[], vec_ty, [].into());
    let make_guard = fx.func("make_guard", 0, &[], guard_ty, [].into());
    let mut_t = fx.r(Mutbl::Mut, t);
    let borrow_sink = fx.func("borrow_sink", 1, &[mut_t], unit, [].into());
    let replace_sink = fx.func("replace_sink", 1, &[mut_t, t], unit, [].into());
    let heads = Heads {
        using_params: &[], cap, alloc, direct_allocators: [bump, arena], provider,
        guard, guarded, option, wrapper, sink, borrow_sink, replace_sink,
    };
    let mut decls = Decls::new();
    for k in [alloc, bump, arena, provider, cap, guard, guarded, option, wrapper] {
        decls.adt(k, 0);
    }
    decls.field(wrapper, 0, 0, t, &[]);
    decls.field(guarded, 0, 0, t, &[]);
    decls.field(option, 1, 0, t, &[]);
    decls.func(wrap, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[t], output: wrapper_ty, slots: &[] });
    decls.func(sink, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[t], output: unit, slots: &[] });
    decls.func(borrow_sink, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[mut_t], output: unit, slots: &[P0] });
    decls.func(replace_sink, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[mut_t, t], output: unit, slots: &[P0] });
    decls.func(use_alloc, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[alloc_ty], output: unit, slots: &[] });
    decls.func(nested, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[alloc_ty], output: unit, slots: &[] });
    decls.func(siblings, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[alloc_ty, alloc_ty], output: unit, slots: &[] });
    for (maker, output) in [
        (make_cap, vec_ty), (make_guard, guard_ty), (make_alloc, alloc_ty),
        (make_provider, provider_ty), (make_bump, bump_ty), (make_arena, arena_ty),
    ] {
        decls.func(maker, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output, slots: &[] });
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Action {
        Exit, Return, Sink, BorrowSink, Capture, Convert, Ambiguous, Overwrite, WrappedCapture,
        UsingAndLocal, WithAndLocal, NestedWith, SiblingWith, SiblingDrop, InnerConvert,
        ConstructGuarded, ConstructAndSink, ReplaceField,
        LocalCopy, WithAlias, WithCopies, ChainedCopies, CopiesAndSibling, RefContext, SharedSpan,
    }
    use Action::{
        Ambiguous, BorrowSink, Capture, ChainedCopies, Convert, CopiesAndSibling, Exit, Overwrite, RefContext,
        ConstructAndSink, ConstructGuarded, InnerConvert, LocalCopy, NestedWith, ReplaceField, Return, SharedSpan,
        SiblingDrop, SiblingWith, Sink, UsingAndLocal, WithAlias, WithAndLocal, WithCopies, WrappedCapture,
    };
    let cases = [
        ("early_return", vec_ty, true, Return, None),
        ("capture", vec_ty, true, Capture, None),
        ("wrapped_capture", vec_ty, true, WrappedCapture, None),
        ("copied_context", vec_ty, true, WithAlias, None),
        ("incidental_copy", vec_ty, true, LocalCopy, None),
        ("two_copies", vec_ty, true, WithCopies, None),
        ("chained_copies", vec_ty, true, ChainedCopies, None),
        ("copies_and_sibling", vec_ty, true, CopiesAndSibling, None),
        ("using_and_incidental", vec_ty, true, UsingAndLocal, None),
        ("with_and_incidental", vec_ty, false, WithAndLocal, None),
        ("nested_with", vec_ty, true, NestedWith, None),
        // A generic call reports the failed transfer. Dropping in the same
        // lexical environment exposes the underlying resolution error.
        ("sibling_with", vec_ty, true, SiblingWith, Some(LinearKind::GenericSink)),
        ("sibling_drop", vec_ty, true, SiblingDrop, Some(LinearKind::DropWithAmbiguous)),
        ("inner_convert", vec_ty, true, InnerConvert, None),
        ("shared_call_span", vec_ty, false, SharedSpan, None),
        ("provide", vec_ty, true, Convert, None),
        ("ambiguous", vec_ty, true, Ambiguous, Some(LinearKind::DropWithAmbiguous)),
        ("overwrite", vec_ty, true, Overwrite, None),
        ("drop_vec", vec_ty, true, Exit, None),
        ("missing_alloc", vec_ty, false, Exit, Some(LinearKind::DropWithMissing)),
        ("ref_is_not_owned", vec_ty, true, RefContext, Some(LinearKind::DropWithMissing)),
        ("linear_with_drop", guard_ty, true, Exit, Some(LinearKind::Dropped)),
        ("guarded_vec", guarded_vec, false, Exit, None),
        ("guarded_sink", guarded_vec, false, Sink, None),
        ("construct_guarded", vec_ty, false, ConstructGuarded, None),
        ("construct_then_sink", vec_ty, false, ConstructAndSink, None),
        ("replace_guarded_field", guarded_vec, false, ReplaceField, Some(LinearKind::DropWithMissing)),
        ("replace_guarded_field_using", guarded_vec, true, ReplaceField, None),
        ("guarded_option", guarded_option, false, Exit, None),
        ("guarded_row", guarded_row, false, Sink, None),
        ("plain_vec", plain_vec, false, Exit, Some(LinearKind::DropWithMissing)),
        ("plain_vec_sink", plain_vec, false, Sink, Some(LinearKind::GenericSink)),
        ("missing_option", wrapped, false, Exit, Some(LinearKind::DropWithMissing)),
        ("drop_mixed", mixed, true, Exit, Some(LinearKind::Dropped)),
        ("drop_option", wrapped, true, Exit, None),
        ("pass_vec", vec_ty, true, Sink, None),
        ("push_row", row, true, Sink, None),
        ("borrow_row", row, true, BorrowSink, None),
        ("row_without_alloc", row, false, Sink, Some(LinearKind::GenericSink)),
        ("pass_option", wrapped, true, Sink, None),
        ("pass_without_alloc", wrapped, false, Sink, Some(LinearKind::GenericSink)),
        ("pass_guard", guard_ty, true, Sink, Some(LinearKind::GenericSink)),
        ("pass_mixed", mixed, true, Sink, Some(LinearKind::GenericSink)),
    ];
    let owners = cases.map(|(name, ty, using_alloc, action, _)| {
        let cap_ty = if action == Convert { provider_ty } else if action == RefContext { alloc_ref } else { alloc_ty };
        let params = [ty, if action == Overwrite { ty } else { cap_ty }, cap_ty];
        let n = if matches!(action, Ambiguous | Overwrite | CopiesAndSibling | InnerConvert) {
            3
        } else if using_alloc {
            2
        } else {
            1
        };
        let inputs = &params[..n];
        let owner = fx.func(name, 0, inputs, unit, [].into());
        if matches!(action, Ambiguous | InnerConvert) {
            fx.set_using_params(owner, &[
                UsingParam { name: Name::of("other"), param_index: 1, mutbl: Mutbl::Not },
                UsingParam { name: Name::of("alloc"), param_index: 2, mutbl: Mutbl::Not },
            ]);
        } else if using_alloc && !matches!(action, LocalCopy | WithAlias | WithCopies | ChainedCopies | CopiesAndSibling | RefContext) {
            fx.set_using_params(owner, &[UsingParam { name: Name::of("alloc"), param_index: crate::must_ok(u32::try_from(n - 1), "fixture index fits u32"), mutbl: Mutbl::Not }]);
        }
        if action == RefContext {
            decls.func(owner, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs, output: unit, slots: &[P0] });
        } else {
            decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs, output: unit, slots: &[] });
        }
        owner
    });
    fx.finish();
    for (owner, (name, ty, using_alloc, action, expected)) in owners.into_iter().zip(cases) {
        let heads = Heads { using_params: crate::must_some(fx.sig_of(owner), "owner signature").using_params, ..heads };
        let generic = if action == WrappedCapture || ty == plain_vec {
            wrapper
        } else if matches!(action, ConstructGuarded | ConstructAndSink) || ty == guarded_vec || ty == guarded_row {
            guarded
        } else {
            option
        };
        let facts = AdvFacts {
            copy_adts: [alloc].into(),
            drop_adts: [Some(guard), Some(guarded)],
            cell_adt: Some(generic),
            ..AdvFacts::default()
        };
        let mut b = Bb::new();
        let x = if matches!(action, Overwrite | BorrowSink | ReplaceField) { b.param_mut("x") } else { b.param("x") };
        let other = matches!(action, Ambiguous | Overwrite | CopiesAndSibling | InnerConvert)
            .then(|| b.param("other"));
        let aliases = matches!(action, LocalCopy | WithAlias | WithCopies | ChainedCopies | CopiesAndSibling);
        let context = using_alloc.then(|| b.param(if aliases { "handle" } else { "alloc" }));
        let mut shared_span = None;
        let root = match action {
            Exit | Ambiguous | RefContext => b.block(&[], None),
            UsingAndLocal | WithAndLocal => {
                let [bump, arena, provider] = ["make_bump", "make_arena", "make_provider"].map(|name| {
                    let maker = b.path(&[name]);
                    let init = b.call(maker, &[]);
                    let scratch = b.bind(name);
                    b.let_(scratch, None, init)
                });
                let arg = b.local(x);
                let sink = b.path(&["sink"]);
                let call = b.call(sink, &[arg]);
                if action == WithAndLocal {
                    let maker = b.path(&["make_alloc"]);
                    let init = b.call(maker, &[]);
                    let alloc = b.bind("alloc");
                    let binding = b.let_(alloc, None, init);
                    b.mark_with(binding);
                    b.block(&[bump, arena, provider, binding], Some(call))
                } else {
                    b.block(&[bump, arena, provider], Some(call))
                }
            }
            Return => b.ret(None),
            SharedSpan => {
                // The allocator is available at sink(x), but not at make_alloc().
                let f = b.path(&["make_alloc"]);
                let init = b.call(f, &[]);
                let local = b.bind("alloc");
                let binding = b.let_(local, None, init);
                let arg = b.local(x);
                let f = b.path(&["sink"]);
                let call = b.call(f, &[arg]);
                shared_span = Some((init, call));
                b.block(&[binding], Some(call))
            }
            Sink => {
                let arg = b.local(x);
                let f = b.path(&["sink"]);
                b.call(f, &[arg])
            }
            ReplaceField => {
                // Replacing a field bypasses the enclosing destructor for the old value.
                let base = b.local(x);
                let field = b.field_expr(base, "0");
                b.exprs[field.ix()] = blaze_typeck::Expr::TupleField { base, index: 0 };
                let maker = b.path(&["make_cap"]);
                let value = b.call(maker, &[]);
                b.assign_expr(field, value)
            }
            ConstructGuarded | ConstructAndSink => {
                // Force the flow to transfer a live linear operand into the wrapper.
                let value = b.local(x);
                let ctor = b.path(&["Guarded"]);
                let guarded = b.call(ctor, &[value]);
                if action == ConstructAndSink {
                    let sink = b.path(&["sink"]);
                    b.call(sink, &[guarded])
                } else {
                    let stmt = b.semi(guarded);
                    b.block(&[stmt], None)
                }
            }
            BorrowSink => {
                let arg = b.local(x);
                let arg = b.borrow(Mutbl::Mut, arg);
                let f = b.path(&["borrow_sink"]);
                b.call(f, &[arg])
            }
            LocalCopy | WithAlias | WithCopies | ChainedCopies | CopiesAndSibling => {
                let alias = b.bind("alloc");
                let init = b.local(crate::must_some(context, "handle argument"));
                let binding = b.let_(alias, None, init);
                if action != LocalCopy {
                    b.mark_with(binding);
                }
                let arg = b.local(x);
                let f = b.path(&["sink"]);
                let call = b.call(f, &[arg]);
                let tail = if matches!(action, LocalCopy | WithAlias) {
                    call
                } else {
                    // Exercise both a chain and two copies of the original handle.
                    let inner = b.bind("alloc");
                    let init = b.local(if action == ChainedCopies { alias } else { crate::must_some(context, "handle argument") });
                    let second = b.let_(inner, None, init);
                    b.mark_with(second);
                    b.block(&[second], Some(call))
                };
                b.block(&[binding], Some(tail))
            }
            Convert => {
                let f = b.path(&["use_alloc"]);
                b.call(f, &[])
            }
            NestedWith | SiblingWith | SiblingDrop | InnerConvert => {
                // Distinct providers. The inner conversion must beat both outer direct
                // candidates or the generic sink is ambiguous.
                let maker = b.path(&[if action == InnerConvert { "make_provider" } else { "make_alloc" }]);
                let init = b.call(maker, &[]);
                let inner = b.bind("alloc");
                let binding = b.let_(inner, None, init);
                b.mark_with(binding);
                let arg = b.local(x);
                let call = if action == SiblingDrop {
                    None
                } else {
                    let sink = b.path(&["sink"]);
                    Some(b.call(sink, &[arg]))
                };
                if action == InnerConvert {
                    let f = b.path(&["use_alloc"]);
                    let use_cap = b.call(f, &[]);
                    let proof = b.semi(use_cap);
                    b.block(&[binding, proof], call)
                } else {
                    let maker = b.path(&["make_alloc"]);
                    let init = b.call(maker, &[]);
                    let outer = b.bind(if action == NestedWith { "alloc" } else { "other" });
                    let first = b.let_(outer, None, init);
                    b.mark_with(first);
                    if action == SiblingDrop {
                        let value = b.bind("value");
                        let last = b.let_(value, None, arg);
                        b.block(&[first, binding, last], None)
                    } else if action == SiblingWith {
                        b.block(&[first, binding], call)
                    } else {
                        let block = b.block(&[binding], call);
                        b.block(&[first], Some(block))
                    }
                }
            }
            Capture | WrappedCapture => {
                let arg = b.local(x);
                let borrow = b.borrow(Mutbl::Not, arg);
                let stmt = b.semi(borrow);
                let body = b.block(&[stmt], None);
                let closure = b.move_closure(&[], body);
                if action == WrappedCapture {
                    let f = b.path(&["wrap"]);
                    let arg = b.call(f, &[closure]);
                    let f = b.path(&["sink"]);
                    b.call(f, &[arg])
                } else {
                    let stmt = b.semi(closure);
                    b.block(&[stmt], None)
                }
            }
            Overwrite => {
                let lhs = b.local(x);
                let rhs = b.local(crate::must_some(other, "second CapVec"));
                b.assign_expr(lhs, rhs)
            }
        };
        let heap = blaze_own::testing::heap().alloc();
        let mut view = b.view(owner, root);
        let mut ranges = fixture_copy(&[]);
        if let Some((init, call)) = shared_span {
            with alloc = heap { ranges.extend_from_slice(view.expr_ranges); }
            ranges[init.ix()] = view.expr_ranges[call.ix()];
            view.expr_ranges = ranges.as_slice();
        }
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let with = WithRegions { base: &facts, regions: &regions };
        let outcome = crate::must_ok(check_linear(&view, &ck, &with, &heads, None, heap), "check_linear");
        if action != ReplaceField && (ty == guarded_vec || ty == guarded_option || ty == guarded_row) {
            assert!(matches!(outcome, LinearOutcome::NoLinear), "{name} inherited its guarded field");
        } else {
            let LinearOutcome::Checked(fs) = outcome else { panic!("{name} skipped linear checking") };
            assert!(fs.iter().map(|f| f.kind).eq(expected), "{name}: expected {expected:?}, got {fs:?}");
        }
    }

    // The borrowed place is pinned to its region even though the temporary
    // holding &mut CapVec has no region annotation of its own.
    // With two inputs, a pin on either one must not discharge the other.
    for (pin_x, replacement) in [(true, None), (true, Some(true)), (false, Some(true)), (true, Some(false))] {
        let mut b = Bb::new();
        let _sibling = b.param("sibling");
        let region = b.bind("storage");
        let f = b.path(&["make_alloc"]);
        let init = b.call(f, &[]);
        let storage = b.let_(region, None, init);
        b.mark_region(storage);
        let x = b.bind_mut("x");
        if pin_x {
            b.pat_in_region(x, "storage");
        }
        let f = b.path(&["make_cap"]);
        let init = b.call(f, &[]);
        let binding = b.let_(x, None, init);
        let arg = b.local(x);
        let arg = b.borrow(Mutbl::Mut, arg);
        let root = if let Some(pin_w) = replacement {
            let w = b.bind("w");
            if pin_w {
                b.pat_in_region(w, "storage");
            }
            let f = b.path(&["make_cap"]);
            let init = b.call(f, &[]);
            let other = b.let_(w, None, init);
            let value = b.local(w);
            let f = b.path(&["replace_sink"]);
            let call = b.call(f, &[arg, value]);
            let stmt = b.semi(call);
            b.block(&[storage, binding, other, stmt], None)
        } else {
            let f = b.path(&["borrow_sink"]);
            let call = b.call(f, &[arg]);
            let stmt = b.semi(call);
            b.block(&[storage, binding, stmt], None)
        };
        let view = b.view(nested, root);
        let mut ck = checked(&fx, &view);
        assert_eq!(ck.local_region_owner_of(x), pin_x.then_some(region));
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let facts = AdvFacts { copy_adts: [alloc].into(), ..AdvFacts::default() };
        let with = WithRegions { base: &facts, regions: &regions };
        let heap = blaze_own::testing::heap().alloc();
        let LinearOutcome::Checked(fs) = crate::must_ok(check_linear(&view, &ck, &with, &heads, None, heap), "region flow") else {
            panic!("skipped region flow");
        };
        if pin_x && replacement != Some(false) {
            assert!(fs.is_empty(), "pinned generic borrow: {replacement:?} {fs:?}");
        } else {
            assert!(fs.iter().any(|f| f.kind == LinearKind::GenericSink), "pin_x={pin_x} replacement={replacement:?}: {fs:?}");
        }
    }

    // The owner always has an Alloc. Only an actual capture can supply it in the closure.
    #[derive(Clone, Copy, Debug)]
    enum Captures { Neither, One, Both, AliasFirst }
    use Captures::{AliasFirst, Both, Neither, One};
    for (maker, captures, pass, expected) in [
        ("make_cap", One, false, None),
        ("make_cap", One, true, None),
        ("make_cap", Neither, false, Some(LinearKind::DropWithMissing)),
        ("make_cap", Neither, true, Some(LinearKind::GenericSink)),
        ("make_cap", Both, false, Some(LinearKind::DropWithAmbiguous)),
        ("make_cap", Both, true, Some(LinearKind::GenericSink)),
        ("make_cap", AliasFirst, true, None),
        ("make_guard", One, false, Some(LinearKind::Dropped)),
        ("make_guard", One, true, Some(LinearKind::GenericSink)),
    ] {
        let mut b = Bb::new();
        let left = b.param("left");
        let right = b.param("right");
        let siblings_by_pat = [left, right];
        let alias_first;
        let (binding, handles) = match captures {
            Neither => (None, &siblings_by_pat[..0]),
            One => (None, &siblings_by_pat[..1]),
            Both => (None, &siblings_by_pat[..]),
            AliasFirst => {
                // Capture order reverses the two bindings' declaration order.
                let alias = b.bind("alloc");
                let init = b.local(left);
                let stmt = b.let_(alias, None, init);
                b.mark_with(stmt);
                alias_first = [alias, left];
                (Some(stmt), &alias_first[..])
            }
        };
        let heap = blaze_own::testing::heap().alloc();
        let mut statements = fixture_copy(&[]);
        for &handle in handles {
            let local = b.local(handle);
            let reference = b.borrow(Mutbl::Not, local);
            with alloc = heap { statements.push(b.semi(reference)); }
        }
        let f = b.path(&[maker]);
        let value = b.call(f, &[]);
        let end = if pass {
            let sink = b.path(&["sink"]);
            b.call(sink, &[value])
        } else {
            value
        };
        with alloc = heap { statements.push(b.semi(end)); }
        let body = b.block(statements.as_slice(), None);
        let closure = b.closure(&[], body);
        let stmt = b.semi(closure);
        let root = match binding {
            Some(first) => b.block(&[first, stmt], None),
            None => b.block(&[stmt], None),
        };
        let mut view = b.view(siblings, root);
        // Bb gives expressions disjoint one-byte ranges. The nested-flow gate checks containment.
        let mut ranges = fixture_copy(view.expr_ranges);
        ranges[closure.ix()].start = 0;
        view.expr_ranges = ranges.as_slice();
        let mut ck = checked(&fx, &view);
        assert!(ck.env_fields_by::<blaze_typeck::Places>(closure).map(|field| field.base).eq(handles.iter().copied()));
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let facts = AdvFacts { copy_adts: [alloc].into(), ..AdvFacts::default() };
        let with = WithRegions { base: &facts, regions: &regions };
        let LinearOutcome::Checked(fs) = crate::must_ok(check_linear(&view, &ck, &with, &heads, None, heap), "closure flow") else {
            panic!("skipped linear closure body");
        };
        assert!(fs.iter().map(|f| f.kind).eq(expected), "{maker} captures={captures:?} pass={pass}: expected {expected:?}, got {fs:?}");
    }
}

#[test]
fn linear_union_and_linear_type_param_drops_are_caught() {
    let mut fx = Fx::new();
    let unit = fx.unit();
    let u32_t = fx.u32();
    let tok_k = fx.strukt("LinTok", 0, &[]);
    let tok_t = fx.adt(tok_k, &[]);
    let union_list = fx.list(&[tok_t, u32_t]);
    let union_t = fx.ty(PNode::Union(union_list));
    let p0 = fx.param(0);

    let f_drop_param = fx.func("drop_linear_param", 1, &[p0], unit, vec::Vec::new());
    let f_drop_union = fx.func("drop_linear_union", 0, &[union_t], unit, vec::Vec::new());
    fx.finish();

    let mut decls = Decls::new();
    decls.adt(tok_k, 0);
    decls.func(f_drop_param, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[p0], output: unit, slots: &[] });
    decls.func(f_drop_union, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[union_t], output: unit, slots: &[] });

    let facts = AdvFacts::default();

    struct ParamUnionLinF {
        tok_k: ItemKey,
        linear_params: u64,
    }
    impl LinearFacts for ParamUnionLinF {
        fn adt(&self, adt: ItemKey) -> Option<LinearAdt> {
            if adt == self.tok_k {
                Some(LinearAdt {
                    mark: Mark::Linear,
                    drop_boundary: false,
                    holds: Holds::default(),
                    is_enum: false,
                    variants: 1,
                    boxed: false,
                    holder: false,
                })
            } else {
                None
            }
        }
        fn field(&self, _: ItemKey, _: u32, _: u32) -> Option<Holds> {
            None
        }
        fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> {
            Some(0)
        }
        fn callee(&self, _: ItemKey) -> LinCallee {
            LinCallee::Plain
        }
        fn owner_consumes(&self) -> bool {
            false
        }
        fn owner_linear_params(&self) -> u64 {
            self.linear_params
        }
    }

    // 1. Dropping a `#[blaze::linear]` type parameter `T` (`owner_linear_params() == 1`) -> Dropped!
    {
        let lin = ParamUnionLinF { tok_k, linear_params: 1 };
        let mut b = Bb::new();
        let _x = b.param("x");
        let root = b.block(&[], None);
        let alloc = blaze_own::testing::heap().alloc();
        let view = b.view(f_drop_param, root);
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let with = WithRegions { base: &facts, regions: &regions };
        let ks: vec::Vec<LinearKind> = match crate::must_ok(check_linear(&view, &ck, &with, &lin, None, alloc), "check_linear") {
            LinearOutcome::Checked(fs) => fs.iter().map(|f| f.kind).collect(),
            LinearOutcome::NoLinear => panic!("expected linear check to run for linear type param"),
        };
        assert!(
            ks.contains(&LinearKind::Dropped),
            "dropping `#[blaze::linear]` type parameter T MUST report LinearKind::Dropped, got {ks:?}"
        );
    }

    // 2. Dropping a structural union `LinTok | u32` holding a linear token -> Dropped!
    {
        let lin = ParamUnionLinF { tok_k, linear_params: 0 };
        let mut b = Bb::new();
        let _u = b.param("u");
        let root = b.block(&[], None);
        let alloc = blaze_own::testing::heap().alloc();
        let view = b.view(f_drop_union, root);
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let with = WithRegions { base: &facts, regions: &regions };
        let ks: vec::Vec<LinearKind> = match crate::must_ok(check_linear(&view, &ck, &with, &lin, None, alloc), "check_linear") {
            LinearOutcome::Checked(fs) => fs.iter().map(|f| f.kind).collect(),
            LinearOutcome::NoLinear => panic!("expected linear check to run for union holding linear token"),
        };
        assert!(
            ks.contains(&LinearKind::Dropped),
            "dropping structural union `LinTok | u32` MUST report LinearKind::Dropped, got {ks:?}"
        );
    }
}

#[test]
fn linear_enum_temporary_requires_full_by_value_destructuring() {
    use blaze_typeck::CtorKind;
    use crate::lower::linear::HOLDS_LINEAR;

    struct SolveFacts {
        result: ItemKey,
        order: ItemKey,
    }
    impl LinearFacts for SolveFacts {
        fn adt(&self, k: ItemKey) -> Option<LinearAdt> {
            let is_enum = k == self.result;
            (is_enum || k == self.order).then_some(LinearAdt {
                mark: Mark::Linear,
                drop_boundary: false,
                holds: Holds { fixed: if is_enum { HOLDS_LINEAR } else { 0 }, ..Holds::default() },
                is_enum,
                variants: if is_enum { 2 } else { 1 },
                boxed: false,
                holder: false,
            })
        }
        fn field(&self, k: ItemKey, v: u32, f: u32) -> Option<Holds> {
            if f >= self.field_count(k, v)? {
                return None;
            }
            Some(Holds { fixed: if v == 0 && f == 0 { HOLDS_LINEAR } else { 0 }, ..Holds::default() })
        }
        fn field_count(&self, k: ItemKey, v: u32) -> Option<u32> {
            if k == self.result {
                return [2, 1].get(crate::index32(v)).copied();
            }
            (k == self.order && v == 0).then_some(0)
        }
        fn callee(&self, _: ItemKey) -> LinCallee {
            LinCallee::Plain
        }
        fn owner_consumes(&self) -> bool {
            false
        }
    }

    let mut fx = Fx::new();
    let unit = fx.unit();
    let steps_ty = fx.ty(PNode::Uint(UintTy::U64));
    let order = fx.strukt("Order", 0, &[]);
    let order_ty = fx.adt(order, &[]);
    let (result, _) = fx.enum_full("SolveResult", 0, &[
        ("Found", CtorKind::Braces, &[("order", order_ty), ("steps", steps_ty)]),
        ("Unsat", CtorKind::Braces, &[("steps", steps_ty)]),
    ]);
    let result_ty = fx.adt(result, &[]);
    let solve = fx.func("solve", 0, &[], result_ty, [].into());
    let consume = fx.func("consume", 0, &[order_ty], unit, [].into());
    let owner = fx.func("probe", 0, &[], unit, [].into());
    fx.finish();
    let mut decls = Decls::new();
    decls.adt(order, 0);
    decls.adt(result, 0);
    decls.field(result, 0, 0, order_ty, &[]);
    decls.field(result, 0, 1, steps_ty, &[]);
    decls.field(result, 1, 0, steps_ty, &[]);
    decls.func(solve, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: result_ty, slots: &[] });
    decls.func(consume, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[order_ty], output: unit, slots: &[] });
    decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] });
    let facts = AdvFacts { solve_result: Some(result), ..AdvFacts::default() };
    let lin = SolveFacts { result, order };

    // Unsat has only a Copy field, so no move statement witnesses its destructuring.
    for (bind_steps, take_order) in [(true, true), (false, true), (true, false)] {
        let mut b = Bb::new();
        let f = b.path(&["solve"]);
        let temporary = b.call(f, &[]);
        let payload = if take_order { b.bind("order") } else { b.wild() };
        let steps = b.bind("found_steps");
        let found = b.struct_pat(&["SolveResult", "Found"], &[("order", payload), ("steps", steps)], false);
        let found_body = if take_order {
            let consume_fn = b.path(&["consume"]);
            let arg = b.local(payload);
            b.call(consume_fn, &[arg])
        } else {
            b.block(&[], None)
        };
        let steps = if bind_steps { b.bind_mut("steps") } else { b.wild() };
        let unsat = b.struct_pat(&["SolveResult", "Unsat"], &[("steps", steps)], false);
        let unsat_body = b.block(&[], None);
        let root = b.match_(temporary, &[(found, found_body), (unsat, unsat_body)]);
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let with = WithRegions { base: &facts, regions: &regions };
        let heap = blaze_own::testing::heap().alloc();
        let LinearOutcome::Checked(fs) = crate::must_ok(check_linear(&view, &ck, &with, &lin, None, heap), "check_linear") else {
            panic!("marked SolveResult was skipped");
        };
        let expected = (!bind_steps || !take_order).then_some(LinearKind::Dropped);
        assert!(fs.iter().map(|f| f.kind).eq(expected), "bind_steps={bind_steps}, take_order={take_order}: {fs:?}");
    }
}

#[test]
fn a_captured_empty_variant_stays_empty_only_across_unrelated_calls() {
    use crate::lower::linear::HOLDS_MUST_HANDLE;

    struct SlotFacts {
        slot: ItemKey,
        test: ItemKey,
        on_true: u32,
    }
    impl LinearFacts for SlotFacts {
        fn adt(&self, k: ItemKey) -> Option<LinearAdt> {
            (k == self.slot).then_some(LinearAdt {
                mark: Mark::None,
                drop_boundary: false,
                holds: Holds { fixed: HOLDS_MUST_HANDLE, ..Holds::default() },
                is_enum: true,
                variants: 2,
                boxed: false,
                holder: false,
            })
        }
        fn field(&self, k: ItemKey, v: u32, f: u32) -> Option<Holds> {
            (f < self.field_count(k, v)?).then_some(self.adt(k)?.holds)
        }
        fn field_count(&self, k: ItemKey, v: u32) -> Option<u32> {
            (k == self.slot && v < 2).then_some(v)
        }
        fn callee(&self, k: ItemKey) -> LinCallee {
            if k == self.test {
                LinCallee::Discriminates { adt: self.slot, on_true: self.on_true, on_false: 1 - self.on_true }
            } else {
                LinCallee::Plain
            }
        }
        fn owner_consumes(&self) -> bool {
            false
        }
    }

    let mut fx = Fx::new();
    let copy = fx.tr("Copy", 1, vec::Vec::new(), &[]);
    fx.lang(LangItem::Copy, copy);
    let boolean = fx.ty(PNode::Bool);
    fx.imp("impl Copy for bool", 0, boolean, Some((copy, &[])), &[], vec::Vec::new());
    let error = fx.strukt("Error", 0, &[]);
    let error_ty = fx.adt(error, &[]);
    let (slot, _) = fx.enum_("Slot", 0, &[("Empty", &[]), ("Failed", &[error_ty])]);
    let ty = fx.adt(slot, &[]);
    let shared = fx.r(Mutbl::Not, ty);
    let unique = fx.r(Mutbl::Mut, ty);
    let test = fx.func("test", 0, &[shared], boolean, [].into());
    let make = fx.func("make", 0, &[], ty, [].into());
    let change = fx.func("change", 0, &[unique], ty, [].into());
    let owner = fx.func("probe", 0, &[ty], ty, [].into());
    fx.finish();
    let mut decls = Decls::new();
    decls.adt(slot, 0);
    decls.adt(error, 0);
    decls.field(slot, 1, 0, error_ty, &[]);
    decls.func(test, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[shared], output: boolean, slots: &[P0] });
    decls.func(make, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: ty, slots: &[] });
    decls.func(change, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[unique], output: ty, slots: &[P0] });
    decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[ty], output: ty, slots: &[] });
    let facts = AdvFacts { error_slot: Some(slot), ..AdvFacts::default() };

    // || if test(&slot) { slot = make() } versus change(&mut slot).
    for (on_true, reaches) in [(0, false), (0, true), (1, false)] {
        let mut b = Bb::new();
        let s = b.param_mut("slot");
        let predicate = b.path(&["test"]);
        let arg = b.local(s);
        let shared_arg = b.borrow(Mutbl::Not, arg);
        let cond = b.call(predicate, &[shared_arg]);
        let rhs = if reaches {
            let f = b.path(&["change"]);
            let arg = b.local(s);
            let arg = b.borrow(Mutbl::Mut, arg);
            b.call(f, &[arg])
        } else {
            let f = b.path(&["make"]);
            b.call(f, &[])
        };
        let lhs = b.local(s);
        let set = b.assign_expr(lhs, rhs);
        let stmt = b.semi(set);
        let then = b.block(&[stmt], None);
        let body = b.if_(cond, then, None);
        let closure = b.closure(&[], body);
        let bind = b.bind_mut("run");
        let def = b.let_(bind, None, closure);
        let run = b.local(bind);
        let call = b.call(run, &[]);
        let invoke = b.semi(call);
        let result = b.local(s);
        let root = b.block(&[def, invoke], Some(result));
        let heap = blaze_own::testing::heap().alloc();
        let mut view = b.view(owner, root);
        // Bb's default single-byte ranges do not express lexical containment.
        let mut ranges = fixture_copy(view.expr_ranges);
        ranges[closure.ix()].start = ranges[predicate.ix()].start;
        view.expr_ranges = ranges.as_slice();
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let with = WithRegions { base: &facts, regions: &regions };
        let lin = SlotFacts { slot, test, on_true };
        let LinearOutcome::Checked(fs) = crate::must_ok(check_linear(&view, &ck, &with, &lin, None, heap), "check_linear") else {
            panic!("marked slot was skipped");
        };
        let expected = (on_true != 0 || reaches).then_some(LinearKind::BehindRef);
        assert!(fs.iter().map(|f| f.kind).eq(expected), "on_true={on_true}, reaches={reaches}: {fs:?}");
    }
}

/// Regression: a labeled block without a tail expression (`'blk: { break 'blk val; }`) MUST
/// allocate a destination temp when its type is non-unit/non-never so `break 'blk val` moves
/// `val` into the block's result (rejecting use-after-move and tracking `#[blaze::linear]`).
#[test]
fn labeled_block_without_tail_break_value_moves_and_tracks_linear() {
    use blaze_typeck::Expr;
    use crate::lower::linear::HOLDS_LINEAR;

    struct TokFacts {
        tok: ItemKey,
    }
    impl LinearFacts for TokFacts {
        fn adt(&self, k: ItemKey) -> Option<LinearAdt> {
            (k == self.tok).then_some(LinearAdt {
                mark: Mark::Linear,
                drop_boundary: false,
                holds: Holds { fixed: HOLDS_LINEAR, ..Holds::default() },
                is_enum: false,
                variants: 1,
                boxed: false,
                holder: false,
            })
        }
        fn field(&self, _: ItemKey, _: u32, _: u32) -> Option<Holds> {
            None
        }
        fn field_count(&self, k: ItemKey, v: u32) -> Option<u32> {
            (k == self.tok && v == 0).then_some(0)
        }
        fn callee(&self, _: ItemKey) -> LinCallee {
            LinCallee::Plain
        }
        fn owner_consumes(&self) -> bool {
            false
        }
    }

    let mut fx = Fx::new();
    let unit = fx.unit();
    let tok = fx.strukt("Tok", 0, &[]);
    let tok_ty = fx.adt(tok, &[]);
    let consume = fx.func("consume_tok", 0, &[tok_ty], unit, vec::Vec::new());
    let f_uam = fx.func("uam_probe", 0, &[tok_ty], unit, vec::Vec::new());
    let f_ok = fx.func("ok_probe", 0, &[tok_ty], unit, vec::Vec::new());
    let f_leak = fx.func("leak_probe", 0, &[tok_ty], unit, vec::Vec::new());
    fx.finish();

    let mut decls = Decls::new();
    decls.adt(tok, 0);
    decls.func(consume, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tok_ty], output: unit, slots: &[] });
    decls.func(f_uam, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tok_ty], output: unit, slots: &[] });
    decls.func(f_ok, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tok_ty], output: unit, slots: &[] });
    decls.func(f_leak, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tok_ty], output: unit, slots: &[] });
    let facts = AdvFacts::default();
    let lin = TokFacts { tok };
    let heap = blaze_own::testing::heap().alloc();

    let build_and_patch = |b: &mut Bb, owner: ItemKey, root: ExprId, brk: ExprId, val: ExprId, blk: ExprId| {
        let base_view = b.view(owner, root);
        let mut exprs = fixture_copy(base_view.exprs);
        exprs[brk.ix()] = Expr::Break { value: Some(val), target: blk };
        exprs
    };

    // 1. NEGATIVE (borrowck UAM): `let x = 'blk: { break 'blk s; }; consume_tok(x); consume_tok(s);`
    {
        let mut b = Bb::new();
        let s = b.param("s");
        let s_brk = b.local(s);
        let brk = b.break_(ExprId(0));
        let st_brk = b.semi(brk);
        let blk = b.block(&[st_brk], None);
        let x = b.bind("x");
        let st_let = b.let_(x, None, blk);
        let f1 = b.path(&["consume_tok"]);
        let lx = b.local(x);
        let c1 = b.call(f1, &[lx]);
        let st1 = b.semi(c1);
        let f2 = b.path(&["consume_tok"]);
        let ls = b.local(s);
        let c2 = b.call(f2, &[ls]);
        let st2 = b.semi(c2);
        let root = b.block(&[st_let, st1, st2], None);
        let exprs = build_and_patch(&mut b, f_uam, root, brk, s_brk, blk);
        let mut view = b.view(f_uam, root);
        view.exprs = exprs.as_slice();
        let run = crate::must_ok(super::region_fixture::run(&fx, &view, &facts, &decls, Plant::None), "lowered");
        assert!(
            run.lines.iter().any(|l| l.contains("UseOfMoved")),
            "use-after-move through labeled block without tail (`'blk: {{ break 'blk s; }}`) MUST report UseOfMoved, got {:?}",
            run.lines,
        );
    }

    // 2. NEGATIVE (linear leak): `let _x = 'blk: { break 'blk tok; };` drops `tok` without consuming it.
    {
        let mut b = Bb::new();
        let s = b.param("tok");
        let s_brk = b.local(s);
        let brk = b.break_(ExprId(0));
        let st_brk = b.semi(brk);
        let blk = b.block(&[st_brk], None);
        let x = b.bind("x");
        let st_let = b.let_(x, None, blk);
        let root = b.block(&[st_let], None);
        let exprs = build_and_patch(&mut b, f_leak, root, brk, s_brk, blk);
        let mut view = b.view(f_leak, root);
        view.exprs = exprs.as_slice();
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let with = WithRegions { base: &facts, regions: &regions };
        let LinearOutcome::Checked(fs) = crate::must_ok(check_linear(&view, &ck, &with, &lin, None, heap), "check_linear") else {
            panic!("linear token was skipped");
        };
        assert!(
            fs.iter().any(|f| f.kind == LinearKind::Dropped),
            "dropping linear value returned from tail-less labeled block MUST report LinearKind::Dropped, got {fs:?}",
        );
    }

    // 3. POSITIVE: `let x = 'blk: { break 'blk tok; }; consume_tok(x);` is clean for both borrowck and linear.
    {
        let mut b = Bb::new();
        let s = b.param("tok");
        let s_brk = b.local(s);
        let brk = b.break_(ExprId(0));
        let st_brk = b.semi(brk);
        let blk = b.block(&[st_brk], None);
        let x = b.bind("x");
        let st_let = b.let_(x, None, blk);
        let f1 = b.path(&["consume_tok"]);
        let lx = b.local(x);
        let c1 = b.call(f1, &[lx]);
        let st1 = b.semi(c1);
        let root = b.block(&[st_let, st1], None);
        let exprs = build_and_patch(&mut b, f_ok, root, brk, s_brk, blk);
        let mut view = b.view(f_ok, root);
        view.exprs = exprs.as_slice();
        let run = crate::must_ok(super::region_fixture::run(&fx, &view, &facts, &decls, Plant::None), "lowered");
        assert!(run.lines.is_empty(), "clean move through tail-less labeled block must pass borrowck: {:?}", run.lines);
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let with = WithRegions { base: &facts, regions: &regions };
        let LinearOutcome::Checked(fs) = crate::must_ok(check_linear(&view, &ck, &with, &lin, None, heap), "check_linear") else {
            panic!("linear token was skipped");
        };
        assert!(fs.is_empty(), "consumed linear value through tail-less labeled block must pass linear: {fs:?}");
    }
}
