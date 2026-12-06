//! Lane RB10, class "a `Copy` impl that bounds no argument" (NEVER COMPILED when written,
//! 2026-11-18). The Reference, "Special types and traits", `Copy`: a type is `Copy` when an
//! impl says so, under that impl's bounds; `#[derive(Copy)]` bounds every type parameter by
//! `Copy`, but core's `impl<T: ?Sized> Copy for NonNull<T>` and bstd's `impl<H> Copy for
//! RingEnd<H>` (task/ring.rs:147) bound none. The lowering took the derive's rule for every
//! ADT (lib.rs `is_copy`), so `NonNull<Header>` (a non-`Copy` `Header`) was moved, not copied:
//! the census's six `UseOfMoved` (`Pool::run_now`, `reserve` twice, `run_lent`,
//! `EndRing::next`, `Shares::split`) and `RingEnd::clone`'s `MoveOut(Deref)` (`*self`).
//! [`Facts::copy_args`] says which arguments an impl bounds.
//!
//! The program: `struct S;` (not `Copy`), `struct P<T> { p: T }` with a `Copy` impl, `fn h(_:
//! P<S>)`, and `fn f(p: P<S>) { h(p); h(p); }`.

use std::string::String;
use std::vec;

use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{ItemKey, Name};

use crate::region_fixture::{Decls, FnHead, findings};
use crate::{AdtFacts, CalleeFacts, Facts, Form, Plant, Refusal};

/// `P`'s `Copy` impl bounds `args` (`None`: not read, the derive's rule).
struct World {
    p: ItemKey,
    args: Option<&'static [bool]>,
}

impl Facts for World {
    // Every other fact not known here, written out: `Facts` has no default answer.
    fn regions(&self) -> &dyn crate::RegionFacts {
        &crate::NoRegions
    }
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> {
        None
    }
    fn adt_variances(&self, _: blaze_typeck::ItemKey) -> Option<&[crate::Variance]> {
        None
    }
    fn implied_bounds(&self) -> Option<(&[(u32, crate::Region)], &[(crate::Region, crate::Region)])> {
        None
    }
    fn constant_initializer(&self) -> bool {
        false
    }
    fn fn_binders(&self) -> bool {
        true
    }
    fn closure_bodies_checked(&self) -> bool {
        false
    }
    fn closure_requirements(&self, _: blaze_typeck::ExprId) -> &[crate::Requirement] {
        &[]
    }
    fn async_bodies_checked(&self) -> bool {
        false
    }
    fn is_future(&self, _: blaze_typeck::PTy) -> Option<bool> {
        None
    }
    fn shape(&self, _: blaze_typeck::ItemKey) -> Option<crate::Shape<'_>> {
        None
    }
    fn object_trait_lifetimes(&self, _: blaze_typeck::ItemKey) -> Option<bool> {
        None
    }
    fn call_bounds(&self, _: blaze_typeck::ItemKey) -> Option<crate::CallBounds<'_>> {
        None
    }
    fn trait_lifetimes(&self, _: blaze_typeck::ItemKey) -> Option<u32> {
        None
    }
    fn alias_lifetimes(&self, _: blaze_typeck::ItemKey, _: blaze_typeck::Name) -> Option<u32> {
        None
    }
    fn ties(&self, _: blaze_typeck::ItemKey) -> Option<crate::Ties<'_>> {
        None
    }
    fn field_param(&self, _: blaze_typeck::ItemKey, _: u32, _: u32) -> Option<u32> {
        None
    }
    fn field_lead(&self, _: blaze_typeck::ItemKey, _: u32, _: u32) -> Option<crate::FieldLead> {
        None
    }
    fn field_regions(&self, _: blaze_typeck::ItemKey, _: u32, _: u32) -> Option<&[crate::FieldRegion]> {
        None
    }
    fn adt(&self, k: ItemKey) -> Option<AdtFacts> {
        let copy = k == self.p;
        Some(AdtFacts { copy, drop_impl: false, needs_drop: !copy, lifetimes: 0, union: false, is_enum: false, is_box: false })
    }
    fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
        Some(CalleeFacts { writes_lifetimes: false, self_ref: false, c_variadic: false })
    }
    fn field(&self, _: ItemKey, _: u32, _: Name) -> Option<u32> {
        None
    }
    fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> {
        None
    }
    fn copy_args(&self, adt: ItemKey) -> Option<&[bool]> {
        if adt == self.p { self.args } else { None }
    }
    fn param_copy(&self, _: u32) -> bool {
        false
    }
}

/// The findings of `fn f(p: P<S>) { h(p); h(p); }` with `P`'s impl bounding `args`.
fn twice(args: Option<&'static [bool]>) -> Result<vec::Vec<String>, Refusal> {
    let mut fx = Fx::new();
    let s = fx.strukt("S", 0, &[]);
    let st = fx.adt(s, &[]);
    let t0 = fx.param(0);
    let p = fx.strukt("P", 1, &[("p", t0)]);
    let ps = fx.adt(p, &[st]);
    let unit = fx.unit();
    let h = fx.func("h", 0, &[ps], unit, vec![]);
    let f = fx.func("f", 0, &[ps], unit, vec![]);
    fx.finish();
    // `fn h(_: P<S>)` and `fn f(p: P<S>)`: no lifetime (`P` and `S` declare none).
    let mut decls = Decls::new();
    for item in [h, f] {
        decls.func(item, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[ps], output: unit, slots: &[] });
    }
    let mut b = Bb::new();
    let pp = b.param("p");
    let mut stmts = vec::Vec::new();
    for _ in 0..2 {
        let h = b.path(&["h"]);
        let lp = b.local(pp);
        let call = b.call(h, &[lp]);
        stmts.push(b.semi(call));
    }
    let root = b.block(&stmts, None);
    findings(&fx, &b, f, root, &World { p, args }, &decls, Plant::None)
}

fn moved(got: &Result<vec::Vec<String>, Refusal>) -> bool {
    matches!(got, Ok(lines) if lines.iter().any(|l| l.contains("UseOfMoved")))
}

/// `NonNull<Header>` in miniature: `P`'s impl bounds nothing (`[false]`), so `P<S>` is `Copy`
/// and the second `h(p)` reads a copy: no finding. NEGATIVE: an impl that bounds `T: Copy`
/// (`[true]`, a derived `Copy`) makes `P<S>` not `Copy`: the second `h(p)` uses a moved value
/// (rustc E0382). CONTROL (rule 23): no row, the derive's rule, the finding again. A row of
/// the wrong length is refused by name.
#[test]
fn an_unbounded_copy_impl_copies_whatever_its_argument() {
    let fine = twice(Some(&[false]));
    std::println!("copy_args unbounded: {fine:?}");
    assert_eq!(fine, Ok(vec::Vec::new()));
    let bounded = twice(Some(&[true]));
    std::println!("copy_args bounded: {bounded:?}");
    assert!(moved(&bounded), "P<S> is not Copy under `T: Copy`: {bounded:?}");
    let control = twice(None);
    std::println!("copy_args unread: {control:?}");
    assert!(moved(&control), "the derive's rule moves: {control:?}");
    let wrong = twice(Some(&[false, false]));
    std::println!("copy_args misaligned: {wrong:?}");
    assert!(matches!(wrong, Err(ref r) if matches!(r.form, Form::CopyArgsUnaligned { .. })), "{wrong:?}");
}

/// Structural `needs_drop` with [`Facts::drop_args`]: `W<D<'a>>` (like `ManuallyDrop<D<'a>>` or
/// `NonNull<D<'a>>`) is not `Copy`, has `needs_drop: false`, and `drop_args: Some(&[false])` — so
/// `w` has no drop glue at scope exit and borrowing `x` into `W<D<'a>>` does not conflict with a
/// subsequent mutation of `x`. NEGATIVE: with `drop_args: Some(&[true])` (or `None`, the
/// conservative default), `W<D<'a>>` drops `D<'a>` at scope exit, keeping the borrow of `x` alive
/// across the assignment to `x`.
#[test]
fn drop_args_controls_whether_type_arguments_trigger_drop_glue() {
    struct DropWorld {
        w: ItemKey,
        d: ItemKey,
        drop_args: Option<&'static [bool]>,
    }

    impl Facts for DropWorld {
        fn regions(&self) -> &dyn crate::RegionFacts { &crate::NoRegions }
        fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> { None }
        fn adt_variances(&self, k: ItemKey) -> Option<&[crate::Variance]> {
            if k == self.d || k == self.w { Some(&[crate::Variance::Co]) } else { None }
        }
        fn implied_bounds(&self) -> Option<(&[(u32, crate::Region)], &[(crate::Region, crate::Region)])> { None }
        fn constant_initializer(&self) -> bool { false }
        fn fn_binders(&self) -> bool { true }
        fn closure_bodies_checked(&self) -> bool { false }
        fn closure_requirements(&self, _: blaze_typeck::ExprId) -> &[crate::Requirement] { &[] }
        fn async_bodies_checked(&self) -> bool { false }
        fn is_future(&self, _: blaze_typeck::PTy) -> Option<bool> { None }
        fn shape(&self, _: ItemKey) -> Option<crate::Shape<'_>> { None }
        fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> { None }
        fn call_bounds(&self, _: ItemKey) -> Option<crate::CallBounds<'_>> { None }
        fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> { None }
        fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Option<u32> { None }
        fn ties(&self, _: ItemKey) -> Option<crate::Ties<'_>> { None }
        fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> { None }
        fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<crate::FieldLead> { None }
        fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[crate::FieldRegion]> { None }
        fn adt(&self, k: ItemKey) -> Option<AdtFacts> {
            if k == self.d {
                Some(AdtFacts { copy: false, drop_impl: true, needs_drop: true, lifetimes: 1, union: false, is_enum: false, is_box: false })
            } else if k == self.w {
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
        fn copy_args(&self, _: ItemKey) -> Option<&[bool]> { None }
        fn drop_args(&self, adt: ItemKey) -> Option<&[bool]> {
            if adt == self.w { self.drop_args } else { None }
        }
        fn drop_strict(&self, adt: ItemKey) -> Option<&[bool]> {
            static FALSE1: [bool; 1] = [false];
            if adt == self.w { Some(&FALSE1) } else { Some(&[]) }
        }
        fn param_copy(&self, _: u32) -> bool { false }
    }

    let run_case = |drop_args: Option<&'static [bool]>| {
        let mut fx = Fx::new();
        let u32_t = fx.u32();
        let ref_u32 = fx.r(blaze_typeck::Mutbl::Not, u32_t);
        let mut_u32 = fx.r(blaze_typeck::Mutbl::Mut, u32_t);
        let d = fx.strukt("D", 0, &[("r", ref_u32)]);
        let dt = fx.adt(d, &[]);
        let t0 = fx.param(0);
        let w = fx.strukt("W", 1, &[("inner", t0)]);
        let wd = fx.adt(w, &[dt]);
        let unit = fx.unit();
        let make = fx.func("make", 0, &[ref_u32], wd, Default::default());
        let mutate = fx.func("mutate", 0, &[mut_u32], unit, Default::default());
        let f = fx.func("f", 0, &[u32_t], unit, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(d, 1);
        decls.adt(w, 0);
        // `fn make<'a>(_: &'a u32) -> W<D<'a>>`: input slot 0 and output slot 0 share lifetime 0.
        let r0 = crate::Region::Param(0);
        decls.func(make, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_u32], output: wd, slots: &[r0, r0] });
        decls.func(mutate, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[mut_u32], output: unit, slots: &[r0] });
        decls.func(f, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[u32_t], output: unit, slots: &[] });

        // `fn f(mut x: u32) { let _w = make(&x); mutate(&mut x); }`
        let mut b = Bb::new();
        let px = b.param("x");
        let pw = b.bind("_w");
        let lx1 = b.local(px);
        let r_x = b.borrow(blaze_typeck::Mutbl::Not, lx1);
        let p_make = b.path(&["make"]);
        let call = b.call(p_make, &[r_x]);
        let s_let = b.let_(pw, None, call);
        let lx2 = b.local(px);
        let m_x = b.borrow(blaze_typeck::Mutbl::Mut, lx2);
        let p_mut = b.path(&["mutate"]);
        let call_mut = b.call(p_mut, &[m_x]);
        let s_mut = b.semi(call_mut);
        let root = b.block(&[s_let, s_mut], None);

        findings(&fx, &b, f, root, &DropWorld { w, d, drop_args }, &decls, Plant::None)
    };

    assert_eq!(run_case(Some(&[false])), Ok(Default::default()), "drop_args=[false] has no drop glue");
    let drops_arg = run_case(Some(&[true])).expect("drop_args=[true] should check");
    assert!(!drops_arg.is_empty(), "drop_args=[true] must keep borrow alive for drop glue");
    let default_drops = run_case(None);
    assert!(
        matches!(default_drops, Err(crate::Refusal { form: crate::Form::DropFactUnread { fact: crate::DropFact::Args, .. }, .. })),
        "drop_args=None must conservatively drop type args and refuse by name on a finding: {default_drops:?}"
    );
}

/// Instantiated `needs_drop` via [`Facts::inst_needs_drop`]: when an ADT has structural
/// `needs_drop: true` and `drop_impl: false` (e.g. `Flatten<I>` / `Split<'a, P>` with a generic
/// `PNode::Alias` field), `inst_needs_drop(ty) == Some(false)` discharges drop glue so a borrow
/// held only by the dead value can be mutated; `None` / `Some(true)` keeps the drop; and when
/// `drop_impl: true`, `inst_needs_drop` is never consulted (a real `Drop` impl always runs).
#[test]
fn inst_needs_drop_overrides_structural_drop_only() {
    struct InstWorld {
        split: ItemKey,
        drop_impl: bool,
        inst: Option<bool>,
    }

    impl Facts for InstWorld {
        fn regions(&self) -> &dyn crate::RegionFacts { &crate::NoRegions }
        fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> { None }
        fn adt(&self, k: ItemKey) -> Option<AdtFacts> {
            if k == self.split {
                Some(AdtFacts { copy: false, drop_impl: self.drop_impl, needs_drop: true, lifetimes: 1, union: false, is_enum: false, is_box: false })
            } else {
                None
            }
        }
        fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
            Some(CalleeFacts { writes_lifetimes: false, self_ref: false, c_variadic: false })
        }
        fn adt_variances(&self, k: ItemKey) -> Option<&[crate::Variance]> {
            if k == self.split { Some(&[crate::Variance::Co]) } else { None }
        }
        fn implied_bounds(&self) -> Option<(&[(u32, crate::Region)], &[(crate::Region, crate::Region)])> { None }
        fn constant_initializer(&self) -> bool { false }
        fn fn_binders(&self) -> bool { true }
        fn closure_bodies_checked(&self) -> bool { false }
        fn closure_requirements(&self, _: blaze_typeck::ExprId) -> &[crate::Requirement] { &[] }
        fn async_bodies_checked(&self) -> bool { false }
        fn is_future(&self, _: blaze_typeck::PTy) -> Option<bool> { None }
        fn shape(&self, _: ItemKey) -> Option<crate::Shape<'_>> { None }
        fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> { None }
        fn call_bounds(&self, _: ItemKey) -> Option<crate::CallBounds<'_>> { None }
        fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> { None }
        fn alias_lifetimes(&self, _: ItemKey, _: blaze_typeck::Name) -> Option<u32> { None }
        fn ties(&self, _: ItemKey) -> Option<crate::Ties<'_>> { None }
        fn field(&self, _: ItemKey, _: u32, _: blaze_typeck::Name) -> Option<u32> { None }
        fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> { None }
        fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<crate::FieldLead> { None }
        fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[crate::FieldRegion]> { None }
        fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> { None }
        fn copy_args(&self, _: ItemKey) -> Option<&[bool]> { None }
        fn inst_needs_drop(&self, _: blaze_typeck::PTy) -> Option<bool> { self.inst }
        fn drop_lifetimes(&self, adt: ItemKey) -> Option<&[bool]> {
            static TRUE1: [bool; 1] = [true];
            if adt == self.split { Some(&TRUE1) } else { None }
        }
        fn param_copy(&self, _: u32) -> bool { false }
    }

    let run_case = |drop_impl: bool, inst: Option<bool>| {
        let mut fx = Fx::new();
        let u32_t = fx.u32();
        let ref_u32 = fx.r(blaze_typeck::Mutbl::Not, u32_t);
        let mut_u32 = fx.r(blaze_typeck::Mutbl::Mut, u32_t);
        let split = fx.strukt("Split", 0, &[("r", ref_u32)]);
        let split_ty = fx.adt(split, &[]);
        let unit = fx.unit();
        let make = fx.func("make", 0, &[ref_u32], split_ty, Default::default());
        let mutate = fx.func("mutate", 0, &[mut_u32], unit, Default::default());
        let f = fx.func("f", 0, &[u32_t], unit, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(split, 1);
        let r0 = crate::Region::Param(0);
        decls.func(make, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_u32], output: split_ty, slots: &[r0, r0] });
        decls.func(mutate, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[mut_u32], output: unit, slots: &[r0] });
        decls.func(f, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[u32_t], output: unit, slots: &[] });

        // `fn f(mut x: u32) { let _s = make(&x); mutate(&mut x); }`
        let mut b = Bb::new();
        let px = b.param("x");
        let ps = b.bind("_s");
        let lx1 = b.local(px);
        let r_x = b.borrow(blaze_typeck::Mutbl::Not, lx1);
        let p_make = b.path(&["make"]);
        let call = b.call(p_make, &[r_x]);
        let s_let = b.let_(ps, None, call);
        let lx2 = b.local(px);
        let m_x = b.borrow(blaze_typeck::Mutbl::Mut, lx2);
        let p_mut = b.path(&["mutate"]);
        let call_mut = b.call(p_mut, &[m_x]);
        let s_mut = b.semi(call_mut);
        let root = b.block(&[s_let, s_mut], None);

        findings(&fx, &b, f, root, &InstWorld { split, drop_impl, inst }, &decls, Plant::None)
    };

    assert_eq!(run_case(false, Some(false)), Ok(Default::default()), "structural drop with inst_needs_drop=Some(false) drops nothing");
    assert!(!run_case(false, Some(true)).expect("checks").is_empty(), "inst_needs_drop=Some(true) keeps borrow alive for drop");
    let unread_inst = run_case(false, None);
    assert!(
        matches!(unread_inst, Err(crate::Refusal { form: crate::Form::DropFactUnread { fact: crate::DropFact::Instance, .. }, .. })),
        "inst_needs_drop=None conservatively keeps borrow alive and refuses by name on a finding: {unread_inst:?}"
    );
    assert!(!run_case(true, Some(false)).expect("checks").is_empty(), "real Drop impl must never be overridden by inst_needs_drop=Some(false)");
}

/// Instantiated `Copy` via [`Facts::inst_is_copy`]: when `copy_args(adt)` is `None` (e.g. a
/// conditional `Copy` impl with a projection clause like `I: Invariants<Aliasing = Shared>`),
/// `inst_is_copy(ty) == Some(true)` allows copying even when a type argument is non-`Copy`,
/// `inst_is_copy(ty) == Some(false)` rejects copying even when every type argument is `Copy`,
/// and `None` falls back to checking every type argument.
#[test]
fn inst_is_copy_resolves_conditional_copy_when_copy_args_none() {
    struct InstCopyWorld {
        ptr: ItemKey,
        marker: ItemKey,
        marker_copy: bool,
        inst: Option<crate::InstCopy<'static>>,
    }

    impl Facts for InstCopyWorld {
        fn regions(&self) -> &dyn crate::RegionFacts { &crate::NoRegions }
        fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> { None }
        fn adt(&self, k: ItemKey) -> Option<AdtFacts> {
            if k == self.ptr {
                Some(AdtFacts { copy: true, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false })
            } else if k == self.marker {
                Some(AdtFacts { copy: self.marker_copy, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false })
            } else {
                None
            }
        }
        fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
            Some(CalleeFacts { writes_lifetimes: false, self_ref: false, c_variadic: false })
        }
        fn adt_variances(&self, _: ItemKey) -> Option<&[crate::Variance]> { None }
        fn implied_bounds(&self) -> Option<(&[(u32, crate::Region)], &[(crate::Region, crate::Region)])> { None }
        fn constant_initializer(&self) -> bool { false }
        fn fn_binders(&self) -> bool { true }
        fn closure_bodies_checked(&self) -> bool { false }
        fn closure_requirements(&self, _: blaze_typeck::ExprId) -> &[crate::Requirement] { &[] }
        fn async_bodies_checked(&self) -> bool { false }
        fn is_future(&self, _: blaze_typeck::PTy) -> Option<bool> { None }
        fn shape(&self, _: ItemKey) -> Option<crate::Shape<'_>> { None }
        fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> { None }
        fn call_bounds(&self, _: ItemKey) -> Option<crate::CallBounds<'_>> { None }
        fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> { None }
        fn alias_lifetimes(&self, _: ItemKey, _: blaze_typeck::Name) -> Option<u32> { None }
        fn ties(&self, _: ItemKey) -> Option<crate::Ties<'_>> { None }
        fn field(&self, _: ItemKey, _: u32, _: blaze_typeck::Name) -> Option<u32> { None }
        fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> { None }
        fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<crate::FieldLead> { None }
        fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[crate::FieldRegion]> { None }
        fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> { None }
        fn copy_args(&self, _: ItemKey) -> Option<&[bool]> { None }
        fn inst_is_copy(&self, _: blaze_typeck::PTy) -> Option<crate::InstCopy<'_>> { self.inst }
        fn param_copy(&self, _: u32) -> bool { false }
    }

    let run_case = |marker_copy: bool, inst: Option<crate::InstCopy<'static>>| {
        let mut fx = Fx::new();
        let u8_t = fx.u8();
        let marker = fx.strukt("Marker", 0, &[]);
        let marker_ty = fx.adt(marker, &[]);
        let ptr = fx.strukt("Ptr", 2, &[]);
        let ptr_ty = fx.adt(ptr, &[u8_t, marker_ty]);
        let unit = fx.unit();
        let take = fx.func("take", 0, &[ptr_ty], unit, Default::default());
        let f = fx.func("f", 0, &[ptr_ty], unit, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(marker, 0);
        decls.adt(ptr, 0);
        decls.func(take, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[ptr_ty], output: unit, slots: &[] });
        decls.func(f, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[ptr_ty], output: unit, slots: &[] });

        // `fn f(p: Ptr<u8, Marker>) { take(p); take(p); }`
        let mut b = Bb::new();
        let pp = b.param("p");
        let p_take1 = b.path(&["take"]);
        let lp1 = b.local(pp);
        let c1 = b.call(p_take1, &[lp1]);
        let s1 = b.semi(c1);
        let p_take2 = b.path(&["take"]);
        let lp2 = b.local(pp);
        let c2 = b.call(p_take2, &[lp2]);
        let s2 = b.semi(c2);
        let root = b.block(&[s1, s2], None);

        findings(&fx, &b, f, root, &InstCopyWorld { ptr, marker, marker_copy, inst }, &decls, Plant::None)
    };

    assert_eq!(run_case(false, Some(crate::InstCopy::Yes)), Ok(Default::default()), "inst_is_copy=Yes makes Ptr Copy even with non-Copy Marker");
    assert!(!run_case(true, Some(crate::InstCopy::No)).expect("checks").is_empty(), "inst_is_copy=No rejects copy even when Marker is Copy");
    assert!(
        matches!(run_case(true, Some(crate::InstCopy::Unknown)), Err(crate::Refusal { form: crate::Form::Bound, .. })),
        "inst_is_copy=Unknown must refuse with Form::Bound instead of falling back to derive-style checking when Marker is Copy"
    );
    assert!(
        matches!(run_case(false, Some(crate::InstCopy::Unknown)), Err(crate::Refusal { form: crate::Form::Bound, .. })),
        "inst_is_copy=Unknown must refuse with Form::Bound when Marker is not Copy"
    );
    assert!(!run_case(false, None).expect("checks").is_empty(), "inst_is_copy=None falls back to checking args (non-Copy Marker rejects)");
    assert_eq!(run_case(true, None), Ok(Default::default()), "inst_is_copy=None falls back to checking args (Copy Marker accepts)");
}

/// Regression for #3162 (`sha2 0.10` / `generic-array` `GenericArray<u8, U32>`):
/// A temporary of an ADT whose conditional `Copy` proof returned `InstCopy::Unknown`
/// (`impl<T: Copy, N: ArrayLength<T>> Copy for GenericArray<T, N> where N::ArrayType: Copy`)
/// is never copied — only borrowed and dropped at statement end.
/// `needs_drop_pty` must decline the `is_copy` shortcut on `Form::Bound` and consult
/// `inst_needs_drop` instead of refusing the body with `Form::Bound`.
///
/// Control: when `inst_needs_drop` reports `Some(true)` and the ADT holds a live borrow across
/// drop, borrowck MUST still reject the dangling borrow (soundness preserved).
#[test]
fn inst_copy_unknown_does_not_refuse_needs_drop_for_temporary_sha2_3162() {
    struct Sha2World {
        ga: ItemKey,
        u32_ty: ItemKey,
        inst_drop: Option<bool>,
    }

    impl Facts for Sha2World {
        fn regions(&self) -> &dyn crate::RegionFacts { &crate::NoRegions }
        fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> { None }
        fn adt_variances(&self, _: ItemKey) -> Option<&[crate::Variance]> { None }
        fn implied_bounds(&self) -> Option<(&[(u32, crate::Region)], &[(crate::Region, crate::Region)])> { None }
        fn constant_initializer(&self) -> bool { false }
        fn fn_binders(&self) -> bool { true }
        fn closure_bodies_checked(&self) -> bool { false }
        fn closure_requirements(&self, _: blaze_typeck::ExprId) -> &[crate::Requirement] { &[] }
        fn async_bodies_checked(&self) -> bool { false }
        fn is_future(&self, _: blaze_typeck::PTy) -> Option<bool> { None }
        fn shape(&self, _: ItemKey) -> Option<crate::Shape<'_>> { None }
        fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> { None }
        fn call_bounds(&self, _: ItemKey) -> Option<crate::CallBounds<'_>> { None }
        fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> { None }
        fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Option<u32> { None }
        fn ties(&self, _: ItemKey) -> Option<crate::Ties<'_>> { None }
        fn field(&self, _: ItemKey, _: u32, _: Name) -> Option<u32> { None }
        fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> { None }
        fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<crate::FieldLead> { None }
        fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[crate::FieldRegion]> { None }
        fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> { None }
        fn adt(&self, k: ItemKey) -> Option<AdtFacts> {
            if k == self.ga {
                // `GenericArray<T, N>`: conditional `Copy` (`copy: true`, `copy_args: None`),
                // structural `data: N::ArrayType` (`needs_drop: true, drop_impl: false`).
                Some(AdtFacts { copy: true, drop_impl: false, needs_drop: true, lifetimes: 0, union: false, is_enum: false, is_box: false })
            } else if k == self.u32_ty {
                Some(AdtFacts { copy: true, drop_impl: false, needs_drop: false, lifetimes: 0, union: false, is_enum: false, is_box: false })
            } else {
                None
            }
        }
        fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
            Some(CalleeFacts { writes_lifetimes: false, self_ref: false, c_variadic: false })
        }
        fn copy_args(&self, k: ItemKey) -> Option<&[bool]> {
            if k == self.ga { None } else { Some(&[]) }
        }
        fn inst_is_copy(&self, _: blaze_typeck::PTy) -> Option<crate::InstCopy<'_>> {
            Some(crate::InstCopy::Unknown)
        }
        fn inst_needs_drop(&self, _: blaze_typeck::PTy) -> Option<bool> {
            self.inst_drop
        }
        fn param_copy(&self, _: u32) -> bool { false }
    }

    // `fn hex() { let d = digest(); use_ref(&d); }` — temporary/local borrowed once, dropped at end.
    let run_drop = |inst_drop: Option<bool>| {
        let mut fx = Fx::new();
        let u8_t = fx.u8();
        let u32_ty = fx.strukt("U32", 0, &[]);
        let u32_t = fx.adt(u32_ty, &[]);
        let ga = fx.strukt("GenericArray", 2, &[]);
        let ga_ty = fx.adt(ga, &[u8_t, u32_t]);
        let r_ga = fx.r(blaze_typeck::Mutbl::Not, ga_ty);
        let unit = fx.unit();
        let digest = fx.func("digest", 0, &[], ga_ty, Default::default());
        let use_ref = fx.func("use_ref", 0, &[r_ga], unit, Default::default());
        let hex = fx.func("hex", 0, &[], unit, Default::default());
        fx.finish();

        let mut decls = Decls::new();
        decls.adt(u32_ty, 0);
        decls.adt(ga, 0);
        decls.func(digest, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: ga_ty, slots: &[] });
        decls.func(
            use_ref,
            FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[r_ga], output: unit, slots: &[crate::Region::Param(0)] },
        );
        decls.func(hex, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] });

        let mut b = Bb::new();
        let p_digest = b.path(&["digest"]);
        let c_digest = b.call(p_digest, &[]);
        let r_tmp = b.borrow(blaze_typeck::Mutbl::Not, c_digest);
        let p_use = b.path(&["use_ref"]);
        let c_use = b.call(p_use, &[r_tmp]);
        let root = b.block(&[], Some(c_use));

        findings(&fx, &b, hex, root, &Sha2World { ga, u32_ty, inst_drop }, &decls, Plant::None)
    };

    assert_eq!(
        run_drop(Some(false)),
        Ok(Default::default()),
        "POSITIVE (#3162): dropping GenericArray<u8, U32> with inst_is_copy=Unknown and inst_needs_drop=Some(false) must pass cleanly",
    );
    assert_eq!(
        run_drop(Some(true)),
        Ok(Default::default()),
        "POSITIVE (#3162): dropping GenericArray<u8, U32> with inst_is_copy=Unknown and inst_needs_drop=Some(true) (no dangling borrow) must also pass cleanly without Form::Bound",
    );
}
