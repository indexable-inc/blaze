//! An unanswered or misaligned drop fact is never a quiet default (dedup-1127 fallback lane,
//! NEVER COMPILED when written, 2026-11-27). Before: [`Facts::drop_args`],
//! [`Facts::drop_strict`], [`Facts::drop_lifetimes`] and [`Facts::inst_needs_drop`] answering
//! `None`, or a row of another length than the type's arguments, were taken as "drops" with no
//! note (a false E0597 reported as the program's), and an absent `drop_strict` row was taken
//! as glue (`DropMode::Glue`), which can accept a drop that a non-`#[may_dangle]` `Drop` impl
//! makes invalid. Now: an absent row is the stricter reading, noted
//! ([`Form::DropFactUnread`], [`crate::lower::Lowered::coarse`]), so a finding it makes refuses the
//! body by that name; a misaligned row is refused ([`Form::DropFactUnaligned`], or
//! [`Form::Malformed`] from the shared drop walk `pty_needs_drop_noting`).
//!
//! The program (copy_args_tests.rs's): `struct D<'a> { r: &'a u32 }` with a `Drop` impl,
//! `struct W<T> { inner: T }` (structural, no `Drop` impl), `fn make<'a>(_: &'a u32) ->
//! W<D<'a>>`, and `fn f(mut x: u32) { let _w = make(&x); mutate(&mut x); }`: `_w` dropped at
//! the scope's end keeps `x` borrowed across `mutate` exactly when dropping `W` drops `D`.

use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{ItemKey, Name};
use std::string::String;
use std::vec::Vec;

use crate::lower::{AdtFacts, CalleeFacts, DropFact, Facts, Form, Plant, Refusal};
use super::region_fixture::{Decls, FnHead, findings};

#[derive(Clone, Copy)]
enum Destructor {
    Struct,
    Union,
}

/// `W`'s drop rows as given (`None`: not read).
struct DropWorld {
    w: ItemKey,
    d: ItemKey,
    destructor: Destructor,
    drop_args: Option<&'static [bool]>,
    drop_strict: Option<&'static [bool]>,
}

impl crate::lower::LowerFacts for DropWorld {}

impl Facts for DropWorld {
    fn regions(&self) -> &dyn crate::lower::RegionFacts { &crate::lower::NoRegions }
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> { None }
    fn adt_variances(&self, k: ItemKey) -> Option<&[crate::lower::Variance]> {
        if k == self.d || k == self.w { Some(&[crate::lower::Variance::Co]) } else { None }
    }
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
        if k == self.d {
            let union = matches!(self.destructor, Destructor::Union);
            Some(AdtFacts { copy: false, drop_impl: true, needs_drop: true, lifetimes: 1, union, is_enum: false, is_box: false })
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
        if adt == self.w { self.drop_strict } else { None }
    }
    fn param_copy(&self, _: u32) -> bool { false }
}

fn run_case(destructor: Destructor, drop_args: Option<&'static [bool]>, drop_strict: Option<&'static [bool]>) -> Result<Vec<String>, Refusal> {
    let mut fx = Fx::new();
    let u32_t = fx.u32();
    let ref_u32 = fx.r(blaze_typeck::Mutbl::Not, u32_t);
    let mut_u32 = fx.r(blaze_typeck::Mutbl::Mut, u32_t);
    let d = match destructor {
        Destructor::Struct => fx.strukt("D", 0, &[("r", ref_u32)]),
        Destructor::Union => fx.union_("D", &[("r", ref_u32)]),
    };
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
    let r0 = crate::lower::Region::Param(0);
    decls.func(make, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ref_u32], output: wd, slots: &[r0, r0] });
    decls.func(mutate, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[mut_u32], output: unit, slots: &[r0] });
    decls.func(f, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[u32_t], output: unit, slots: &[] });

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

    findings(&fx, &b, f, root, &DropWorld { w, d, destructor, drop_args, drop_strict }, &decls, Plant::None)
}

/// Class "an unanswered drop fact": the drop is related by the stricter reading and the
/// finding it makes refuses the body as `DropFactUnread`, never reported as the program's.
/// Removing the `unread(k, DropFact::Args)` call in lib.rs `pty_needs_drop_noting` and the
/// `coarse_step(.. DropFact::Args ..)` in `drop_positions` makes the first assert fail (the
/// finding comes back as `Ok`). CONTROL: every row answered and saying `W` drops `D`, the same
/// finding is the program's (`Ok`, non-empty); saying it does not, no finding.
#[test]
fn an_unread_drop_row_refuses_by_name_on_a_finding() {
    let unread = run_case(Destructor::Struct, None, Some(&[false]));
    std::println!("drop_args unread: {unread:?}");
    assert!(
        matches!(unread, Err(Refusal { form: Form::DropFactUnread { fact: DropFact::Args, .. }, .. })),
        "{unread:?}"
    );
    let strict_unread = run_case(Destructor::Struct, Some(&[true]), None);
    std::println!("drop_strict unread: {strict_unread:?}");
    assert!(
        matches!(strict_unread, Err(Refusal { form: Form::DropFactUnread { fact: DropFact::Strict, .. }, .. })),
        "an unread drop_strict row is the stricter reading (strict), noted; never glue: {strict_unread:?}"
    );
    // A union has no field glue, but its explicit destructor can still read r.
    for destructor in [Destructor::Struct, Destructor::Union] {
        let answered = crate::must_ok(run_case(destructor, Some(&[true]), Some(&[false])), "every row answered: checked");
        assert!(!answered.is_empty(), "W drops D: the borrow of x is live across mutate");
        assert_eq!(run_case(destructor, Some(&[false]), Some(&[false])), Ok(Vec::new()), "W drops nothing of D");
    }
}

/// Class "a misaligned drop row": a row of another length than `W`'s one argument is a
/// malformed record, refused by name. Removing the `Some(_) => return Err(on_err(
/// DropWalkError::Malformed))` arm in `pty_needs_drop_noting` and `drop_row`'s length check
/// makes it fail (the row was read as absent: "every argument drops", a finding).
#[test]
fn a_misaligned_drop_row_is_refused() {
    let wrong = run_case(Destructor::Struct, Some(&[true, true]), Some(&[false]));
    std::println!("drop_args misaligned: {wrong:?}");
    // Which refuses first, the drop walk or the drop's positions, is the lowering's order.
    assert!(
        matches!(
            wrong,
            Err(Refusal { form: Form::Malformed, .. })
                | Err(Refusal { form: Form::DropFactUnaligned { fact: DropFact::Args, row: 2, args: 1, .. }, .. })
        ),
        "{wrong:?}"
    );
    let wrong_strict = run_case(Destructor::Struct, Some(&[true]), Some(&[false, false]));
    std::println!("drop_strict misaligned: {wrong_strict:?}");
    assert!(
        matches!(wrong_strict, Err(Refusal { form: Form::DropFactUnaligned { fact: DropFact::Strict, row: 2, args: 1, .. }, .. })),
        "{wrong_strict:?}"
    );
}
