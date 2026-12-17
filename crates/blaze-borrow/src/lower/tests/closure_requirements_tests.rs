//! A closure's requirement found in its OWNER at the closure's range (the NLL RFC, "Closures":
//! what a closure's body needs among its captures' regions and cannot prove itself is proven
//! by its creator; lane B8, NEVER COMPILED when written, 2026-11-18). The requirement is given
//! as the caller gives it ([`Facts::closure_requirements`], from the closure's own flow mapped
//! through closure.rs `requirement`); the owner emits it at the closure expression.
//!
//! `fn f<'a, 'b>(a: &'a S, b: &'b S) { let c = || two(a, b); c(); }`, with the closure's
//! body needing its captured `a`'s region to be `'static` (as `let _: &'static S = a;`
//! in its body would): under RFC 2229 disjoint capture with reborrowing (`&*a`, `&*b`), the
//! closure value holds, in capture order, `*a` by reference (`&'c0 S`: position 0, with
//! `'a: 'c0`) and `*b` by reference (`&'c1 S`: position 1, with `'b: 'c1`), so the
//! requirement is `Capture(0)` outlives `'static`.
//!
//! WHY NOT `Capture(3)` outlives `Capture(1)` (the first fixture, which found nothing, rightly):
//! a shared capture of `a: &'a S` is a reborrow into the closure value's field, which is
//! covariant in the referent, so it gives only `'a: 'x1` (lib.rs `borrow`, as rustc's upvar
//! subtyping in `Rvalue::Aggregate`), and `'b: 'x3`. A requirement `'x3: 'x1` among two
//! regions bounded only from above is met by both being empty: rustc accepts that owner. A
//! requirement bites only when one end is fixed: `'static`, a universal, or a position tied
//! both ways (an invariant one, `&mut &'a S`).

use std::vec;

use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{ExprId, ItemKey, LangItem, Mutbl, Name, PTy};
use blaze_typeck::regions::Region;

use crate::lower::{AdtFacts, CalleeFacts, Facts, Need, Plant, Requirement};
use super::region_fixture::{Decls, FnHead, P0, P1, findings};

struct ClosureFacts(ExprId, &'static [Requirement]);

impl crate::lower::LowerFacts for ClosureFacts {}

impl Facts for ClosureFacts {
    // Every other fact not known here, written out: `Facts` has no default answer.
    fn regions(&self) -> &dyn crate::lower::RegionFacts {
        &crate::lower::NoRegions
    }
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> {
        None
    }
    fn adt_variances(&self, _: blaze_typeck::ItemKey) -> Option<&[crate::lower::Variance]> {
        None
    }
    fn implied_bounds(&self) -> Option<(&[(u32, crate::lower::Region)], &[(crate::lower::Region, crate::lower::Region)])> {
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
    fn closure_requirements(&self, closure: ExprId) -> &[crate::lower::Requirement] {
        if closure == self.0 { self.1 } else { &[] }
    }
    fn async_bodies_checked(&self) -> bool {
        false
    }
    fn is_future(&self, _: blaze_typeck::PTy) -> Option<bool> {
        None
    }
    fn shape(&self, _: blaze_typeck::ItemKey) -> Option<crate::lower::Shape<'_>> {
        None
    }
    fn object_trait_lifetimes(&self, _: blaze_typeck::ItemKey) -> Option<bool> {
        None
    }
    fn call_bounds(&self, _: blaze_typeck::ItemKey) -> Option<crate::lower::CallBounds<'_>> {
        None
    }
    fn trait_lifetimes(&self, _: blaze_typeck::ItemKey) -> Option<u32> {
        None
    }
    fn alias_lifetimes(&self, _: blaze_typeck::ItemKey, _: blaze_typeck::Name) -> Option<u32> {
        None
    }
    fn ties(&self, _: blaze_typeck::ItemKey) -> Option<crate::lower::Ties<'_>> {
        None
    }
    fn field_param(&self, _: blaze_typeck::ItemKey, _: u32, _: u32) -> Option<u32> {
        None
    }
    fn field_lead(&self, _: blaze_typeck::ItemKey, _: u32, _: u32) -> Option<crate::lower::FieldLead> {
        None
    }
    fn field_regions(&self, _: blaze_typeck::ItemKey, _: u32, _: u32) -> Option<&[crate::lower::FieldRegion]> {
        None
    }
    fn copy_args(&self, _: blaze_typeck::ItemKey) -> Option<&[bool]> {
        None
    }
    fn adt(&self, _: ItemKey) -> Option<AdtFacts> {
        Some(AdtFacts { copy: false, drop_impl: false, needs_drop: true, lifetimes: 0, union: false, is_enum: false, is_box: false })
    }
    fn drop_args(&self, _: ItemKey) -> Option<&[bool]> {
        Some(&[])
    }
    fn inst_needs_drop(&self, _: PTy) -> Option<bool> {
        Some(true)
    }
    fn drop_strict(&self, _: ItemKey) -> Option<&[bool]> {
        Some(&[])
    }
    fn drop_lifetimes(&self, _: ItemKey) -> Option<&[bool]> {
        Some(&[])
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
    fn param_copy(&self, _: u32) -> bool {
        false
    }
}

fn world() -> (Fx, PTy, PTy, ItemKey, ItemKey) {
    let mut fx = Fx::new();
    let copy = fx.tr("Copy", 1, vec![], &[]);
    fx.lang(LangItem::Copy, copy);
    let s = fx.strukt("S", 0, &[]);
    let st = fx.adt(s, &[]);
    let rs = fx.r(Mutbl::Not, st);
    let unit = fx.unit();
    // core's `impl<T: ?Sized> Copy for &T {}` (core/src/marker.rs): the solver holds no builtin
    // `Copy` for a shared reference (blaze-solve builtin.rs `step_copy_clone`, as rustc's
    // `instantiate_constituent_tys_for_copy_clone_trait`: "impls in core"), so without it a
    // closure's by-value use of `a: &S` was a move and the capture by value, not by
    // reference (B12, the fix of closure_requirements_tests' `Malformed`: the requirement's
    // `Capture(3)` past a two-position closure value). `T: Sized` is implied by the fixture;
    // every `T` here is sized.
    let p0 = fx.param(0);
    let ref_t = fx.r(Mutbl::Not, p0);
    let _ = fx.imp("impl<T: ?Sized> Copy for &T {}", 1, ref_t, Some((copy, &[])), &[], vec![]);
    let two = fx.func("two", 0, &[rs, rs], unit, vec![]);
    let owner = fx.func("f", 0, &[rs, rs], unit, vec![]);
    fx.finish();
    (fx, rs, unit, two, owner)
}

/// The captured `a`'s region outlives `'static` (the module doc).
const A_STATIC: [Requirement; 1] = [Requirement { from: Need::Capture(0), into: Need::Static }];

/// The owner `fn f<'a, 'b>(..)` cannot prove `'a: 'static`: `UnprovenOutlives` at the
/// closure's range (rustc: "lifetime may not live long enough", pointing at the closure). Its
/// positive, `fn f<'b>(a: &'static S, ..)`, gives it: no finding. CONTROL (rule 23):
/// `Plant::NoRequirements` drops the emitted requirement and the negative is accepted.
/// Prints: `requirement unstated: ["borrow UnprovenOutlives .. span: Span { lo: L, hi: H } ..`
/// (`L..H` the closure's range), `requirement stated: []` and `requirement unstated, planted
/// NoRequirements: []`.
#[test]
fn a_closure_requirement_is_the_owners_finding_at_the_closure() {
    let (fx, rs, unit, two, f) = world();
    // `fn two(_: &S, _: &S)`: two elided input lifetimes `P0`, `P1`, both late-bound.
    let two_head = FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rs, rs], output: unit, slots: &[P0, P1] };
    // `fn f<'a, 'b>(a: &'a S, b: &'b S)`: `'a` is `P0`, `'b` `P1`, both late-bound (in the
    // inputs, named by no bound): `[P0, P1]`.
    let unstated = FnHead { lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rs, rs], output: unit, slots: &[P0, P1] };
    // `fn f<'b>(a: &'static S, b: &'b S)`: `'b` is `P0`, late-bound: `[Static, P0]`.
    let stated_head = FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[rs, rs], output: unit, slots: &[Region::Static, P0] };
    for (_text, head, stated) in [
        ("fn f<'a, 'b>(a: &'a S, b: &'b S) { let c = || two(a, b); c(); }", unstated, false),
        ("fn f<'b>(a: &'static S, b: &'b S) { let c = || two(a, b); c(); }", stated_head, true),
    ] {
        let mut b = Bb::new();
        let (pa, pb) = (b.param("a"), b.param("b"));
        let callee = b.path(&["two"]);
        let (la, lb) = (b.local(pa), b.local(pb));
        let inner = b.call(callee, &[la, lb]);
        let cl = b.closure(&[], inner);
        let pc = b.bind("c");
        let st1 = b.let_(pc, None, cl);
        let lc = b.local(pc);
        let call = b.call(lc, &[]);
        let st2 = b.semi(call);
        let root = b.block(&[st1, st2], None);
        let facts = ClosureFacts(cl, &A_STATIC);
        let mut heads = Decls::new();
        heads.func(two, two_head);
        heads.func(f, head);
        let got = findings(&fx, &b, f, root, &facts, &heads, Plant::None);
        std::println!("requirement {}: {got:?}", if stated { "stated" } else { "unstated" });
        let got = crate::must_ok(got, "lowered");
        if stated {
            assert!(got.is_empty(), "{got:?}");
            continue;
        }
        let range = crate::lower::range_of(&b.view(f, root), cl);
        let mut at: blaze_own::FixedString<64> = blaze_own::FixedString::new();
        crate::must_ok(
            core::fmt::Write::write_fmt(&mut at, format_args!("span: Span {{ lo: {}, hi: {} }}", range.start, range.end)),
            "fits",
        );
        let at = crate::must_ok(at.text(), "fits");
        assert!(got.iter().any(|l| l.starts_with("borrow UnprovenOutlives") && l.contains(at)), "{got:?}; the closure at {at}");
        let planted = findings(&fx, &b, f, root, &facts, &heads, Plant::NoRequirements);
        std::println!("requirement unstated, planted NoRequirements: {planted:?}");
        assert!(planted.as_ref().is_ok_and(|p| p.is_empty()), "{planted:?}");
    }
}

/// The inferred input of `|x| x` may be shorter than both arguments. Equating
/// each argument with it forces two unrelated owner lifetimes to coincide.
#[test]
fn repeated_calls_can_shorten_independent_references() {
    let (fx, rs, unit, _, owner) = world();
    let mut b = Bb::new();
    let a = b.param("a");
    let other = b.param("b");
    let x = b.bind("x");
    let body = b.local(x);
    let closure = b.closure(&[x], body);
    let id = b.bind("id");
    let mut stmts = vec![b.let_(id, None, closure)];
    for binding in [a, other] {
        let callee = b.local(id);
        let arg = b.local(binding);
        let call = b.call(callee, &[arg]);
        stmts.push(b.semi(call));
    }
    let root = b.block(&stmts, None);
    let mut heads = Decls::new();
    heads.func(owner, FnHead {
        lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &[rs, rs], output: unit, slots: &[P0, P1],
    });
    const ID: [Requirement; 1] = [Requirement { from: Need::Sig(0), into: Need::Sig(1) }];
    let facts = ClosureFacts(closure, &ID);
    let got = crate::must_ok(findings(&fx, &b, owner, root, &facts, &heads, Plant::None), "direct calls");
    assert!(got.is_empty(), "{got:?}");
    let invariant = crate::must_ok(findings(&fx, &b, owner, root, &facts, &heads, Plant::NoVariance), "control");
    assert!(invariant.iter().any(|line| line.contains("UnprovenOutlives")), "{invariant:?}");
}

/// A closure under `&Rows<Map<I, F>>` may require a proof even when the object
/// trait has no arguments. An unmet signature requirement must still stop erasure.
#[test]
fn only_signature_requirements_force_an_impl_proof_for_wrapped_closures() {
    use crate::lower::{Form, Lower, one_call::Production};
    use super::region_fixture::{alloc, checked};
    use blaze_typeck::PNode;

    let (fx, _, _, _, owner) = world();
    let mut b = Bb::new();
    let p = b.param("a");
    let _second = b.param("b");
    let a = b.local(p);
    let closure = b.closure(&[], a);
    let stmt = b.semi(closure);
    let root = b.block(&[stmt], None);
    let view = b.view(owner, root);
    let mut ck = checked(&fx, &view);
    let f = ck.expr_ty[closure.ix()];
    let iter = ck.expr_ty[a.ix()];
    let args = crate::must_ok(ck.types.intern_list(&[iter, f]), "map arguments");
    let map = crate::must_ok(ck.types.intern(PNode::Adt(ItemKey(11), args)), "map");
    let args = crate::must_ok(ck.types.intern_list(&[map]), "rows argument");
    let rows = crate::must_ok(ck.types.intern(PNode::Adt(ItemKey(12), args)), "rows");
    let borrowed = crate::must_ok(ck.types.intern(PNode::Ref(Mutbl::Not, rows)), "borrow");
    let out = crate::must_ok(ck.types.intern(PNode::OutRef(rows)), "out reference");
    const RETURN: [Requirement; 1] = [Requirement { from: Need::Capture(0), into: Need::Sig(0) }];
    for (needs, proof) in [(&RETURN, true), (&A_STATIC, false)] {
        let facts = ClosureFacts(closure, needs);
        let lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
        assert_eq!(lower.needs_closure_sig_tie(borrowed, closure), Ok(proof));
        assert_eq!(lower.needs_closure_sig_tie(out, closure), Ok(proof));
        let result = lower.closure_sig_kept(borrowed, closure);
        if proof {
            assert_eq!(crate::must_err(result, "unproved erasure").form, Form::ClosureSigErased);
        } else {
            crate::must_ok(result, "a capture-only obligation is already emitted at construction");
        }
    }
}
