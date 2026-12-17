//! Piece storage-end-loans (SOUNDNESS): a local's storage ends at the end of its scope, and a
//! parameter's at the function's end, WHATEVER ITS TYPE; the end invalidates every loan of that
//! place still live; `needs_drop` decides only whether a `Drop` runs there.
//!
//! The program: `fn keep(x: &'static S) {}` and `fn f(s: S) { keep(&s); }`, `S` with no drop
//! glue. The Reference, "Lifetime bounds": `'static` "outlives all other lifetimes", so the
//! borrow of `s` must live for ever; "Function parameters" / "Temporary scopes" ("Function
//! parameters are dropped after the function body", "the entire function body scope"): `s`'s
//! storage ends when `f` returns, drop glue or not. E0597 ("borrowed value does not live long
//! enough", `borrow Invalidated` here) at that end.
//!
//! Before the fix (lib.rs `exit_drops`), a PARAMETER got a `Drop` only when its type needs one,
//! and NO `StorageDead`: with `S` not `Drop`, nothing ended `s`, and the program was ACCEPTED. A
//! `let` local got its `StorageDead` from `drop_local` whatever its type (so the `let` case is
//! expected to be found already; the run before the fix says).
//! CONTROL (rule 23): `Plant::StorageEndTiedToDrop` (storage ends only where a drop runs, the
//! form before the fix and its generalization to `let`) accepts all three.

use std::format;
use std::string::String;
use std::vec;

use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::regions::{Arity, Count};
use blaze_typeck::{ExprId, ItemKey, Mutbl, Name, PTy};

use crate::lower::{AdtFacts, CalleeFacts, Facts, Plant, Refusal, Region};
use super::region_fixture::{self, Decls, FnHead};

/// The head records of the world's fns (D148), declared with the shared fixture and laid in
/// the checked record's own table (region_fixture.rs `run`): the toy's one ADT, `S`, declares
/// no lifetime.
struct Heads(Decls);

impl Heads {
    /// `item`'s head: `count` lifetimes, all late-bound (none is in a bound), its column over
    /// `fn(io[..last]) -> io[last]` `slots`.
    fn add(&mut self, _fx: &mut Fx, item: ItemKey, count: u32, io: &[PTy], slots: &[Region]) {
        let Some((&output, inputs)) = io.split_last() else { panic!("{item:?}: a head has an output") };
        let late: vec::Vec<u32> = (0..count).collect();
        self.0.func(item, FnHead { lifetimes: count, late: &late, outlives: &[], inputs, output, slots });
    }
}

/// `S` has no drop glue; `copy`: it is `Copy` too. Heads from their region records; `keep`
/// writes `'static`.
struct World {
    copy: bool,
    keep: ItemKey,
    heads: Heads,
}

impl crate::lower::LowerFacts for World {}

impl Facts for World {
    // Every other fact not known here, written out: `Facts` has no default answer.
    fn regions(&self) -> &dyn crate::lower::RegionFacts {
        &crate::lower::NoRegions
    }
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> {
        None
    }
    fn adt_variances(&self, item: ItemKey) -> Option<&[crate::lower::Variance]> {
        match self.heads.0.adt_lifetimes(item) {
            Count::Known(1) => Some(&[crate::lower::Variance::Co]),
            Count::Known(_) | Count::NotKnown => None,
        }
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
        false
    }
    fn closure_requirements(&self, _: blaze_typeck::ExprId) -> &[crate::lower::Requirement] {
        &[]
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
    fn adt(&self, item: ItemKey) -> Option<AdtFacts> {
        let Count::Known(lifetimes) = self.heads.0.adt_lifetimes(item) else { return None };
        Some(AdtFacts { copy: self.copy, drop_impl: false, needs_drop: false, lifetimes, union: false, is_enum: false, is_box: false })
    }
    fn callee(&self, k: ItemKey) -> Option<CalleeFacts> {
        Some(CalleeFacts { writes_lifetimes: k == self.keep, self_ref: false, c_variadic: false })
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

/// The findings of one body, the heads laid into the checked record's own table.
fn run(fx: &Fx, b: &Bb, owner: ItemKey, root: ExprId, facts: &World, plant: Plant) -> Result<vec::Vec<String>, Refusal> {
    region_fixture::run(fx, &b.view(owner, root), facts, &facts.heads.0, plant).map(|r| r.lines)
}

/// The three bodies, each of owner `f(t: S)` or `f(s: S)`:
/// - `param`: `fn f(s: S) { keep(&s); }`;
/// - `let`: `fn f(t: S) { let s = t; keep(&s); }`;
/// - `fine`: `fn f(s: S) { look(&s); }` with `fn look(x: &S) {}`: no finding (the parameter's
///   storage end does not invalidate a loan no live origin holds).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Body {
    Param,
    Let,
    Fine,
}

/// The findings of `body` with `S` `Copy` or not, under `plant`.
fn findings(body: Body, copy: bool, plant: Plant) -> Result<vec::Vec<String>, Refusal> {
    let mut fx = Fx::new();
    let s = fx.strukt("S", 0, &[]);
    let st = fx.adt(s, &[]);
    let rs = fx.r(Mutbl::Not, st);
    let unit = fx.unit();
    let keep = fx.func("keep", 0, &[rs], unit, vec![]);
    let look = fx.func("look", 0, &[rs], unit, vec![]);
    let f = fx.func("f", 0, &[st], unit, vec![]);
    fx.finish();
    // `fn keep(x: &'static S)`: `['static]`; `fn look(x: &S)`: one elided input lifetime,
    // `Param(0)`; `fn f(s: S)` (or `t: S`): no lifetime.
    let mut heads = Heads(Decls::new());
    heads.add(&mut fx, keep, 0, &[rs, unit], &[Region::Static]);
    heads.add(&mut fx, look, 1, &[rs, unit], &[Region::Param(0)]);
    heads.add(&mut fx, f, 0, &[st, unit], &[]);
    let w = World { copy, keep, heads };
    let mut b = Bb::new();
    let callee = b.path(&[if body == Body::Fine { "look" } else { "keep" }]);
    let root = match body {
        Body::Param | Body::Fine => {
            let ps = b.param("s");
            let ls = b.local(ps);
            let bor = b.borrow(Mutbl::Not, ls);
            let call = b.call(callee, &[bor]);
            let st1 = b.semi(call);
            b.block(&[st1], None)
        }
        Body::Let => {
            let pt = b.param("t");
            let vs = b.bind("s");
            let lt = b.local(pt);
            let st1 = b.let_(vs, None, lt);
            let ls = b.local(vs);
            let bor = b.borrow(Mutbl::Not, ls);
            let call = b.call(callee, &[bor]);
            let st2 = b.semi(call);
            b.block(&[st1, st2], None)
        }
    };
    run(&fx, &b, f, root, &w, plant)
}

fn found(got: &Result<vec::Vec<String>, Refusal>) -> bool {
    matches!(got, Ok(lines) if lines.iter().any(|l| l.starts_with("borrow Invalidated")))
}

#[test]
fn stored_format_args_extend_the_argument_only_in_extending_contexts() {
    use blaze_typeck::{Edition, FmtTrait, LangItem};
    let mut fx = Fx::new();
    let display = fx.tr("Display", 1, vec![], &[]);
    fx.lang(LangItem::FmtDisplay, display);
    let arguments = fx.strukt("Arguments", 0, &[]);
    fx.lang(LangItem::FormatArguments, arguments);
    let args_ty = fx.adt(arguments, &[]);
    let byte = fx.u8();
    fx.imp("impl Display for u8", 0, byte, Some((display, &[])), &[], vec![]);
    let unit = fx.unit();
    let make = fx.func("make", 0, &[], byte, vec![]);
    let pass = fx.func("pass", 0, &[args_ty], args_ty, vec![]);
    let owner = fx.func("caller", 0, &[], unit, vec![]);
    fx.finish();
    let mut heads = Heads(Decls::new());
    heads.0.adt(arguments, 1);
    heads.add(&mut fx, make, 0, &[byte], &[]);
    heads.add(&mut fx, pass, 1, &[args_ty, args_ty], &[Region::Param(0), Region::Param(0)]);
    heads.add(&mut fx, owner, 0, &[unit], &[]);
    let facts = World { copy: true, keep: pass, heads };
    for edition in [Edition::E2018, Edition::E2021, Edition::E2024] {
        for direct in [true, false] {
            let mut b = Bb::new();
            b.body_edition(edition);
            let maker = b.path(&["make"]);
            let value = b.call(maker, &[]);
            let args = b.format_args(&[value], &[(0, FmtTrait::Display)]);
            let init = if direct {
                args
            } else {
                let callee = b.path(&["pass"]);
                b.call(callee, &[args])
            };
            let binding = b.bind("saved");
            let save = b.let_(binding, None, init);
            let saved = b.local(binding);
            let read = b.semi(saved);
            let root = b.block(&[save, read], None);
            let got = run(&fx, &b, owner, root, &facts, Plant::None);
            if direct {
                assert_eq!(got, Ok(vec::Vec::new()), "{edition:?}");
            } else {
                assert!(found(&got), "{edition:?} pass cannot extend make(): {got:?}");
            }
        }
    }
}

#[test]
fn parentheses_cannot_delay_storage_end_past_a_tail_call() {
    let mut fx = Fx::new();
    let byte = fx.u8();
    let arg = fx.r(Mutbl::Not, byte);
    let unit = fx.unit();
    let look = fx.func("look", 0, &[arg], unit, vec![]);
    let owner = fx.func("caller", 0, &[arg], unit, vec![]);
    fx.finish();
    let mut heads = Heads(Decls::new());
    for f in [owner, look] {
        heads.add(&mut fx, f, 1, &[arg, unit], &[Region::Param(0)]);
    }
    let facts = World { copy: true, keep: owner, heads };
    for (tail, depth) in [(false, 40), (true, 0), (true, 40)] {
        let mut b = Bb::new();
        b.param("_unused");
        let local = b.bind("x");
        let byte = b.int(Some(blaze_typeck::IntSuffix::Uint(blaze_typeck::UintTy::U8)));
        let init = b.let_(local, None, byte);
        let callee = b.path(&["look"]);
        let x = b.local(local);
        let arg = b.borrow(Mutbl::Not, x);
        let mut value = b.call(callee, &[arg]);
        for _ in 0..depth {
            let paren = b.deref_expr(value);
            b.exprs[crate::index32(paren.0)] = blaze_typeck::Expr::Paren(value);
            value = paren;
        }
        let result = if tail { b.become_(value) } else { value };
        let root = b.block(&[init], Some(result));
        let got = run(&fx, &b, owner, root, &facts, Plant::None);
        if tail {
            assert!(found(&got), "tail call borrowed a dead local at depth {depth}: {got:?}");
        } else {
            assert_eq!(got, Ok(vec::Vec::new()));
        }
    }
}

/// Prints, one line per case, `storage_end <case> copy <bool>: [..]`; each of `param`, `let`
/// (S not `Copy`) and `param` with S `Copy` gives `["borrow Invalidated ..`; `fine` gives `[]`.
/// The CONTROL lines `.. planted: []` follow (storage ended only where a drop runs).
#[test]
fn a_local_s_storage_end_invalidates_its_static_loan_whatever_its_type() {
    let mut missed = vec::Vec::new();
    for (body, copy) in [(Body::Param, false), (Body::Let, false), (Body::Param, true), (Body::Let, true)] {
        let got = findings(body, copy, Plant::None);
        std::println!("storage_end {body:?} copy {copy}: {got:?}");
        if !found(&got) {
            missed.push(format!("{body:?} copy {copy}"));
        }
    }
    for copy in [false, true] {
        let got = findings(Body::Fine, copy, Plant::None);
        std::println!("storage_end Fine copy {copy}: {got:?}");
        assert_eq!(got, Ok(vec::Vec::new()), "a loan no live origin holds is not invalidated by the end of `s`");
    }
    assert!(missed.is_empty(), "E0597 missed: {missed:?}");
    for (body, copy) in [(Body::Param, false), (Body::Let, false), (Body::Param, true)] {
        let got = findings(body, copy, Plant::StorageEndTiedToDrop);
        std::println!("storage_end {body:?} copy {copy} planted: {got:?}");
        assert!(!found(&got), "the control accepts: {got:?}");
    }
}
