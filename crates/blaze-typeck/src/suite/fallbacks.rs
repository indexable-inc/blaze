//! A failure is refused by name or passed up as a `Need`, never answered by another route
//! (rule 3, "no fallback"). One test per class of fix:
//!
//! - malformed input refused: a record literal the lowering filed no schema for was given a
//!   schema built from its field names (rules/adt.rs `expr_record`, state 4), a test-only path
//!   reached in production; it is now `Malformed::NoRecordSchema` naming the literal;
//! - a user's error not passed off as blaze's: a `..` literal `{ a: 1, .. }` with no record type
//!   known (for which the lowering rightly files no schema) was `Malformed::NoRecordSchema`; it
//!   is now a finding at the literal, its written fields still checked;
//! - a `Need` passed up: a fact the world has not computed was read as "absent" (rules/
//!   capability.rs `check_adt_capabilities`: "no findings"); it is now `Stop::Need` naming the
//!   question, so the caller asks and comes back.
//!
//! ```text
//! fn h() { let r = { a: 1u8 }; }
//! #[blaze::sans_io] struct Top { inner: Mid }   struct Mid { cap: Cap }   #[blaze::capability] struct Cap { p: u32 }
//! ```

use crate::body::{Expr, IntSuffix, StructBase};
use crate::diag::DiagCode;
use crate::error::{CheckError, Malformed, Stop};
use crate::fixture::{Bb, Fx};
use crate::ids::{ExprId, ItemKey, LangItem, UintTy};
use crate::infer::InferCtx;
use crate::machine::Plant;
use crate::portable::PNode;
use crate::world::{Needs, Question, TypeAttrs};
use crate::{Outcome, check_adt_capabilities, check_with};

fn record_world() -> (Fx, ItemKey) {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unit = fx.unit();
    let h = fx.func("h", 0, &[], unit, Default::default());
    fx.finish();
    (fx, h)
}

/// `fn h() { let r = { a: 1u8 }; }` with its record schema filed (`file_schema`) or not: the
/// check's result and the literal.
fn record_case(file_schema: bool) -> (Result<Outcome<'static>, CheckError>, ExprId) {
    let (fx, h) = record_world();
    let mut b = Bb::new();
    let one = b.int(Some(IntSuffix::Uint(UintTy::U8)));
    let lit = b.record_lit(&[("a", one)], file_schema);
    let r = b.bind("r");
    let s = b.let_(r, None, lit);
    let root = b.block(&[s], None);
    let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
    let got = check_with(&b.view(h, root), &fx, &mut cx, &Needs::new_in(blaze_own::testing::heap().alloc()), Plant::None, blaze_own::testing::heap().alloc());
    (got, lit)
}

/// A record literal with no filed schema is `Malformed::NoRecordSchema` naming it; the same
/// literal with its schema checks clean (the control: the refusal is about the missing schema,
/// not the literal). Restoring the `None => self.infer_record_schema(inits)?` arm of rules/
/// adt.rs `expr_record` makes the first case check clean and fails this test.
///
/// Prints: `test suite::fallbacks::a_record_literal_without_its_schema_is_refused ... ok`
#[test]
fn a_record_literal_without_its_schema_is_refused() {
    let (filed, _) = record_case(true);
    match filed {
        Ok(Outcome::Done(c)) => assert!(c.diags.is_empty(), "the filed literal: {:?}", c.diags),
        Ok(Outcome::Need(n)) => panic!("the filed literal: the world missed {:?}", n.questions),
        Err(e) => panic!("the filed literal: {e:?}"),
    }
    let (unfiled, lit) = record_case(false);
    match unfiled {
        Err(CheckError::Malformed(Malformed::NoRecordSchema(at))) => assert_eq!(at, lit),
        Err(e) => panic!("the unfiled literal: refused as {e:?}, not NoRecordSchema"),
        Ok(_) => panic!("the unfiled literal was checked with a schema guessed from its names"),
    }
}

/// How the `..` literal of [`defaults_case`] is placed: an expression statement (no type
/// expected at all), `let r = ..;` (an undecided variable) or `let r: u8 = ..;` (a non-record).
#[derive(Clone, Copy, Debug)]
enum DefaultsAt {
    Stmt,
    Let,
    LetU8,
}

/// `fn h() { { a: [1u8, true], .. }; }` (or the `let` forms of [`DefaultsAt`]): a record
/// literal with `..` and no base, for which the ZIR conversion files no schema.
/// The check's findings as (code, start of range), sorted; the
/// literal; and the `true` (the written field's own type error).
fn defaults_case(at: DefaultsAt) -> (Result<std::vec::Vec<(DiagCode, u32)>, CheckError>, ExprId, ExprId) {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unit = fx.unit();
    let h = fx.func("h", 0, &[], unit, Default::default());
    fx.finish();
    let mut b = Bb::new();
    let one = b.int(Some(IntSuffix::Uint(UintTy::U8)));
    let yes = b.bool();
    let arr = b.array(&[one, yes]);
    let lit = b.record_lit(&[("a", arr)], false);
    match b.exprs.get_mut(lit.ix()) {
        Some(Expr::Record { base, .. }) => *base = StructBase::Defaults,
        other => panic!("record_lit made {other:?}"),
    }
    let s = match at {
        DefaultsAt::Stmt => b.semi(lit),
        DefaultsAt::Let | DefaultsAt::LetU8 => {
            let r = b.bind("r");
            let ann = matches!(at, DefaultsAt::LetU8).then(|| b.ty(PNode::Uint(UintTy::U8)));
            b.let_(r, ann, lit)
        }
    };
    let root = b.block(&[s], None);
    let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
    let got = check_with(&b.view(h, root), &fx, &mut cx, &Needs::new_in(blaze_own::testing::heap().alloc()), Plant::None, blaze_own::testing::heap().alloc());
    let got = got.map(|o| match o {
        Outcome::Done(c) => {
            let mut v: std::vec::Vec<(DiagCode, u32)> = c.diags.iter().map(|d| (d.code, d.at.start)).collect();
            v.sort_unstable();
            v
        }
        Outcome::Need(n) => panic!("{at:?}: the world missed {:?}", n.questions),
    });
    (got, lit, yes)
}

/// `{ a: [1u8, true], .. }` with no record type known is a user's error at the literal, never
/// `Malformed::NoRecordSchema` (blaze's own data is fine: the lowering rightly files no schema
/// for a `..` literal): with no type expected at all `RecordDefaultsNeedType`, with an
/// undecided `let` variable E0282 (`AnnotationsNeeded`), with `u8` expected E0308 at the
/// literal. In each, the written field's expression is still checked: `true` in a `[u8; _]`
/// array is its own E0308 at the `true`. Sending the `Defaults` literal back to state 4 (`f.b = 2; f.state
/// = 4;`) in rules/adt.rs `expr_record` makes every case `Malformed` and fails this test;
/// skipping the written fields (returning `Flow::Done` at once) loses the `true` finding.
///
/// Prints: `test suite::fallbacks::a_defaults_literal_with_no_record_type_is_a_finding ... ok`
#[test]
fn a_defaults_literal_with_no_record_type_is_a_finding() {
    for (at, want) in [
        (DefaultsAt::Stmt, DiagCode::RecordDefaultsNeedType),
        (DefaultsAt::Let, DiagCode::AnnotationsNeeded),
        (DefaultsAt::LetU8, DiagCode::Mismatch),
    ] {
        let (got, lit, yes) = defaults_case(at);
        let lit_at = lit.ix() as u32;
        let yes_at = yes.ix() as u32;
        match got {
            Ok(found) => {
                assert!(found.contains(&(want, lit_at)), "{at:?}: no {want:?} at the literal: {found:?}");
                // The second element of an array is coerced to the first's type: E0308, filed
                // as `IncompatibleArms` once a source has been pushed (machine.rs
                // `coerce_many_push`), at the element.
                assert!(
                    found.iter().any(|&(c, s)| s == yes_at && matches!(c, DiagCode::Mismatch | DiagCode::IncompatibleArms)),
                    "{at:?}: the written field was not checked: {found:?}"
                );
                assert!(
                    !found.iter().any(|&(c, _)| matches!(c, DiagCode::MissingFields | DiagCode::NoSuchFieldInit | DiagCode::NoField)),
                    "{at:?}: a field finding on an error-typed literal: {found:?}"
                );
            }
            Err(e) => panic!("{at:?}: refused as {e:?}, not a finding at the literal"),
        }
    }
}

/// A sans-IO struct whose field's type's attributes the world withholds: `Stop::Need` for
/// that question, never "no findings"; with the attributes answered the capability under
/// `inner.cap` is found (the control). Restoring `Err(Stop::Need(_)) => Ok(Vec::new_in(..))`
/// and dropping the `first_hole` check in rules/capability.rs `check_adt_capabilities`
/// makes the withheld case `Ok` and fails this test.
///
/// Prints: `test suite::fallbacks::a_withheld_fact_is_a_need_not_no_findings ... ok`
#[test]
fn a_withheld_fact_is_a_need_not_no_findings() {
    let world = |withhold: bool| {
        let mut fx = Fx::new();
        let u32_ = fx.u32();
        let cap = fx.strukt("Cap", 0, &[("p", u32_)]);
        fx.set_attrs(cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let cap_ty = fx.adt(cap, &[]);
        let mid = fx.strukt("Mid", 0, &[("cap", cap_ty)]);
        let mid_ty = fx.adt(mid, &[]);
        let top = fx.strukt("Top", 0, &[("inner", mid_ty)]);
        fx.set_attrs(top, TypeAttrs(TypeAttrs::SANS_IO));
        if withhold {
            fx.withhold(Question::Attrs(mid));
        }
        fx.finish();
        (fx, top, mid)
    };
    let (fx, top, _) = world(false);
    let alloc = blaze_own::testing::heap().alloc();
    let check = |fx: &Fx, top| {
        check_adt_capabilities(fx, top, alloc)
            .map(|v| crate::guard_nested_vec(v, alloc))
    };
    let found = check(&fx, top).expect("the answered world");
    assert_eq!(found.len(), 1, "the control finds `inner.cap`");
    let (fx, top, mid) = world(true);
    match check(&fx, top) {
        Err(Stop::Need(q)) => assert_eq!(q, Question::Attrs(mid)),
        Err(Stop::Error(e)) => panic!("refused as {e:?}, not a need"),
        Ok(f) => panic!("a withheld fact was read as an answer: {} findings", f.len()),
    }
}
