//! A failure is refused by name or passed up as a `Need`, never answered by another route
//! (rule 3, "no fallback"). One test per class of fix:
//!
//! - malformed input refused: a record literal the lowering filed no schema for was given a
//!   schema built from its field names (rules/adt.rs `expr_record`, state 4), a test-only path
//!   reached in production; it is now `Malformed::NoRecordSchema` naming the literal;
//! - a `Need` passed up: a fact the world has not computed was read as "absent" (rules/
//!   capability.rs `check_adt_capabilities`: "no findings"); it is now `Stop::Need` naming the
//!   question, so the caller asks and comes back.
//!
//! ```text
//! fn h() { let r = { a: 1u8 }; }
//! #[blaze::sans_io] struct Top { inner: Mid }   struct Mid { cap: Cap }   #[blaze::capability] struct Cap { p: u32 }
//! ```

use blaze_own::Alloc;

use crate::body::IntSuffix;
use crate::error::{CheckError, Malformed, Stop};
use crate::fixture::{Bb, Fx};
use crate::ids::{ExprId, ItemKey, LangItem, UintTy};
use crate::infer::InferCtx;
use crate::machine::Plant;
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
    let mut cx = InferCtx::new_in(Alloc::global());
    let got = check_with(&b.view(h, root), &fx, &mut cx, &Needs::new_in(Alloc::global()), Plant::None, Alloc::global());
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
    let found = check_adt_capabilities(&fx, top, Alloc::global()).expect("the answered world");
    assert_eq!(found.len(), 1, "the control finds `inner.cap`");
    let (fx, top, mid) = world(true);
    match check_adt_capabilities(&fx, top, Alloc::global()) {
        Err(Stop::Need(q)) => assert_eq!(q, Question::Attrs(mid)),
        Err(Stop::Error(e)) => panic!("refused as {e:?}, not a need"),
        Ok(f) => panic!("a withheld fact was read as an answer: {} findings", f.len()),
    }
}
