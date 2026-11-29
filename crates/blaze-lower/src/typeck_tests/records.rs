// Test code (under typeck_tests.rs), said here so the file alone reads as such.
#![cfg(test)]
//! Structural record literals (`#![blaze::records]`; docs/v2/plan/design/records.md) and the
//! schema `to_typeck` files for each (`TypeckBody::record_expr_schemas`). blaze-typeck builds
//! no schema of its own: a literal it types from its own fields (rules/adt.rs `expr_record`,
//! state 4) without a filed one is `Malformed::NoRecordSchema` (commit fd450f5fac deleted the
//! schema it used to guess from the names). So a literal with no base files its schema, every
//! place an expression can be (nested, a closure's body, an inline `const`), and a literal
//! with a base files none: `{ a: 9, ..base }` is the base's type, `{ a: 1, .. }` and `{ .. }`
//! the expected record type's.
//!
//! CONTROLS (the coordinator runs them), all in crates/blaze-lower/src/typeck.rs, `Conv::expr`'s
//! `Expr::Record` arm:
//! - delete `self.out.record_expr_schemas.push((e, schema));`: `each_literal_with_no_base_files_its_schema`
//!   fails on the first literal ("filed nothing"), and `literals_with_no_base_check_from_text`
//!   fails with `Malformed(NoRecordSchema(..))`;
//! - delete `named.sort_by(..)`: the `{ d: 4u8, c: 3u8 }` row is filed in written order and
//!   `each_literal_with_no_base_files_its_schema` fails on it;
//! - delete the `self.tys.register_record_schema(..)` statement: the same test panics "its names
//!   are not registered";
//! - change `if matches!(base, tc::StructBase::None) {` to `if true {`:
//!   `a_literal_with_a_base_files_no_schema` fails on `{ a: 9u8, ..r }`.
//!
//! `a_defaults_literal_with_no_record_type_is_e0282` pins blaze-typeck's rules/adt.rs
//! `expr_record`, state 0: a `..` literal with no expected record type is a finding at the
//! literal (here the `let`'s undecided variable, E0282), never `Malformed(NoRecordSchema(..))`
//! (blaze-typeck suite/fallbacks.rs covers the no-type and non-record cases).

use std::string::String;
use std::vec::Vec as StdVec;

use blaze_typeck::fixture::Fx;
use blaze_typeck::{DiagCode, InferCtx, ItemKey, LangItem, Name, Needs, Outcome, PortableTys, check};

use super::{NoCfg, NoTypes, findings};
use crate::Edition;
use crate::form::{Expr, ExprId};
use crate::typeck::to_typeck;

/// Each record literal of `text`, lowered under `#![blaze::records]` and converted: its text
/// (whitespace folded) and the field names its filed schema registers, in the schema's order,
/// or `None` when no schema was filed for it. Also asserts the rows ascend by id (blaze-typeck
/// reads them by binary search) and each filed schema's names are registered.
fn filed(text: &str) -> StdVec<(String, Option<StdVec<Name>>)> {
    let h = blaze_own::testing::heap();
    let alloc = h.alloc();
    let lowered = crate::lower_body_with_extensions(text, Edition::E2024, parser::Extensions::RECORDS, &mut NoCfg, &mut crate::NoModule, alloc)
        .unwrap_or_else(|need| panic!("{text}: needs {:?}", need.atoms));
    let view = lowered.view();
    assert!(view.unhandled.is_empty(), "{text}: unhandled forms");
    let mut tys = PortableTys::new_in(alloc);
    let body = to_typeck(&view, ItemKey(1), &mut tys, &mut NoTypes, alloc).unwrap_or_else(|e| panic!("to_typeck refused {e:?} in\n{text}"));
    let rows = &body.record_expr_schemas[..];
    assert!(rows.windows(2).all(|w| w[0].0.0 < w[1].0.0), "{text}: rows not ascending by id");
    let names = tys.view();
    let mut out = StdVec::new();
    for i in 0..view.exprs.len() {
        let id = ExprId(u32::try_from(i).expect("an expression id"));
        if !matches!(view.expr(id), Ok(Expr::Record { .. })) {
            continue;
        }
        let r = body.expr_ranges[i];
        let src: String = text[r.start as usize..r.end as usize].split_whitespace().collect::<StdVec<_>>().join(" ");
        let fields = rows.iter().find(|&&(e, _)| e.0 == id.0).map(|&(_, schema)| {
            names.record_names(schema).unwrap_or_else(|| panic!("{src}: a schema filed but its names are not registered")).to_vec()
        });
        out.push((src, fields));
    }
    out
}

fn names(of: &[&str]) -> Option<StdVec<Name>> {
    Some(of.iter().map(|t| Name::of(t)).collect())
}

/// A literal with no base files the schema of the fields it writes, sorted by name: plain,
/// written out of order, nested (both levels), as a closure's body, and inside an inline
/// `const` block. Each is a node of the one body, converted by `Conv::expr` in id order, as
/// a const item's initializer is when the const is the owner.
///
/// Prints: `test typeck_tests::records::each_literal_with_no_base_files_its_schema ... ok`
#[test]
fn each_literal_with_no_base_files_its_schema() {
    let text = "fn h() {
    let p = { a: 1u8 };
    let q = { d: 4u8, c: 3u8 };
    let n = { b: { e: 5u8 } };
    let f = || { g: 6u8 };
    let k = const { { m: 7u8 } };
}";
    let got = filed(text);
    let want: StdVec<(String, Option<StdVec<Name>>)> = std::vec![
        ("{ a: 1u8 }".into(), names(&["a"])),
        ("{ d: 4u8, c: 3u8 }".into(), names(&["c", "d"])),
        ("{ e: 5u8 }".into(), names(&["e"])),
        ("{ b: { e: 5u8 } }".into(), names(&["b"])),
        ("{ g: 6u8 }".into(), names(&["g"])),
        ("{ m: 7u8 }".into(), names(&["m"])),
    ];
    for (w, g) in want.iter().zip(got.iter()) {
        assert!(g.1.is_some(), "{}: filed nothing", g.0);
        assert_eq!(g, w);
    }
    assert_eq!(got.len(), want.len(), "the literals: {got:?}");
}

/// A literal with a base files no schema: its type is the base's record type
/// (`{ a: 9u8, ..r }`) or the expected record type's, whose unwritten fields take their
/// defaults (`{ a: 1u8, .. }`, `{ .. }`). A schema of the written names would be a subset of
/// that type's, and checking the literal by it would quietly drop the `..`.
///
/// Prints: `test typeck_tests::records::a_literal_with_a_base_files_no_schema ... ok`
#[test]
fn a_literal_with_a_base_files_no_schema() {
    let text = "fn h() {
    let r = { a: 1u8, b: 2u8 };
    let u = { a: 9u8, ..r };
    let d = { a: 1u8, .. };
    let all = { .. };
}";
    let want: StdVec<(String, Option<StdVec<Name>>)> = std::vec![
        ("{ a: 1u8, b: 2u8 }".into(), names(&["a", "b"])),
        ("{ a: 9u8, ..r }".into(), None),
        ("{ a: 1u8, .. }".into(), None),
        ("{ .. }".into(), None),
    ];
    assert_eq!(filed(text), want);
}

/// `fn h()`, with `Sized` its lang item.
fn world() -> (Fx, ItemKey) {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, StdVec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unit = fx.unit();
    let h = fx.func("h", 0, &[], unit, StdVec::new());
    fx.finish();
    (fx, h)
}

/// `text` lowered under `#![blaze::records]`, converted and checked as `h` of [`world`]:
/// the check's result (`Err` is the checker's refusal, e.g. `Malformed`).
fn check_records(text: &str, run: &mut dyn FnMut(Result<&blaze_typeck::Checked<'_>, blaze_typeck::CheckError>)) {
    let h = blaze_own::testing::heap();
    let alloc = h.alloc();
    let (fx, owner) = world();
    let lowered = crate::lower_body_with_extensions(text, Edition::E2024, parser::Extensions::RECORDS, &mut NoCfg, &mut crate::NoModule, alloc)
        .unwrap_or_else(|need| panic!("{text}: needs {:?}", need.atoms));
    let view = lowered.view();
    let mut tys = PortableTys::new_in(alloc);
    let body = to_typeck(&view, owner, &mut tys, &mut NoTypes, alloc).unwrap_or_else(|e| panic!("to_typeck refused {e:?} in\n{text}"));
    let bv = body.view(tys.view());
    let mut cx = InferCtx::new_in(alloc);
    match check(&bv, &fx, &mut cx, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(c)) => run(Ok(&c)),
        Ok(Outcome::Need(n)) => panic!("{text}: the world missed {:?}", n.questions),
        Err(e) => run(Err(e)),
    }
}

/// The filed schemas are the ones the checker reads: plain, out-of-order and nested literals
/// check clean from text, with no `Malformed::NoRecordSchema` (the end-to-end control of
/// `each_literal_with_no_base_files_its_schema`).
///
/// Prints: `test typeck_tests::records::literals_with_no_base_check_from_text ... ok`
#[test]
fn literals_with_no_base_check_from_text() {
    let text = "fn h() {
    let p = { a: 1u8 };
    let q = { d: 4u8, c: 3u8 };
    let n = { b: { e: 5u8 } };
}";
    check_records(text, &mut |got| match got {
        Ok(c) => assert!(c.diags.is_empty(), "diagnostics {:?}", c.diags),
        Err(e) => panic!("refused {e:?}"),
    });
}

/// `{ a: 1u8, .. }` with no record type expected is ill-formed (records.md, "Values": it
/// "need[s] a known expected record type and say[s] so"): a user's error at the literal,
/// E0282 (`AnnotationsNeeded`: `d`'s type is an undecided variable, the literal's expected
/// type), never `Malformed` (which says blaze's own data is broken).
///
/// Prints: `test typeck_tests::records::a_defaults_literal_with_no_record_type_is_e0282 ... ok`
#[test]
fn a_defaults_literal_with_no_record_type_is_e0282() {
    let text = "fn h() {
    let d = { a: 1u8, .. };
}";
    check_records(text, &mut |got| match got {
        Ok(c) => assert_eq!(findings(text, c), [(DiagCode::AnnotationsNeeded, "{ a: 1u8, .. }")]),
        Err(e) => panic!("refused {e:?}, not a finding at the literal"),
    });
}
