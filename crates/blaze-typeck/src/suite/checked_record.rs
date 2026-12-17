//! The checked-body record (src/checked_record.rs, D163 R1) round-trips (rule 26).
//!
//! Every clean body the suite checks goes through [`round_trips`] from `check_body`, the
//! suite's one entry: its record decodes, the decoded record re-encodes to equal bytes, its
//! columns equal the check's, and the record of the check's second run (the stop strategy)
//! has equal bytes (two checks of one body encode equal). The tests here are the controls:
//! each removes what the property depends on and watches it fail.

use blaze_own::Alloc;

use super::prim_case;
use crate::checked_record::{CheckedRecord, CheckedRecordError, Col, decode, encode};
use crate::columns::Checked;
use crate::ids::{ExprId, LangItem};
use crate::portable::PTy;

/// The columns the record holds, equal between `a` and `b` (what `same_result` compares, less
/// the columns the record leaves out); the first column that differs, by name.
fn differs(a: &Checked<'_>, b: &Checked<'_>) -> Option<&'static str> {
    let same = [
        ("types", a.types == b.types),
        ("expr_ty", a.expr_ty == b.expr_ty),
        ("pat_ty", a.pat_ty == b.pat_ty),
        ("local_ty", a.local_ty == b.local_ty),
        ("adjusts", a.adjusts.column::<0>() == b.adjusts.column::<0>() && a.adjusts.column::<1>() == b.adjusts.column::<1>() && a.adjusts.column::<2>() == b.adjusts.column::<2>()),
        ("callees", a.callees.column::<0>() == b.callees.column::<0>() && a.callees.column::<1>() == b.callees.column::<1>() && a.callees.column::<2>() == b.callees.column::<2>()),
        ("expr_defs", a.expr_defs.column::<0>() == b.expr_defs.column::<0>() && a.expr_defs.column::<1>() == b.expr_defs.column::<1>()),
        ("const_args", a.const_args.column::<0>() == b.const_args.column::<0>() && a.const_args.column::<1>() == b.const_args.column::<1>()),
        ("pat_const_args", a.pat_const_args.column::<0>() == b.pat_const_args.column::<0>() && a.pat_const_args.column::<1>() == b.pat_const_args.column::<1>()),
        ("pat_defs", a.pat_defs.column::<0>() == b.pat_defs.column::<0>() && a.pat_defs.column::<1>() == b.pat_defs.column::<1>()),
        ("union_pats", a.union_pats.column::<0>() == b.union_pats.column::<0>() && a.union_pats.column::<1>() == b.union_pats.column::<1>()),
        ("fields", a.fields.column::<0>() == b.fields.column::<0>() && a.fields.column::<1>() == b.fields.column::<1>() && a.fields.column::<2>() == b.fields.column::<2>()),
        ("captures", a.captures.column::<0>() == b.captures.column::<0>() && a.captures.column::<1>() == b.captures.column::<1>() && a.captures.column::<2>() == b.captures.column::<2>()),
        (
            "capture_places",
            a.capture_places.column::<0>() == b.capture_places.column::<0>()
                && a.capture_places.column::<1>() == b.capture_places.column::<1>()
                && a.capture_places.column::<2>() == b.capture_places.column::<2>()
                && a.capture_places.column::<3>() == b.capture_places.column::<3>()
                && a.capture_places.column::<4>() == b.capture_places.column::<4>()
                && a.capture_places.column::<5>() == b.capture_places.column::<5>(),
        ),
        (
            "capture_projs",
            a.capture_projs.column::<0>() == b.capture_projs.column::<0>()
                && a.capture_projs.column::<1>() == b.capture_projs.column::<1>()
                && a.capture_projs.column::<2>() == b.capture_projs.column::<2>()
                && a.capture_projs.column::<3>() == b.capture_projs.column::<3>(),
        ),
        (
            "closures",
            a.closures.column::<0>() == b.closures.column::<0>()
                && a.closures.column::<1>() == b.closures.column::<1>()
                && a.closures.column::<2>() == b.closures.column::<2>()
                && a.closures.column::<3>() == b.closures.column::<3>()
                && a.closures.column::<4>() == b.closures.column::<4>(),
        ),
        ("hidden", a.hidden == b.hidden),
        ("promoted", a.promoted == b.promoted),
        ("coroutine_witnesses", a.coroutine_witnesses == b.coroutine_witnesses),
        ("awaited", a.awaited == b.awaited),
        ("selected", a.selected == b.selected),
        ("fru_fields", a.fru_fields.column::<0>() == b.fru_fields.column::<0>() && a.fru_fields.column::<1>() == b.fru_fields.column::<1>() && a.fru_fields.column::<2>() == b.fru_fields.column::<2>()),
        (
            "default_fields",
            a.default_fields.column::<0>() == b.default_fields.column::<0>()
                && a.default_fields.column::<1>() == b.default_fields.column::<1>()
                && a.default_fields.column::<2>() == b.default_fields.column::<2>(),
        ),
        ("index_mut", a.index_mut == b.index_mut),
        ("call_using_args", a.call_using_args == b.call_using_args),
        ("local_region_owners", a.local_region_owners == b.local_region_owners),
        ("needs", a.needs == b.needs),
    ];
    same.iter().find(|(_, s)| !s).map(|(n, _)| *n)
}

/// The property, for one body checked twice (`one` by the pull, `two` by the stop): a clean
/// check's record decodes to the check's columns, re-encodes to equal bytes, and the second
/// check's record is the same bytes. A check that is not clean is refused by name, and kept
/// no record of.
pub(super) fn round_trips(body: &str, one: &Checked<'_>, two: &Checked<'_>) {
    let alloc = blaze_own::testing::heap().alloc();
    let bytes = match encode(one, alloc) {
        Ok(b) => b,
        Err(CheckedRecordError::NotClean { .. }) if !one.diags.is_empty() || !one.stalled.is_empty() || !one.undecided.is_empty() => return,
        Err(e) => panic!("`{body}`: the record of a clean check was refused: {e}"),
    };
    let decoded = decode(&bytes, alloc).unwrap_or_else(|e| panic!("`{body}`: its own record does not decode: {e}"));
    if let Some(col) = differs(one, &decoded) {
        panic!("`{body}`: the decoded record's `{col}` is not the check's:\n{one:?}\n{decoded:?}");
    }
    let again = encode(&decoded, alloc).unwrap_or_else(|e| panic!("`{body}`: the decoded record does not encode: {e}"));
    assert!(bytes[..] == again[..], "`{body}`: the decoded record re-encodes to other bytes ({} and {})", bytes.len(), again.len());
    let second = encode(two, alloc).unwrap_or_else(|e| panic!("`{body}`: the second check's record was refused: {e}"));
    assert!(bytes[..] == second[..], "`{body}`: two checks of one body encode to other bytes ({} and {})", bytes.len(), second.len());
}

/// `fn c_projection(a: A) -> u32 { u32::pow(2, 3) }`: a body with a callee, types and lists.
fn a_call() -> Checked<'static> {
    let (_fx, _b, c) = prim_case(|b| {
        let f = b.path(&["u32", "pow"]);
        let x = b.int(None);
        let y = b.int(None);
        b.call(f, &[x, y])
    });
    c
}

fn bytes_of(c: &Checked<'_>) -> blaze_own::Vec<u8, Alloc<'static>> {
    encode(c, blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("the record: {e}"))
}

/// Control of the column comparison and the re-encode: a decoded record with one expression's
/// type changed differs from the check by name, and re-encodes to other bytes. Without the
/// change both are equal (the property holds on this body).
#[test]
fn control_a_changed_column_is_seen_by_the_comparison_and_the_bytes() {
    let c = a_call();
    assert!(c.diags.is_empty(), "the body is clean: {:?}", c.diags);
    let bytes = bytes_of(&c);
    let mut d = decode(&bytes, blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("decode: {e}"));
    assert_eq!(differs(&c, &d), None, "control's baseline: the decoded record is the check's");
    assert!(bytes[..] == bytes_of(&d)[..], "control's baseline: the decoded record re-encodes equal");
    assert!(c.callees.len() > 0, "the body has a callee row, so the callees column is written");
    let other = if d.expr_ty[0] == PTy(0) { PTy(1) } else { PTy(0) };
    d.expr_ty[0] = other;
    assert_eq!(differs(&c, &d), Some("expr_ty"), "the planted change is seen by name");
    assert!(bytes[..] != bytes_of(&d)[..], "the planted change is seen in the bytes");
}

/// Control of "two checks encode equal": two different bodies do not.
#[test]
fn control_two_bodies_encode_to_other_bytes() {
    let one = bytes_of(&a_call());
    let (_fx, _b, max) = prim_case(|b| b.path(&["u32", "MAX"]));
    assert!(one[..] != bytes_of(&max)[..], "two bodies' records are equal: the record holds nothing of the body");
}

/// The record refuses what it is not: a check with a diagnostic, bytes of another version, a
/// cut record, and a tag no type has (each by name, rule 19).
#[test]
fn the_record_refuses_by_name() {
    // `u32::MIN`: no item has it in this world (`unknown_item_on_a_primitive_type_names_both`).
    let (_fx, _b, bad) = prim_case(|b| b.path(&["u32", "MIN"]));
    assert!(!bad.diags.is_empty(), "control: the body has a diagnostic");
    match encode(&bad, blaze_own::testing::heap().alloc()) {
        Err(CheckedRecordError::NotClean { what: "diags", .. }) => {}
        other => panic!("a check with a diagnostic was not refused: {:?}", other.map(|b| b.len())),
    }
    let bytes = bytes_of(&a_call());
    let mut other = bytes[..].to_vec();
    other[7] ^= 1;
    assert_eq!(decode(&other, blaze_own::testing::heap().alloc()).map(drop), Err(CheckedRecordError::Magic));
    let cut = &bytes[..bytes.len() - 1];
    assert!(matches!(decode(cut, blaze_own::testing::heap().alloc()).map(drop), Err(CheckedRecordError::Length { .. })), "a cut record decoded");
    let rec = CheckedRecord::open(&bytes).unwrap_or_else(|e| panic!("open: {e}"));
    assert!(rec.rows(Col::TyNodes) > 0, "the body has types");
    let ty_nodes_at = rec.col_bytes(Col::TyNodes).as_ptr().addr() - bytes.as_ptr().addr();
    let mut tagged = bytes[..].to_vec();
    tagged[ty_nodes_at] = 0xee;
    match decode(&tagged, blaze_own::testing::heap().alloc()) {
        Err(CheckedRecordError::Tag { column: "types.nodes", row: 0, tag: 0xee }) => {}
        other => panic!("a node with tag 0xee decoded: {:?}", other.map(|_| ())),
    }
}

/// The captured places (stage 2, `bzchkd04`) round-trip: a place row and its projection run
/// decode to the rows written and re-encode equal. Twins: a projection kind no projection has
/// (3) and a place whose run passes the projection column are refused by name.
#[test]
fn captured_places_round_trip_and_refuse_by_name() {
    use crate::columns::CaptureKind;
    use crate::ids::PatId;
    let bytes = bytes_of(&a_call());
    let mut d = decode(&bytes, blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("decode: {e}"));
    assert!(d.capture_places.len() == 0 && d.capture_projs.len() == 0, "control: a body with no closure has no place rows");
    // `|| x.1` by value, `x: (A, B)`: one place, one field projection.
    d.capture_projs.push((1, 0, 1, PTy(0)));
    d.capture_places.push((ExprId(0), PatId(0), 0, 1, CaptureKind::ByValue, PTy(0)));
    let with = bytes_of(&d);
    assert!(with[..] != bytes[..], "the place rows are in the bytes");
    let back = decode(&with, blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("decode with places: {e}"));
    assert_eq!(differs(&d, &back), None, "the place rows decode to the rows written");
    assert!(with[..] == bytes_of(&back)[..], "the decoded place rows re-encode equal");
    // The projection column's first byte is the kind tag.
    let with_rec = CheckedRecord::open(&with).unwrap_or_else(|e| panic!("open with places: {e}"));
    let at = with_rec.col_bytes(Col::CaptureProjs).as_ptr().addr() - with.as_ptr().addr();
    let mut kind = with[..].to_vec();
    kind[at] = 3;
    match decode(&kind, blaze_own::testing::heap().alloc()) {
        Err(CheckedRecordError::Tag { column: "capture_projs", row: 0, tag: 3 }) => {}
        other => panic!("TWIN: a projection of kind 3 decoded: {:?}", other.map(|_| ())),
    }
    let mut past = back;
    past.capture_places.push((ExprId(1), PatId(0), 0, 2, CaptureKind::ByRef, PTy(0)));
    match decode(&bytes_of(&past), blaze_own::testing::heap().alloc()) {
        Err(CheckedRecordError::ListOutside { column: "capture_places", row: 1, start: 0, len: 2 }) => {}
        other => panic!("TWIN: a place whose run passes its column decoded: {:?}", other.map(|_| ())),
    }
}

#[test]
fn capture_paths_recognize_out_references_and_reject_stale_rows() {
    use crate::body::Expr;
    use crate::columns::{AdjustKind, CaptureKind};
    use crate::env_fields::{Cover, PathError, Step, cover, use_path};
    use crate::ids::{ItemKey, PatId};
    use crate::portable::PNode;

    let (_, mut b, mut c) = prim_case(|b| b.int(None));
    let e = ExprId(0);
    let binding = PatId(0);
    b.exprs[0] = Expr::Local(binding);
    let target = c.expr_ty[0];
    let out = c.types.intern(PNode::OutRef(target)).expect("out reference");
    c.local_ty[0] = out;
    c.expr_ty[0] = out;
    c.adjusts.push((e, AdjustKind::Deref { overloaded: None }, target));
    c.capture_projs.push((0, 0, 0, target));
    c.capture_places.push((e, binding, 0, 1, CaptureKind::ByValue, target));
    let body = b.view(ItemKey(0), e);
    let path = use_path(&body, &c, e, u32::MAX).unwrap().unwrap();
    assert_eq!(path.steps(), &[Step::Deref]);
    let field = c.env_fields_by::<crate::Places>(e).next().unwrap();
    assert_eq!(field.derefs_box(&c, 0), Some(false));
    assert_eq!(cover(&c, &[field], &path), Cover::Exact(0));
    assert!(matches!(use_path(&body, &c, e, 2), Err(PathError::Malformed(x)) if x == e));

    let root = use_path(&body, &c, e, 0).unwrap().unwrap();
    c.captures.push((e, binding, CaptureKind::ByValue));
    let whole = c.env_fields_by::<crate::WholeBindings>(e).next().unwrap();
    assert_eq!(cover(&c, &[whole], &root), Cover::Exact(0));
    assert_eq!(cover(&c, &[whole], &path), Cover::Under { j: 0, taken: 0 });
    for start in [0, u32::MAX] {
        let broken = crate::EnvField { start, len: 2, ..field };
        assert_eq!(broken.proj(&c, 0), None);
        assert_eq!(broken.place_ty(&c), None);
        assert_eq!(cover(&c, &[broken], &root), Cover::NotCaptured);
        assert_eq!(cover(&c, &[broken], &path), Cover::NotCaptured);
    }
    // A stale type row for the index cannot replace a missing body expression.
    let past = ExprId(crate::fixture::ordinal(b.exprs.len()));
    c.expr_ty.push(target);
    b.exprs[1] = Expr::Index { base: e, index: past };
    let indexed = b.view(ItemKey(0), ExprId(1));
    assert!(matches!(use_path(&indexed, &c, ExprId(1), 0), Err(PathError::Malformed(x)) if x == past));
    c.local_ty.clear();
    assert!(matches!(use_path(&indexed, &c, e, 0), Err(PathError::Malformed(x)) if x == e));
}

#[test]
fn capture_lookups_are_owner_local_and_decode_refuses_descending_owners() {
    use crate::columns::CaptureKind;
    use crate::ids::PatId;

    let alloc = blaze_own::testing::heap().alloc();
    let mut c = a_call();
    for (owner, binding) in [(0, 0), (2, 1), (2, 2)] {
        c.captures.push((ExprId(owner), PatId(binding), CaptureKind::ByValue));
    }
    // Place order follows first use, which need not be binding order.
    for (owner, binding) in [(0, 0), (2, 2), (2, 1)] {
        c.capture_places.push((ExprId(owner), PatId(binding), 0, 0, CaptureKind::ByRef, PTy(0)));
    }
    let bytes = bytes_of(&c);
    let back = decode(&bytes, alloc).expect("ordered captures");
    assert_eq!(bytes[..], bytes_of(&back)[..]);
    assert!(back.env_fields_by::<crate::WholeBindings>(ExprId(1)).next().is_none());
    let mut places = back.env_fields_by::<crate::Places>(ExprId(2));
    assert_eq!(places.len(), 2);
    assert_eq!(places.next().unwrap().base, PatId(2));
    assert_eq!(places.count(), 1);
    assert!(back.env_fields_by::<crate::WholeBindings>(ExprId(2)).map(|f| f.base).eq([PatId(1), PatId(2)]));
    assert!(back.env_fields_by::<crate::Places>(ExprId(2)).map(|f| f.base).eq([PatId(2), PatId(1)]));
    assert!(back.moved_whole_beside_places(ExprId(2)).eq([PatId(1), PatId(2)]));

    let record = CheckedRecord::open(&bytes).expect("open");
    for (col, column) in [(Col::Captures, "captures"), (Col::CapturePlaces, "capture_places")] {
        let at = record.col_bytes(col).as_ptr().addr() - bytes.as_ptr().addr();
        let mut bad = bytes[..].to_vec();
        bad[at..at + 4].copy_from_slice(&3u32.to_le_bytes());
        assert_eq!(decode(&bad, alloc).map(drop), Err(CheckedRecordError::NotCanonical { column, row: 1 }));
    }
}

#[test]
fn moved_whole_requires_a_unique_exact_place_in_small_and_large_environments() {
    use crate::columns::CaptureKind;
    use crate::ids::PatId;

    let owner = ExprId(0);
    for count in [5, crate::machine::NAME_HASH_THRESHOLD + 1] {
        let mut c = a_call();
        c.capture_projs.push((1, 0, 0, PTy(0)));
        let count = u32::try_from(count).expect("small fixture");
        for i in 0..count {
            c.captures.push((owner, PatId(i), CaptureKind::ByValue));
        }
        // Root 0 is absent, 1 is borrowed, 2 projected, 3 repeated, the rest exact.
        for i in (1..count).rev() {
            let kind = if i == 1 { CaptureKind::ByRef } else { CaptureKind::ByValue };
            c.capture_places.push((owner, PatId(i), 0, u32::from(i == 2), kind, PTy(0)));
        }
        c.capture_places.push((owner, PatId(3), 0, 0, CaptureKind::ByValue, PTy(0)));
        assert!(c.moved_whole_beside_places(owner).eq([PatId(0), PatId(1), PatId(2), PatId(3)]));
    }
}

/// The record is read in place: each expression's type and the call's callee from the bytes,
/// equal to the check's.
#[test]
fn the_record_is_read_in_place() {
    let c = a_call();
    let bytes = bytes_of(&c);
    let rec = CheckedRecord::open(&bytes).unwrap_or_else(|e| panic!("open: {e}"));
    for (i, &t) in c.expr_ty.iter().enumerate() {
        assert_eq!(rec.expr_ty(ExprId(crate::fixture::ordinal(i))), Some(t), "expression {i}");
    }
    assert_eq!(rec.expr_ty(ExprId(crate::fixture::ordinal(c.expr_ty.len()))), None, "control: no row past the column");
    let e = c.callees.column::<0>()[0];
    assert_eq!(rec.callee_of(e), Some((c.callees.column::<1>()[0], c.callees.column::<2>()[0])));
    let none = ExprId(u32::MAX);
    assert_eq!(rec.callee_of(none), None, "control: an expression with no callee row");
}

/// Each lang item's tag decodes to itself (the record's `Lang` questions); control: a byte
/// past the list decodes to none.
#[test]
fn every_lang_tag_decodes_to_its_item() {
    let mut tags = (0u8..108).chain(109..=u8::MAX);
    for &item in &LangItem::ALL {
        let tag = tags.next().expect("each lang item has a byte tag");
        assert_eq!(item.tag(), tag);
        assert_eq!(LangItem::of_tag(tag), Some(item));
    }
    assert_eq!(LangItem::of_tag(108), None, "retired tag");
    assert_eq!(LangItem::DropWith.tag(), 109);
    assert_eq!(tags.next().and_then(LangItem::of_tag), None, "past the list");
}

/// A record written with the previous layout magic (`bzchkd14`) is rejected cleanly.
#[test]
fn previous_magic_bzchkd14_is_rejected() {
    let h = blaze_own::testing::heap();
    let mut old = bytes_of(&a_call());
    old[..8].copy_from_slice(b"bzchkd14");
    assert!(matches!(decode(&old, h.alloc()), Err(CheckedRecordError::Magic)));
}
