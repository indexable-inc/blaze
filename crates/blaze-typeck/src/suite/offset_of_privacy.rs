//! The privacy of the fields `offset_of!` names (rules/field.rs `expr_offset_of`).
//!
//! The Reference, "Visibility and privacy": a private field is visible only in its module and
//! the modules under it; rustc's `check_expr_offset_of` refuses one the body may not name as
//! E0616 ("field `b` of struct `P` is private"). Without the rule `offset_of!` reads the layout
//! of a field its crate keeps private, which the crate may move or remove in a patch.
//!
//! The world (`b` and the enum's `0` hidden from the body by `Fx::hide_member`):
//! ```text
//! struct P { pub a: u8, b: u8 }    // in another module
//! struct Q { pub p: P }
//! enum E { V(u8) }                 // a variant's fields are as public as the enum
//! fn f() { let o = offset_of!(<case>); }
//! ```

use std::vec::Vec;

use super::check_body;
use crate::diag::{DiagCode, Node};
use crate::fixture::{show, Bb, Fx};
use crate::ids::{ExprId, ItemKey, List, Name, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::portable::PNode;

fn world() -> (Fx, ItemKey) {
    let mut fx = Fx::new();
    let u8_ = fx.ty(PNode::Uint(UintTy::U8));
    let p = fx.strukt("P", 0, &[("a", u8_), ("b", u8_)]);
    fx.hide_member(p, "b");
    let p_ty = fx.adt(p, &[]);
    fx.strukt("Q", 0, &[("p", p_ty)]);
    let (e, _) = fx.enum_("E", 0, &[("V", &[u8_])]);
    fx.hide_member(e, "0");
    let unit = fx.unit();
    let f = fx.func("f", 0, &[], unit, Vec::new());
    fx.finish();
    (fx, f)
}

/// One finding: its code, its node and its name.
type Finding = (DiagCode, Option<Node>, Option<Name>);

/// `fn f() { let o = offset_of!(<ty>, <fields>); }`: the findings, the `offset_of!` and its
/// type as shown.
fn case(ty: &str, fields: &[&str]) -> (Vec<Finding>, ExprId, std::string::String) {
    let (fx, f) = world();
    let mut b = Bb::new();
    let t = b.ty(PNode::Adt(fx.key_of(ty), List::EMPTY));
    let e = b.offset_of(t, fields);
    let o = b.bind("o");
    let s = b.let_(o, None, e);
    let root = b.block(&[s], None);
    let c = check_body(&fx, &b, f, root, Plant::None, InferPlant::None);
    let shown = show(&fx, c.types.view(), c.expr_ty[e.0 as usize]);
    (c.diags.iter().map(|d| (d.code, d.node, d.name)).collect(), e, shown)
}

/// `offset_of!(P, b)` and `offset_of!(Q, p.b)`: one E0616 for `b` at the `offset_of!`, and
/// the expression is still `usize`. Removing the `member_visible` arm of rules/field.rs
/// `expr_offset_of` leaves both with no finding and fails this test.
///
/// Prints: `test suite::offset_of_privacy::a_private_field_is_e0616 ... ok`
#[test]
fn a_private_field_is_e0616() {
    for (ty, fields) in [("P", &["b"][..]), ("Q", &["p", "b"][..])] {
        let (diags, e, shown) = case(ty, fields);
        assert_eq!(diags, std::vec![(DiagCode::PrivateField, Some(Node::Expr(e)), Some(Name::of("b")))], "`offset_of!({ty}, {fields:?})`");
        assert_eq!(shown, "usize");
    }
    assert_eq!(DiagCode::PrivateField.code(), "E0616");
}

/// The near misses: `offset_of!(P, a)`, `offset_of!(Q, p.a)` (public fields, the second
/// through a public one) and `offset_of!(E, V.0)` (a variant's field, though the world hides
/// `0` of `E`: no variant field is asked) are `usize` with no finding.
///
/// Prints: `test suite::offset_of_privacy::visible_fields_are_accepted ... ok`
#[test]
fn visible_fields_are_accepted() {
    for (ty, fields) in [("P", &["a"][..]), ("Q", &["p", "a"][..]), ("E", &["V", "0"][..])] {
        let (diags, _, shown) = case(ty, fields);
        assert!(diags.is_empty(), "`offset_of!({ty}, {fields:?})`: {diags:?}");
        assert_eq!(shown, "usize");
    }
}
