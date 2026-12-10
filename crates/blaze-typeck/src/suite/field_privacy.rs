//! The privacy of a field read through `.` (rules/field.rs `field_like`).
//!
//! The Reference, "Visibility and privacy": a private field is visible only in its module and
//! the modules under it. rustc's `check_field` refuses a field autoderef finds only where the
//! body may not name it as E0616 (`ban_private_field_access`: "field `b` of struct `P` is
//! private"). Before, `field_like` took the first private match with no finding: invalid
//! programs were accepted.
//!
//! The world (`b` hidden from the body by `Fx::hide_member`):
//! ```text
//! struct P { pub a: u8, b: u16 }   // in another module
//! fn f(p: P) { let x = p.<field>; }
//! ```

use std::vec::Vec;

use super::check_body;
use crate::body::Expr;
use crate::diag::{DiagCode, Node};
use crate::fixture::{show, Bb, Fx};
use crate::ids::{ExprId, LangItem, Name};
use crate::infer::InferPlant;
use crate::machine::Plant;

/// One finding: its code, its node and its name.
type Finding = (DiagCode, Option<Node>, Option<Name>);

/// `fn f(p: P) { let x = p.<field>; }`: the findings, the field expression and its type as
/// shown.
fn case(field: &str) -> (Vec<Finding>, ExprId, std::string::String) {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let (u8_, u16_, unit) = (fx.u8(), fx.u16(), fx.unit());
    let p = fx.strukt("P", 0, &[("a", u8_), ("b", u16_)]);
    fx.hide_member(p, "b");
    let p_ty = fx.adt(p, &[]);
    let f = fx.func("f", 0, &[p_ty], unit, Vec::new());
    fx.finish();

    let mut b = Bb::new();
    let param = b.param("p");
    let base = b.local(param);
    let e = b.e(Expr::Field { base, name: Name::of(field) });
    let x = b.bind("x");
    let s = b.let_(x, None, e);
    let root = b.block(&[s], None);
    let c = check_body(&fx, &b, f, root, Plant::None, InferPlant::None);
    let shown = show(&fx, c.types.view(), c.expr_ty[e.0 as usize]);
    (c.diags.iter().map(|d| (d.code, d.node, d.name)).collect(), e, shown)
}

/// `p.b`: one E0616 for `b` at the field expression; the expression still has the field's
/// type (`u16`), so nothing after it cascades. Removing the `DiagCode::PrivateField` diag in
/// rules/field.rs `field_like` (the `first_private` arm) leaves no finding and fails this test.
///
/// Prints: `test suite::field_privacy::a_private_field_read_is_e0616 ... ok`
#[test]
fn a_private_field_read_is_e0616() {
    let (diags, e, shown) = case("b");
    assert_eq!(diags, std::vec![(DiagCode::PrivateField, Some(Node::Expr(e)), Some(Name::of("b")))]);
    assert_eq!(shown, "u16");
}

/// The near miss: `p.a`, a public field of the same struct, is `u8` with no finding.
///
/// Prints: `test suite::field_privacy::a_visible_field_read_is_accepted ... ok`
#[test]
fn a_visible_field_read_is_accepted() {
    let (diags, _, shown) = case("a");
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(shown, "u8");
}

/// Regression for `crc@3.4.0` (`Digest::new(self, value)` where `Digest<'a, W, I>` has 5 sibling
/// modules each defining a private `const fn new` for `u8`/`u16`/`u32`/`u64`/`u128`):
/// `inherent_value` must skip inaccessible private inherent items instead of reporting E0034
/// `AmbiguousMethod`, report E0624 `PrivateMethod` when only private impls match, and keep
/// E0034 when two visible impls match.
fn inherent_path_case(hide_u8: bool, hide_u16: bool, hide_u32: bool) -> (Vec<Finding>, std::string::String) {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let (u8_, u16_, u32_) = (fx.u8(), fx.u16(), fx.u32());
    let digest = fx.strukt("Digest", 1, &[]);
    let d_u8 = fx.adt(digest, &[u8_]);
    let d_u16 = fx.adt(digest, &[u16_]);
    let d_u32 = fx.adt(digest, &[u32_]);
    let imp_u8 = fx.imp("impl Digest<u8>", 0, d_u8, None, &[], Vec::new());
    fx.impl_fn(imp_u8, "new", false, &[u8_], d_u8);
    let imp_u16 = fx.imp("impl Digest<u16>", 0, d_u16, None, &[], Vec::new());
    fx.impl_fn(imp_u16, "new", false, &[u16_], d_u16);
    let imp_u32 = fx.imp("impl Digest<u32>", 0, d_u32, None, &[], Vec::new());
    fx.impl_fn(imp_u32, "new", false, &[u32_], d_u32);
    if hide_u8 {
        fx.hide_member(imp_u8, "new");
    }
    if hide_u16 {
        fx.hide_member(imp_u16, "new");
    }
    if hide_u32 {
        fx.hide_member(imp_u32, "new");
    }
    let f = fx.func("f", 0, &[u32_], d_u32, Vec::new());
    fx.finish();

    let mut b = Bb::new();
    let v = b.param("v");
    let callee = b.path(&["Digest", "new"]);
    let arg = b.local(v);
    let call = b.call(callee, &[arg]);
    let c = check_body(&fx, &b, f, call, Plant::None, InferPlant::None);
    let shown = show(&fx, c.types.view(), c.expr_ty[call.0 as usize]);
    (c.diags.iter().map(|d| (d.code, d.node, d.name)).collect(), shown)
}

#[test]
fn inherent_path_skips_private_sibling_impls() {
    let (diags, shown) = inherent_path_case(true, true, false);
    assert!(diags.is_empty(), "private sibling impls must not cause E0034: {diags:?}");
    assert_eq!(shown, "Digest<u32>");
}

#[test]
fn inherent_path_only_private_impls_is_e0624() {
    let (diags, _) = inherent_path_case(true, true, true);
    assert!(
        diags.iter().any(|(code, _, name)| *code == DiagCode::PrivateMethod && *name == Some(Name::of("new"))),
        "expected PrivateMethod (E0624) when all matching inherent impls are private, got {diags:?}"
    );
}

#[test]
fn inherent_path_two_visible_impls_is_still_e0034() {
    let (diags, _) = inherent_path_case(false, true, false);
    assert!(
        diags.iter().any(|(code, _, name)| *code == DiagCode::AmbiguousMethod && *name == Some(Name::of("new"))),
        "expected AmbiguousMethod (E0034) when two visible inherent impls match, got {diags:?}"
    );
}
