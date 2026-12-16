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
use crate::world::{CtorKind, Def, Question, TypeAttrs};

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

#[test]
fn private_fields_are_used_by_literals_and_updates_even_when_omitted() {
    for (written, update) in [(true, false), (true, true), (false, true), (false, false)] {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, Vec::new(), &[]);
        fx.lang(LangItem::Sized, sized);
        let byte = fx.u8();
        let key = fx.strukt("S", 0, &[("a", byte), ("hidden", byte)]);
        fx.hide_member(key, "hidden");
        let ty = fx.adt(key, &[]);
        let f = fx.func("f", 0, &[ty], ty, Vec::new());
        fx.finish();
        let mut b = Bb::new();
        let p = b.param("p");
        let mut fields = std::vec![("a", b.int(None))];
        if written {
            fields.push(("hidden", b.int(None)));
        }
        let base = if update { Some(b.local(p)) } else { None };
        let root = b.struct_lit(&["S"], &fields, base);
        let c = check_body(&fx, &b, f, root, Plant::None, InferPlant::None);
        let hidden = Name::of("hidden");
        assert!(c.reads.holds(&Question::MemberVisible(key, hidden)));
        assert!(c.diags.iter().any(|d| d.code == DiagCode::PrivateField && d.name == Some(hidden)), "{:?}", c.diags);
        assert_eq!(c.diags.iter().any(|d| d.code == DiagCode::MissingFields), !written && !update);
    }
}

#[test]
fn invalid_variant_ranges_cannot_look_like_empty_constructors() {
    let mut fx = Fx::new();
    let byte = fx.u8();
    let key = fx.strukt("S", 0, &[("x", byte)]);
    fx.finish();
    let mut reads = crate::world::Reads::new_in(&fx, blaze_own::testing::heap().alloc());
    let adt = reads.adt(key).expect("read S").expect("struct S");
    let mut variant = adt.variants[0];
    assert_eq!(adt.checked_fields(&variant).expect("one field").len(), 1);
    for start in [1, u32::MAX] {
        variant.fields.start = start;
        assert!(matches!(adt.checked_fields(&variant), Err(crate::CheckError::Malformed(crate::error::Malformed::List { .. }))));
    }
}

#[test]
fn duplicate_initializers_do_not_disappear_in_the_field_set() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let byte = fx.u8();
    let key = fx.strukt("S", 0, &[("x", byte)]);
    let ty = fx.adt(key, &[]);
    let f = fx.func("f", 0, &[], ty, Vec::new());
    fx.finish();
    let mut b = Bb::new();
    let fields = [("x", b.int(None)), ("x", b.int(None))];
    let root = b.struct_lit(&["S"], &fields, None);
    let c = check_body(&fx, &b, f, root, Plant::None, InferPlant::None);
    assert!(c.diags.iter().any(|d| d.code == DiagCode::NoSuchFieldInit && d.name == Some(Name::of("x"))));
}

#[test]
fn unions_require_one_visible_field() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let byte = fx.u8();
    let key = fx.union_("U", &[("a", byte), ("b", byte)]);
    fx.hide_member(key, "b");
    let ty = fx.adt(key, &[]);
    let f = fx.func("f", 0, &[], ty, Vec::new());
    fx.finish();
    for (a, b) in [(false, false), (true, true), (false, true), (true, false)] {
        let mut body = Bb::new();
        let mut fields = Vec::new();
        if a {
            fields.push(("a", body.int(None)));
        }
        if b {
            fields.push(("b", body.int(None)));
        }
        let root = body.struct_lit(&["U"], &fields, None);
        let c = check_body(&fx, &body, f, root, Plant::None, InferPlant::None);
        assert_eq!(c.diags.iter().any(|d| d.code == DiagCode::ArgCount), a == b);
        assert_eq!(c.diags.iter().any(|d| d.code == DiagCode::PrivateField), b);
        if a && !b {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
        }
    }
}

#[test]
fn tuple_constructors_are_checked_when_the_path_is_taken() {
    for private in [true, false] {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, Vec::new(), &[]);
        fx.lang(LangItem::Sized, sized);
        let byte = fx.u8();
        let key = fx.tuple_strukt("T", 0, &[byte]);
        fx.use_path("T", Def::Ctor { adt: key, variant: 0, kind: CtorKind::Tuple });
        if private {
            fx.hide_member(key, "0");
        } else {
            fx.set_attrs(key, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE));
            fx.set_foreign(key);
        }
        let ty = fx.adt(key, &[]);
        let f = fx.func("f", 0, &[], ty, Vec::new());
        fx.finish();
        let mut b = Bb::new();
        let ctor = b.path(&["T"]);
        let arg = b.int(None);
        let root = b.call(ctor, &[arg]);
        let c = check_body(&fx, &b, f, root, Plant::None, InferPlant::None);
        let code = if private { DiagCode::PrivateField } else { DiagCode::MissingFields };
        assert!(c.diags.iter().any(|d| d.code == code && d.node == Some(Node::Expr(ctor))), "{:?}", c.diags);
    }
}

#[test]
fn stale_unit_path_cannot_skip_tuple_initialization() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let byte = fx.u8();
    let key = fx.tuple_strukt("T", 0, &[byte]);
    fx.use_path("T", Def::Ctor { adt: key, variant: 0, kind: CtorKind::Unit });
    let ty = fx.adt(key, &[]);
    let f = fx.func("f", 0, &[], ty, Vec::new());
    fx.finish();
    let mut b = Bb::new();
    let root = b.path(&["T"]);
    let c = check_body(&fx, &b, f, root, Plant::None, InferPlant::None);
    assert!(c.diags.iter().any(|d| d.code == DiagCode::UnresolvedPath && d.node == Some(Node::Expr(root))));
}

#[test]
fn non_exhaustive_construction_depends_on_variant_and_crate() {
    for foreign in [false, true] {
        for (is_enum, marked_variant) in [(false, false), (true, true), (true, false)] {
            let mut fx = Fx::new();
            let sized = fx.tr("Sized", 1, Vec::new(), &[]);
            fx.lang(LangItem::Sized, sized);
            let byte = fx.u8();
            let (key, target) = if is_enum {
                let (key, variants) = fx.enum_full("E", 0, &[("V", CtorKind::Braces, &[("a", byte)])]);
                (key, if marked_variant { variants[0] } else { key })
            } else {
                let key = fx.strukt("S", 0, &[("a", byte)]);
                (key, key)
            };
            fx.set_attrs(target, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE));
            if foreign {
                fx.set_foreign(key);
            }
            let ty = fx.adt(key, &[]);
            let f = fx.func("f", 0, &[], ty, Vec::new());
            fx.finish();
            let mut b = Bb::new();
            let value = b.int(None);
            let path: &[&str] = if is_enum { &["E", "V"] } else { &["S"] };
            let root = b.struct_lit(path, &[("a", value)], None);
            let c = check_body(&fx, &b, f, root, Plant::None, InferPlant::None);
            if !is_enum || marked_variant {
                assert!(c.reads.holds(&Question::Attrs(target)));
                assert!(c.reads.holds(&Question::SameCrate(key)));
            }
            if foreign && (!is_enum || marked_variant) {
                assert!(c.diags.iter().any(|d| d.code == DiagCode::MissingFields), "{:?}", c.diags);
            } else {
                assert!(c.diags.is_empty(), "{:?}", c.diags);
            }
        }
    }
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
