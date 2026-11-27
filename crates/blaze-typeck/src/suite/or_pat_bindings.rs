//! Or-pattern binding unification (rules/pat.rs `unify_or_bindings`): every alternative of an
//! or-pattern that binds a name unifies that binding's type with the first alternative's binding
//! of the same name. This both constrains inference variables (as in `Finish::exited`:
//! `match (a, Ok(0)) { (Err(e), _) | (_, Err(e)) => ..., _ => () }`, where the second `Result`'s
//! error type is inferred from the first alternative's `e`) and reports `E0308` when two
//! alternatives bind the same name at conflicting types. A name one alternative binds and
//! another does not is E0408 at the one lacking it; a name bound with another annotation is
//! E0409 (the Reference, "Or-patterns": `p | q` is ill-formed if "the same set of bindings are
//! not introduced in `p` and `q`, or the type of any two bindings with the same name in `p` and
//! `q` do not unify with respect to types or binding modes"; `same` below).
//!
//! ```text
//! enum Res<T, E> { Ok(T), Err(E) }
//! fn infer_err(a: Res<u8, u16>) {
//!     match (a, Res::Ok(0u8)) {
//!         (Res::Err(e), _) | (_, Res::Err(e)) => { let _: u16 = e; }
//!         _ => {}
//!     }
//! }
//! fn mismatch_err(a: Res<u8, u16>, b: Res<u8, u32>) {
//!     match (a, b) {
//!         (Res::Err(e), _) | (_, Res::Err(e)) => {}
//!         _ => {}
//!     }
//! }
//! ```

use std::vec::Vec;

use super::check_body;
use crate::body::IntSuffix;
use crate::diag::{DiagCode, Node};
use crate::fixture::{Bb, Fx};
use crate::ids::{ItemKey, Name, PatId, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::portable::PNode;

/// `enum Res<T, E> { Ok(T), Err(E) }` and `fn same(a: Res<u8, u8>)`.
fn world_same() -> (Fx, ItemKey) {
    let mut fx = Fx::new();
    let p0 = fx.ty(PNode::Param(0));
    let p1 = fx.ty(PNode::Param(1));
    let (res, _) = fx.enum_("Res", 2, &[("Ok", &[p0]), ("Err", &[p1])]);
    let u8_ = fx.ty(PNode::Uint(UintTy::U8));
    let res_u8 = fx.adt(res, &[u8_, u8_]);
    let unit = fx.unit();
    let same = fx.func("same", 0, &[res_u8], unit, Default::default());
    fx.finish();
    (fx, same)
}

/// One finding of [`same_match`]: its code, its node and its name.
type Finding = (DiagCode, Option<Node>, Option<Name>);

/// `fn same(a: Res<u8, u8>) { match a { Res::Ok(<ok>) | Res::Err(<err>) => {} } }`, the inner
/// patterns `ok` and `err` built by `make`. Returns the findings, the two alternatives and
/// the two inner patterns.
fn same_match(make: fn(&mut Bb) -> (PatId, PatId)) -> (Vec<Finding>, [PatId; 4]) {
    let (fx, same) = world_same();
    let mut b = Bb::new();
    let a = b.param("a");
    let scrut = b.local(a);
    let (ok, err) = make(&mut b);
    let alt1 = b.variant_pat(&["Res", "Ok"], &[ok]);
    let alt2 = b.variant_pat(&["Res", "Err"], &[err]);
    let or_pat = b.or_pat(&[alt1, alt2]);
    let arm = b.block(&[], None);
    let m = b.match_(scrut, &[(or_pat, arm)]);
    let root = b.block(&[], Some(m));
    let c = check_body(&fx, &b, same, root, Plant::None, InferPlant::None);
    (c.diags.iter().map(|d| (d.code, d.node, d.name)).collect(), [alt1, alt2, ok, err])
}

/// `Res::Ok(x) | Res::Err(y)`: E0408 for `x` at `Res::Err(y)` and for `y` at `Res::Ok(x)`,
/// and nothing else (both are `u8`: no E0308 stands in for the cause). Removing the two
/// `DiagCode::OrPatternUnbound` findings of rules/pat.rs `unify_or_bindings` leaves no
/// finding and fails this test.
///
/// Prints: `test suite::or_pat_bindings::a_name_missing_from_an_alternative_is_e0408_there ... ok`
#[test]
fn a_name_missing_from_an_alternative_is_e0408_there() {
    let (diags, [alt1, alt2, _, _]) = same_match(|b| (b.bind("x"), b.bind("y")));
    let x_at_alt2: Finding = (DiagCode::OrPatternUnbound, Some(Node::Pat(alt2)), Some(Name::of("x")));
    let y_at_alt1: Finding = (DiagCode::OrPatternUnbound, Some(Node::Pat(alt1)), Some(Name::of("y")));
    assert_eq!(diags.len(), 2, "{diags:?}");
    assert!(diags.contains(&x_at_alt2), "`x` is not bound in `Res::Err(y)`: {diags:?}");
    assert!(diags.contains(&y_at_alt1), "`y` is not bound in `Res::Ok(x)`: {diags:?}");
    assert_eq!(DiagCode::OrPatternUnbound.code(), "E0408");
}

/// `Res::Ok(mut x) | Res::Err(x)`: one E0409 at the second `x` (same type `u8`: no E0308).
/// Removing the `a.ann != b.ann` finding of `unify_or_bindings` leaves none.
///
/// Prints: `test suite::or_pat_bindings::a_name_bound_with_another_annotation_is_e0409 ... ok`
#[test]
fn a_name_bound_with_another_annotation_is_e0409() {
    let (diags, [_, _, _, second_x]) = same_match(|b| (b.bind_mut("x"), b.bind("x")));
    assert_eq!(diags, std::vec![(DiagCode::OrPatternBindingMode, Some(Node::Pat(second_x)), Some(Name::of("x")))]);
    assert_eq!(DiagCode::OrPatternBindingMode.code(), "E0409");
}

/// The near misses: `Res::Ok(x) | Res::Err(x)`, `Res::Ok(mut x) | Res::Err(mut x)` and
/// `Res::Ok(_) | Res::Err(_)` bind the same names the same way: no finding.
///
/// Prints: `test suite::or_pat_bindings::alternatives_binding_the_same_names_alike_are_accepted ... ok`
#[test]
fn alternatives_binding_the_same_names_alike_are_accepted() {
    let cases: [(&str, fn(&mut Bb) -> (PatId, PatId)); 3] = [
        ("Ok(x) | Err(x)", |b| (b.bind("x"), b.bind("x"))),
        ("Ok(mut x) | Err(mut x)", |b| (b.bind_mut("x"), b.bind_mut("x"))),
        ("Ok(_) | Err(_)", |b| (b.wild(), b.wild())),
    ];
    for (name, make) in cases {
        let (diags, _) = same_match(make);
        assert!(diags.is_empty(), "`{name}`: {diags:?}");
    }
}

fn world() -> (Fx, ItemKey, ItemKey) {
    let mut fx = Fx::new();
    let p0 = fx.ty(PNode::Param(0));
    let p1 = fx.ty(PNode::Param(1));
    let (res, _) = fx.enum_("Res", 2, &[("Ok", &[p0]), ("Err", &[p1])]);
    let unit = fx.unit();
    let u8_ = fx.ty(PNode::Uint(UintTy::U8));
    let u16_ = fx.ty(PNode::Uint(UintTy::U16));
    let u32_ = fx.ty(PNode::Uint(UintTy::U32));
    let res_u16 = fx.adt(res, &[u8_, u16_]);
    let res_u32 = fx.adt(res, &[u8_, u32_]);
    let infer_err = fx.func("infer_err", 0, &[res_u16], unit, Default::default());
    let mismatch_err = fx.func("mismatch_err", 0, &[res_u16, res_u32], unit, Default::default());
    fx.finish();
    (fx, infer_err, mismatch_err)
}

#[test]
fn or_pattern_unifies_error_type_variable_across_alternatives() {
    let (fx, infer_err, _) = world();
    let mut b = Bb::new();
    let a = b.param("a");
    let a_expr = b.local(a);
    let ok_fn = b.path(&["Res", "Ok"]);
    let zero = b.int(Some(IntSuffix::Uint(UintTy::U8)));
    let ok_zero = b.call(ok_fn, &[zero]);
    let scrut = b.tuple(&[a_expr, ok_zero]);

    let e1 = b.bind("e");
    let err1 = b.variant_pat(&["Res", "Err"], &[e1]);
    let w1 = b.wild();
    let alt1 = b.tuple_pat(&[err1, w1]);

    let w2 = b.wild();
    let e2 = b.bind("e");
    let err2 = b.variant_pat(&["Res", "Err"], &[e2]);
    let alt2 = b.tuple_pat(&[w2, err2]);

    let or_pat = b.or_pat(&[alt1, alt2]);
    let arm1 = b.block(&[], None);
    let catch_all = b.wild();
    let arm2 = b.block(&[], None);
    let m = b.match_(scrut, &[(or_pat, arm1), (catch_all, arm2)]);
    let root = b.block(&[], Some(m));

    let checked = check_body(&fx, &b, infer_err, root, Plant::None, InferPlant::None);
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
}

#[test]
fn or_pattern_reports_mismatch_when_alternatives_bind_different_types() {
    let (fx, _, mismatch_err) = world();
    let mut b = Bb::new();
    let a = b.param("a");
    let bb = b.param("b");
    let a_expr = b.local(a);
    let b_expr = b.local(bb);
    let scrut = b.tuple(&[a_expr, b_expr]);

    let e1 = b.bind("e");
    let err1 = b.variant_pat(&["Res", "Err"], &[e1]);
    let w1 = b.wild();
    let alt1 = b.tuple_pat(&[err1, w1]);

    let w2 = b.wild();
    let e2 = b.bind("e");
    let err2 = b.variant_pat(&["Res", "Err"], &[e2]);
    let alt2 = b.tuple_pat(&[w2, err2]);

    let or_pat = b.or_pat(&[alt1, alt2]);
    let arm1 = b.block(&[], None);
    let catch_all = b.wild();
    let arm2 = b.block(&[], None);
    let m = b.match_(scrut, &[(or_pat, arm1), (catch_all, arm2)]);
    let root = b.block(&[], Some(m));

    let checked = check_body(&fx, &b, mismatch_err, root, Plant::None, InferPlant::None);
    assert_eq!(checked.diags.len(), 1, "{:?}", checked.diags);
    assert_eq!(checked.diags[0].code, DiagCode::Mismatch, "{:?}", checked.diags);
}
