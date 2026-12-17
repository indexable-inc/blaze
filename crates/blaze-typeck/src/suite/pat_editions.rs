//! The edition 2024 binding-mode errors by the edition of the pattern's own words, not the
//! body's (rules/pat.rs, `BodyView::pat_edition`).
//!
//! The Edition Guide, "Rust 2024: Match ergonomics reservations": "In Rust 2024, writing
//! `mut`, `ref`, or `ref mut` on a binding is an error when the default binding mode is not
//! `move`", and "reference patterns can only appear in the fully-explicit form". rustc decides
//! it by span: `add_rust_2024_migration_desugared_pat` labels the subpattern's span (with the
//! subpattern's own syntax context), and rustc_mir_build's migration.rs `emit` makes it a hard
//! error when a label's span is `at_least_rust_2024()`, else the migration lint. So a pattern a
//! 2021 crate's macro wrote is not refused in a 2024 body, and the same pattern written in the
//! body is.
//!
//! The world:
//! ```text
//! #[lang = "sized"] trait Sized {}
//! fn f(a: &(u8,));     // let (mut x,) = a;
//! fn g(a: &(&u8,));    // let (&y,) = a;
//! ```

use std::vec::Vec;

use super::check_body;
use crate::diag::DiagCode;
use crate::fixture::{Bb, Fx};
use crate::ids::{Edition, ItemKey, LangItem, Mutbl, Name, PatId, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::portable::{PNode, PTy};
use crate::world::{CtorKind, Def, Question, TypeAttrs};

/// The world of the module doc, and `f`, `g`.
fn world() -> (Fx, ItemKey, ItemKey) {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unit = fx.unit();
    let u8_ = fx.ty(PNode::Uint(UintTy::U8));
    let tup = fx.tuple(&[u8_]);
    let ref_tup = fx.r(Mutbl::Not, tup);
    let f = fx.func("f", 0, &[ref_tup], unit, Vec::new());
    let ref_u8 = fx.r(Mutbl::Not, u8_);
    let tup_ref = fx.tuple(&[ref_u8]);
    let ref_tup_ref = fx.r(Mutbl::Not, tup_ref);
    let g = fx.func("g", 0, &[ref_tup_ref], unit, Vec::new());
    fx.finish();
    (fx, f, g)
}

/// `fn f(a: &(u8,)) { let (mut x,) = a; }` in a body of edition `body`, the `mut x` written
/// by a macro of edition `written` (`None`: written in the body). The tuple pattern peels the
/// `&`, so `mut x` is under the `ref` default mode.
fn mut_under_ref(body: Edition, written: Option<Edition>) -> Vec<DiagCode> {
    let (fx, f, _) = world();
    let mut b = Bb::new();
    b.body_edition(body);
    let a = b.param("a");
    let x = b.bind_mut("x");
    if let Some(ed) = written {
        b.pat_edition(x, ed);
    }
    let pat = b.tuple_pat(&[x]);
    let init = b.local(a);
    let s = b.let_(pat, None, init);
    let root = b.block(&[s], None);
    check_body(&fx, &b, f, root, Plant::None, InferPlant::None).diags.iter().map(|d| d.code).collect()
}

/// `fn g(a: &(&u8,)) { let (&y,) = a; }`, as [`mut_under_ref`] with the `&y` the marked one.
fn ref_under_ref(body: Edition, written: Option<Edition>) -> Vec<DiagCode> {
    let (fx, _, g) = world();
    let mut b = Bb::new();
    b.body_edition(body);
    let a = b.param("a");
    let y = b.bind("y");
    let amp = b.ref_pat(Mutbl::Not, y);
    if let Some(ed) = written {
        b.pat_edition(amp, ed);
    }
    let pat = b.tuple_pat(&[amp]);
    let init = b.local(a);
    let s = b.let_(pat, None, init);
    let root = b.block(&[s], None);
    check_body(&fx, &b, g, root, Plant::None, InferPlant::None).diags.iter().map(|d| d.code).collect()
}

/// A 2021 macro's `mut x` under the `ref` default mode in a 2024 body: no error (the
/// migration lint's case). The checker refused it by the body's edition.
#[test]
fn a_2021_macros_mut_binding_in_a_2024_body_is_not_refused() {
    assert_eq!(mut_under_ref(Edition::E2024, Some(Edition::E2021)), Vec::<DiagCode>::new());
}

/// The negative twin: the same `mut x` written in the 2024 body is the 2024 error; and a 2024
/// macro's in a 2021 body is too (the pattern's edition, not the body's, either way).
#[test]
fn a_2024_mut_binding_under_ref_is_refused() {
    assert_eq!(mut_under_ref(Edition::E2024, None), std::vec![DiagCode::BindingModifier2024]);
    assert_eq!(mut_under_ref(Edition::E2021, Some(Edition::E2024)), std::vec![DiagCode::BindingModifier2024]);
    assert_eq!(mut_under_ref(Edition::E2021, None), Vec::<DiagCode>::new());
}

/// A 2021 macro's `&y` under the `ref` default mode in a 2024 body: no error.
#[test]
fn a_2021_macros_ref_pattern_in_a_2024_body_is_not_refused() {
    assert_eq!(ref_under_ref(Edition::E2024, Some(Edition::E2021)), Vec::<DiagCode>::new());
}

/// The negative twin: the same `&y` written in the 2024 body is the 2024 error.
#[test]
fn a_2024_ref_pattern_under_ref_is_refused() {
    assert_eq!(ref_under_ref(Edition::E2024, None), std::vec![DiagCode::BindingModifier2024]);
    assert_eq!(ref_under_ref(Edition::E2021, None), Vec::<DiagCode>::new());
}

/// `fn inspect(value: T) { let PAT = value; }` isolates the pattern rules from
/// match exhaustiveness. The fixture has a single constructor in each case.
fn destructure(mut fx: Fx, key: ItemKey, make: impl FnOnce(&mut Bb) -> PatId) -> crate::Checked<'static> {
    let ty = fx.adt(key, &[]);
    destructure_ty(fx, ty, make)
}

fn destructure_ty(mut fx: Fx, ty: PTy, make: impl FnOnce(&mut Bb) -> PatId) -> crate::Checked<'static> {
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unit = fx.unit();
    let owner = fx.func("inspect", 0, &[ty], unit, Vec::new());
    fx.finish();
    let mut b = Bb::new();
    let value = b.param("value");
    let pat = make(&mut b);
    let init = b.local(value);
    let stmt = b.let_(pat, None, init);
    let root = b.block(&[stmt], None);
    check_body(&fx, &b, owner, root, Plant::None, InferPlant::None)
}

#[test]
fn named_patterns_only_skip_private_fields_with_rest() {
    for (name, rest, want) in [
        ("a", true, None),
        ("a", false, Some(DiagCode::MissingFieldPats)),
        ("b", true, Some(DiagCode::PrivateField)),
    ] {
        let mut fx = Fx::new();
        let u = fx.u8();
        let k = fx.strukt("P", 0, &[("a", u), ("b", u)]);
        fx.hide_member(k, "b");
        let c = destructure(fx, k, |b| {
            let x = b.bind("x");
            b.struct_pat(&["P"], &[(name, x)], rest)
        });
        assert_eq!(c.diags.iter().map(|d| d.code).collect::<Vec<_>>(), want.into_iter().collect::<Vec<_>>());
        assert!(c.reads.holds(&Question::MemberVisible(k, Name::of(name))));
    }
}

#[test]
fn tuple_patterns_require_constructor_visibility_even_with_rest() {
    for (count, rest, want) in [
        (0, Some(0), Some(DiagCode::PrivateField)),
        (1, Some(1), Some(DiagCode::PrivateField)),
        (1, Some(0), Some(DiagCode::PrivateField)),
        (2, None, Some(DiagCode::PrivateField)),
        (1, None, Some(DiagCode::PatternArity)),
        (1, Some(2), Some(DiagCode::PatternArity)),
    ] {
        let mut fx = Fx::new();
        let u = fx.u8();
        let k = fx.tuple_strukt("P", 0, &[u, u]);
        fx.use_path("P", Def::Ctor { adt: k, variant: 0, kind: CtorKind::Tuple });
        fx.hide_member(k, "1");
        let c = destructure(fx, k, |b| {
            let elems: Vec<_> = (0..count).map(|_| b.wild()).collect();
            b.variant_pat_rest(&["P"], &elems, rest)
        });
        assert_eq!(c.diags.iter().map(|d| d.code).collect::<Vec<_>>(), want.into_iter().collect::<Vec<_>>());
        if want == Some(DiagCode::PrivateField) {
            assert_eq!(c.diags[0].name, Some(Name::of_index(1)));
        }
    }
}

#[test]
fn foreign_non_exhaustive_shapes_require_rest_and_hide_tuple_struct_constructors() {
    for foreign in [false, true] {
        for rest in [false, true] {
            for tuple in [false, true] {
                let mut fx = Fx::new();
                let u = fx.u8();
                let k = if tuple {
                    let k = fx.tuple_strukt("P", 0, &[u]);
                    fx.use_path("P", Def::Ctor { adt: k, variant: 0, kind: CtorKind::Tuple });
                    k
                } else {
                    fx.strukt("P", 0, &[("a", u)])
                };
                fx.set_attrs(k, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE));
                if foreign {
                    fx.set_foreign(k);
                }
                let c = destructure(fx, k, |b| {
                    let x = b.bind("x");
                    if tuple {
                        b.variant_pat_rest(&["P"], &[x], rest.then_some(1))
                    } else {
                        b.struct_pat(&["P"], &[("a", x)], rest)
                    }
                });
                assert_eq!(c.diags.len(), usize::from(foreign && (!rest || tuple)));
                if !rest || tuple {
                    assert!(c.reads.holds(&Question::SameCrate(k)));
                    if foreign {
                        assert_eq!(c.diags[0].code, DiagCode::MissingFieldPats);
                    }
                }
            }
        }
    }
}

#[test]
fn variant_non_exhaustiveness_is_independent_of_the_enum() {
    for kind in [CtorKind::Unit, CtorKind::Tuple, CtorKind::Braces] {
        for on_variant in [false, true] {
            let mut fx = Fx::new();
            let u = fx.u8();
            let tuple = [("0", u)];
            let named = [("a", u)];
            let fields: &[(&str, PTy)] = match kind {
                CtorKind::Unit => &[],
                CtorKind::Tuple => &tuple,
                CtorKind::Braces => &named,
            };
            let (k, vs) = fx.enum_full("E", 0, &[("V", kind, fields)]);
            fx.set_foreign(k);
            fx.set_attrs(if on_variant { vs[0] } else { k }, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE));
            let c = destructure(fx, k, |b| match kind {
                CtorKind::Unit => b.path_pat(&["E", "V"]),
                CtorKind::Tuple => {
                    let x = b.wild();
                    b.variant_pat(&["E", "V"], &[x])
                }
                CtorKind::Braces => {
                    let x = b.wild();
                    b.struct_pat(&["E", "V"], &[("a", x)], false)
                }
            });
            assert!(c.reads.holds(&Question::Attrs(vs[0])));
            assert_eq!(c.diags.len(), usize::from(on_variant));
            if on_variant {
                assert!(c.reads.holds(&Question::SameCrate(k)));
                assert_eq!(c.diags[0].code, DiagCode::MissingFieldPats);
            }
        }
    }
}

#[test]
fn ordinary_function_cannot_stand_in_for_a_tuple_constructor() {
    let mut fx = Fx::new();
    let u = fx.u8();
    let k = fx.strukt("P", 0, &[("a", u)]);
    let p = fx.adt(k, &[]);
    fx.func("make", 0, &[u], p, Vec::new());
    let c = destructure(fx, k, |b| {
        let x = b.wild();
        b.variant_pat(&["make"], &[x])
    });
    assert!(c.diags.iter().any(|d| d.code == DiagCode::NotAValue));
}

#[test]
fn rest_does_not_let_a_pattern_bind_the_same_field_twice() {
    for (rest, count) in [(false, 2), (true, crate::machine::NAME_HASH_THRESHOLD + 1)] {
        for nominal in [true, false] {
            let mut fx = Fx::new();
            let u = fx.u8();
            let ty = if nominal {
                let k = fx.strukt("P", 0, &[("a", u)]);
                fx.adt(k, &[])
            } else {
                fx.record(&[("a", u)])
            };
            let c = destructure_ty(fx, ty, |b| {
                let fields: Vec<_> = (0..count).map(|_| ("a", b.wild())).collect();
                if nominal { b.struct_pat(&["P"], &fields, rest) } else { b.record_pat(&fields, rest) }
            });
            let want = if nominal { DiagCode::NoSuchFieldPat } else { DiagCode::RowLacksViolated };
            assert!(c.diags.iter().any(|d| d.code == want && d.name == Some(Name::of("a"))));
        }
    }
}

#[test]
fn pattern_peeling_checks_the_last_permitted_reference() {
    for excess in [0, 1] {
        let mut fx = Fx::new();
        let u = fx.u8();
        let mut ty = fx.tuple(&[u]);
        for _ in 0..crate::machine::RECURSION_LIMIT + excess {
            ty = fx.r(Mutbl::Not, ty);
        }
        let c = destructure_ty(fx, ty, |b| {
            let x = b.wild();
            b.tuple_pat(&[x])
        });
        assert_eq!(c.diags.iter().any(|d| d.code == DiagCode::RecursionLimit), excess != 0);
    }
}

#[test]
fn slice_rest_must_name_an_element_before_counting_fixed_patterns() {
    let mut fx = Fx::new();
    let u = fx.u8();
    let array = fx.array(u, 0);
    let slice = fx.ty(PNode::Slice(u));
    let unit = fx.unit();
    let arrays = fx.func("arrays", 0, &[array], unit, Vec::new());
    let slices = fx.func("slices", 0, &[slice], unit, Vec::new());
    fx.finish();
    let mut b = Bb::new();
    let value = b.param("value");
    let pat = b.slice_pat(&[], Some(0));
    let init = b.local(value);
    let stmt = b.let_(pat, None, init);
    let root = b.block(&[stmt], None);
    let alloc = blaze_own::testing::heap().alloc();
    for owner in [arrays, slices] {
        let mut cx = super::InferCtx::new_in(alloc);
        let result = super::check_with(&b.view(owner, root), &fx, &mut cx, &super::Needs::new_in(alloc), Plant::None, alloc);
        assert!(matches!(result, Err(crate::CheckError::Malformed(crate::Malformed::Pat(p))) if p == pat));
    }
}
