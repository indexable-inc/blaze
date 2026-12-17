//! Exercise the typed rule on checked bodies. The ZIR tests cover which source constructs
//! populate the synthetic match list. Here the same body with and without that mark is the control.

use super::{Bb, Checked, Fx, InferCtx, ItemKey, Mutbl, Needs, Outcome, PNode, Plant, check_with};
use crate::TypedFinding;
use crate::body::{BodyView, Expr, Pat};
use crate::ids::{FloatTy, List, PatId};
use crate::portable::PTy;
use crate::world::{CtorKind, Question, TypeAttrs};

fn owner(fx: &mut Fx, input: PTy) -> ItemKey {
    let unit = fx.unit();
    let f = fx.func("inspect", 0, &[input], unit, Default::default());
    fx.finish();
    f
}

fn pair(fx: &mut Fx) -> (ItemKey, PTy) {
    let (key, _) = fx.enum_full("Pair", 0, &[("A", CtorKind::Unit, &[]), ("B", CtorKind::Unit, &[])]);
    (key, fx.adt(key, &[]))
}

fn check(fx: &Fx, body: &BodyView<'_>) -> Checked<'static> {
    let a = blaze_own::testing::heap().alloc();
    let mut tc = InferCtx::new_in(a);
    let c = match check_with(body, fx, &mut tc, &Needs::new_in(a), Plant::None, a).expect("check") {
        Outcome::Done(c) => c,
        Outcome::Need(n) => panic!("unexpected miss: {:?}", n.questions),
    };
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    assert!(c.stalled.is_empty() && c.undecided.is_empty());
    c
}

#[test]
fn first_catch_all_in_each_arm_points_at_the_inner_pattern() {
    let cases: [(&str, fn(&mut Bb) -> (PatId, PatId)); 7] = [
        ("_", |b| { let p = b.wild(); (p, p) }),
        ("other", |b| { let p = b.bind("other"); (p, p) }),
        ("_other", |b| { let p = b.bind("_other"); (p, p) }),
        ("&_", |b| { let p = b.wild(); (b.ref_pat(Mutbl::Not, p), p) }),
        ("x @ _", |b| { let p = b.wild(); (b.bind_sub("x", p), p) }),
        ("A | _", |b| {
            let a = b.path_pat(&["Pair", "A"]);
            let p = b.wild();
            (b.or_pat(&[a, p]), p)
        }),
        ("_ | _", |b| {
            let first = b.wild();
            let second = b.wild();
            (b.or_pat(&[first, second]), first)
        }),
    ];
    for (name, make) in cases {
        let mut fx = Fx::new();
        let (enum_adt, ty) = pair(&mut fx);
        let input = if name == "&_" { fx.r(Mutbl::Not, ty) } else { ty };
        let f = owner(&mut fx, input);
        let mut b = Bb::new();
        let x = b.param("value");
        let scrutinee = b.local(x);
        let (pat, offending) = make(&mut b);
        let unit = b.block(&[], None);
        let root = b.match_(scrutinee, &[(pat, unit)]);
        let body = b.view(f, root);
        let c = check(&fx, &body);
        let at = body.pat_range(offending);
        assert_eq!(&c.findings[..], &[TypedFinding::WildcardEnumMatch { enum_adt, at }], "{name}");
        assert_eq!(c.findings[0].lint(), "wildcard-enum-match");
        assert_eq!(c.findings[0].at(), at);
        assert!(!c.reads.holds(&Question::SameCrate(enum_adt)));
    }
}

#[test]
fn binding_annotated_with_the_scrutinee_enum_still_catches_every_variant() {
    let mut fx = Fx::new();
    let (enum_adt, input) = pair(&mut fx);
    let f = owner(&mut fx, input);
    let mut b = Bb::new();
    let x = b.param("value");
    let scrutinee = b.local(x);
    let other = b.bind("other");
    let annotation = b.ty(PNode::Adt(enum_adt, List::EMPTY));
    let unit = b.block(&[], None);
    let root = b.match_(scrutinee, &[(other, unit)]);
    let mut body = b.view(f, root);
    let mut pats = body.pats.to_vec();
    let Pat::Bind { ty, .. } = &mut pats[other.ix()] else { panic!("expected binding") };
    *ty = Some(annotation);
    body.pats = &pats;
    let c = check(&fx, &body);
    let at = body.pat_range(other);
    assert_eq!(&c.findings[..], &[TypedFinding::WildcardEnumMatch { enum_adt, at }]);
}

#[test]
fn guards_do_not_constrain_variants_but_named_alternatives_do() {
    let mut fx = Fx::new();
    let (enum_adt, ty) = pair(&mut fx);
    let f = owner(&mut fx, ty);
    for guarded in [false, true] {
        let mut b = Bb::new();
        let x = b.param("value");
        let scrutinee = b.local(x);
        let mut arms = std::vec::Vec::new();
        if guarded {
            arms.push((b.wild(), Some(b.bool()), b.block(&[], None)));
            arms.push((b.bind("other"), Some(b.bool()), b.block(&[], None)));
        }
        let a = b.path_pat(&["Pair", "A"]);
        let z = b.path_pat(&["Pair", "B"]);
        arms.push((b.or_pat(&[a, z]), None, b.block(&[], None)));
        let root = b.match_guarded(scrutinee, &arms);
        let body = b.view(f, root);
        let c = check(&fx, &body);
        assert_eq!(c.findings.len(), arms.len() - 1);
        for (finding, &(pat, _, _)) in c.findings.iter().zip(&arms) {
            assert_eq!(*finding, TypedFinding::WildcardEnumMatch { enum_adt, at: body.pat_range(pat) });
        }
    }
}

#[test]
fn a_guard_without_exhaustive_arms_reports_only_the_type_error() {
    let mut fx = Fx::new();
    let (_, ty) = pair(&mut fx);
    let f = owner(&mut fx, ty);
    let mut b = Bb::new();
    let x = b.param("value");
    let scrutinee = b.local(x);
    let arms = [(b.wild(), Some(b.bool()), b.block(&[], None))];
    let root = b.match_guarded(scrutinee, &arms);
    let c = super::check_body(&fx, &b, f, root, Plant::None, super::InferPlant::None);
    assert!(c.diags.iter().any(|d| d.code == super::DiagCode::NonExhaustiveMatch));
    assert!(c.findings.is_empty());
}

#[test]
fn named_variants_may_have_guards_and_wildcard_fields() {
    let mut fx = Fx::new();
    let n = fx.u32();
    let (key, _) = fx.enum_full("Value", 0, &[("A", CtorKind::Tuple, &[("0", n)]), ("B", CtorKind::Unit, &[])]);
    let ty = fx.adt(key, &[]);
    let f = owner(&mut fx, ty);
    let mut b = Bb::new();
    let param = b.param("value");
    let scrutinee = b.local(param);
    let x = b.bind("x");
    let guarded = b.variant_pat(&["Value", "A"], &[x]);
    let wild = b.wild();
    let a = b.variant_pat(&["Value", "A"], &[wild]);
    let z = b.path_pat(&["Value", "B"]);
    let arms = [
        (guarded, Some(b.bool()), b.block(&[], None)),
        (a, None, b.block(&[], None)),
        (z, None, b.block(&[], None)),
    ];
    let root = b.match_guarded(scrutinee, &arms);
    assert!(check(&fx, &b.view(f, root)).findings.is_empty());
}

#[test]
fn only_foreign_non_exhaustive_enums_require_a_catch_all() {
    for (foreign, non_exhaustive) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut fx = Fx::new();
        let (key, ty) = pair(&mut fx);
        if non_exhaustive {
            fx.set_attrs(key, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE));
        }
        if foreign {
            fx.set_foreign(key);
        }
        let f = owner(&mut fx, ty);
        let mut b = Bb::new();
        let x = b.param("value");
        let scrutinee = b.local(x);
        let arms = [(b.wild(), b.block(&[], None))];
        let root = b.match_(scrutinee, &arms);
        let mut body = b.view(f, root);
        let c = check(&fx, &body);
        assert_eq!(c.reads.holds(&Question::SameCrate(key)), non_exhaustive);
        assert_eq!(c.findings.len(), usize::from(!(foreign && non_exhaustive)));
        // The record stores the questions for the next check. Answer digests live in its key.
        let alloc = blaze_own::testing::heap().alloc();
        let bytes = crate::checked_record::encode(&c, alloc).expect("encode checked match");
        let decoded = crate::checked_record::decode(&bytes, alloc).expect("decode checked match");
        assert_eq!(decoded.needs.questions.contains(&Question::SameCrate(key)), non_exhaustive);
        // Generated matches (for, ?, ?: and matches!) never ask the lint's ownership question.
        let generated = [root];
        body.synthetic_matches = &generated;
        let c = check(&fx, &body);
        assert!(c.findings.is_empty());
        assert!(!c.reads.holds(&Question::SameCrate(key)));
    }
}

#[test]
fn listing_every_known_variant_needs_a_default_only_for_foreign_open_enums() {
    for foreign in [false, true] {
        let mut fx = Fx::new();
        let (key, ty) = pair(&mut fx);
        fx.set_attrs(key, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE));
        if foreign {
            fx.set_foreign(key);
        }
        let f = owner(&mut fx, ty);
        let mut b = Bb::new();
        let x = b.param("value");
        let scrutinee = b.local(x);
        let a = b.path_pat(&["Pair", "A"]);
        let z = b.path_pat(&["Pair", "B"]);
        let either = b.or_pat(&[a, z]);
        let arms = [
            (either, None, b.block(&[], None)),
            (b.wild(), Some(b.bool()), b.block(&[], None)),
        ];
        let root = b.match_guarded(scrutinee, &arms);
        let c = super::check_body(&fx, &b, f, root, Plant::None, super::InferPlant::None);
        assert_eq!(c.diags.len(), usize::from(foreign), "{:?}", c.diags);
        assert_eq!(c.diags.iter().any(|d| d.code == super::DiagCode::NonExhaustiveMatch), foreign);
        assert!(c.reads.holds(&Question::SameCrate(key)));
    }
}

#[test]
fn future_variant_must_be_covered_for_each_tuple_suffix() {
    for complete in [false, true] {
        let mut fx = Fx::new();
        let (key, inner) = pair(&mut fx);
        fx.set_attrs(key, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE));
        fx.set_foreign(key);
        let boolean = fx.ty(PNode::Bool);
        let tuple = fx.tuple(&[inner, boolean]);
        let wrapper = fx.strukt("Wrapper", 0, &[("value", tuple)]);
        let input = fx.adt(wrapper, &[]);
        let f = owner(&mut fx, input);
        let mut b = Bb::new();
        let x = b.param("value");
        let scrutinee = b.local(x);
        let a = b.path_pat(&["Pair", "A"]);
        let z = b.path_pat(&["Pair", "B"]);
        let either = b.or_pat(&[a, z]);
        let any = b.wild();
        let known = b.tuple_pat(&[either, any]);
        let known = b.struct_pat(&["Wrapper"], &[("value", known)], false);
        let any = b.wild();
        let suffix = if complete { b.wild() } else { b.lit_pat(crate::body::Lit::Bool(true)) };
        let default = b.tuple_pat(&[any, suffix]);
        let default = b.struct_pat(&["Wrapper"], &[("value", default)], false);
        let arms = [(known, b.block(&[], None)), (default, b.block(&[], None))];
        let root = b.match_(scrutinee, &arms);
        let c = super::check_body(&fx, &b, f, root, Plant::None, super::InferPlant::None);
        assert_eq!(c.diags.len(), usize::from(!complete), "{:?}", c.diags);
        assert_eq!(c.diags.iter().any(|d| d.code == super::DiagCode::NonExhaustiveMatch), !complete);
        assert!(c.reads.holds(&Question::SameCrate(key)));
    }
}

#[test]
fn open_enum_is_inhabited_even_without_a_live_variant() {
    for empty in [false, true] {
        let mut fx = Fx::new();
        let never = fx.never();
        let (key, _) = if empty {
            fx.enum_full("Open", 0, &[])
        } else {
            fx.enum_full("Open", 0, &[("Dead", CtorKind::Tuple, &[("0", never)])])
        };
        fx.set_attrs(key, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE));
        fx.set_foreign(key);
        let inner = fx.adt(key, &[]);
        let (outer, _) = fx.enum_full("Outer", 0, &[
            ("Unit", CtorKind::Unit, &[]),
            ("Future", CtorKind::Tuple, &[("0", inner)]),
        ]);
        let input = fx.adt(outer, &[]);
        let f = owner(&mut fx, input);
        let mut b = Bb::new();
        let x = b.param("value");
        let scrutinee = b.local(x);
        let arms = [(b.path_pat(&["Outer", "Unit"]), b.block(&[], None))];
        let root = b.match_(scrutinee, &arms);
        // The lint only sees Outer. The nested ownership query must come from
        // the exhaustiveness proof and block publication until answered.
        fx.withhold(Question::SameCrate(key));
        let alloc = blaze_own::testing::heap().alloc();
        let mut tc = InferCtx::new_in(alloc);
        let result = check_with(&b.view(f, root), &fx, &mut tc, &Needs::new_in(alloc), Plant::None, alloc).expect("check");
        assert!(matches!(result, Outcome::Need(n) if n.questions.contains(&Question::SameCrate(key))));
        fx.clear_withheld();
        let c = super::check_body(&fx, &b, f, root, Plant::None, super::InferPlant::None);
        assert!(c.diags.iter().any(|d| d.code == super::DiagCode::NonExhaustiveMatch));
        assert!(c.reads.holds(&Question::SameCrate(key)));
    }
}

#[test]
fn a_private_never_field_cannot_prove_emptiness() {
    let mut fx = Fx::new();
    let never = fx.never();
    let key = fx.strukt("Secret", 0, &[("hidden", never)]);
    fx.hide_member(key, "hidden");
    let ty = fx.adt(key, &[]);
    let f = owner(&mut fx, ty);
    let mut b = Bb::new();
    let x = b.param("value");
    let scrutinee = b.local(x);
    let root = b.match_(scrutinee, &[]);
    let c = super::check_body(&fx, &b, f, root, Plant::None, super::InferPlant::None);
    assert!(c.diags.iter().any(|d| d.code == super::DiagCode::NonExhaustiveMatch));
}

#[test]
fn if_let_and_while_let_are_not_matches() {
    let mut fx = Fx::new();
    let (_, ty) = pair(&mut fx);
    let f = owner(&mut fx, ty);
    for in_loop in [false, true] {
        let mut b = Bb::new();
        let x = b.param("value");
        let init = b.local(x);
        let pat = b.wild();
        let cond = b.e(Expr::Let { pat, init });
        let then = b.block(&[], None);
        let root = if in_loop {
            let brk = b.break_(init);
            let exit = b.block(&[], Some(brk));
            let branch = b.if_(cond, then, Some(exit));
            let block = b.block(&[], Some(branch));
            let lp = b.loop_(block);
            b.patch_break_target(brk, lp);
            lp
        } else {
            b.if_(cond, then, None)
        };
        assert!(check(&fx, &b.view(f, root)).findings.is_empty());
    }
}

#[test]
fn a_wildcard_on_a_non_enum_is_clean() {
    let inputs: [fn(&mut Fx) -> PTy; 8] = [
        Fx::u32,
        |fx| { let s = fx.ty(PNode::Str); fx.r(Mutbl::Not, s) },
        |fx| fx.ty(PNode::Char),
        |fx| {
            let n = fx.u32();
            let s = fx.ty(PNode::Slice(n));
            fx.r(Mutbl::Not, s)
        },
        |fx| { let n = fx.u32(); fx.tuple(&[n, n]) },
        |fx| fx.ty(PNode::Float(FloatTy::F32)),
        |fx| fx.ty(PNode::Float(FloatTy::F64)),
        |fx| {
            let n = fx.u32();
            let key = fx.strukt("Point", 0, &[("x", n), ("y", n)]);
            fx.adt(key, &[])
        },
    ];
    for make in inputs {
        let mut fx = Fx::new();
        let ty = make(&mut fx);
        let f = owner(&mut fx, ty);
        let mut b = Bb::new();
        let x = b.param("value");
        let scrutinee = b.local(x);
        let arms = [(b.wild(), b.block(&[], None))];
        let root = b.match_(scrutinee, &arms);
        assert!(check(&fx, &b.view(f, root)).findings.is_empty());
    }
}
