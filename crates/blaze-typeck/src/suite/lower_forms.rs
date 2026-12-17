//! Bodies in the forms the ZIR conversion makes, checked by
//! `InferCtx`, each with the expected type of every expression and binding and the rule it
//! follows. The world is the ladder's rung 7c ([`crate::fixture::rung_7c`]).
//!
//! `?` reaches the body as blaze-zir's `try_op` builds it, its paths lang items
//! (`BodyPath::lang`), resolved by `World::lang_path`.

use std::format;
use std::string::String;
use std::vec::Vec;

use super::{Want, callee, check_body, expect};
use crate::columns::{AdjustKind, UnionPat};
use crate::diag::DiagCode;
use crate::fixture::{Bb, rung_7c, rung_7c_without_option_lang_items};
use crate::ids::{ExprId, PatId, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::portable::PNode;
use crate::world::{CtorKind, Def};

/// The checker's invariant on itself: a body with no diagnostic and nothing left to ask names
/// every type it records, so the passes after it never meet "unknown". The world here answers a
/// signature whose output is the error type (input no correct world gives): the call checks
/// with no diagnostic, and the record would carry the error type as the call's type; the
/// writeback refuses it, naming the expression (`CheckError::UnknownInCleanBody`). Without the
/// scan this body passed as clean (the ladder's walk met the same silence on `?`, 2026-11-16).
#[test]
fn a_clean_body_never_records_an_unknown_type() {
    use crate::error::{CheckError, Recorded};
    use crate::fixture::Fx;
    use crate::{Outcome, check_with};
    use crate::world::Needs;
    use crate::InferCtx;
    let mut fx = Fx::new();
    let unit = fx.unit();
    let err = fx.ty(PNode::Error);
    let mystery = fx.func("mystery", 0, &[], err, Vec::new());
    let owner = fx.func("f", 0, &[], unit, Vec::new());
    fx.use_path("mystery", Def::Fn(mystery));
    fx.finish();
    let mut b = Bb::new();
    let callee_e = b.path(&["mystery"]);
    let call = b.call(callee_e, &[]);
    let s0 = b.semi(call);
    let root = b.block(&[s0], None);
    let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
    let got = check_with(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(blaze_own::testing::heap().alloc()), Plant::None, blaze_own::testing::heap().alloc());
    match got {
        Err(CheckError::UnknownInCleanBody { at }) => assert_eq!(at, Recorded::ExprTy(call)),
        Ok(Outcome::Done(c)) => panic!("a clean record with an unknown type passed: {} diagnostics", c.diags.len()),
        Ok(Outcome::Need(n)) => panic!("the world missed {:?}", n.questions),
        Err(e) => panic!("{e:?}"),
    }
}

/// An expression no list or parent holds is the lowering's mistake, refused by name: the lowering
/// once lowered a `format_args!` template as a string literal, read its text, and left the node
/// in the body (core's `panic_bounds_check`, the first library body every program reaches,
/// 2026-11-16). Without the `reached` scan this was `UnknownInCleanBody { at: ExprTy(..) }`,
/// which reads as a type the checker could not name.
#[test]
fn an_expression_no_list_holds_is_refused_by_name() {
    use crate::error::{CheckError, Malformed};
    use crate::fixture::Fx;
    use crate::world::Needs;
    use crate::{InferCtx, check_with};
    let mut fx = Fx::new();
    let unit = fx.unit();
    let owner = fx.func("f", 0, &[], unit, Vec::new());
    fx.finish();
    let mut b = Bb::new();
    let orphan = b.int(None);
    let root = b.block(&[], None);
    let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
    match check_with(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(blaze_own::testing::heap().alloc()), Plant::None, blaze_own::testing::heap().alloc()) {
        Err(CheckError::Malformed(Malformed::Unreached(x))) => assert_eq!(x, orphan),
        other => panic!("an unplaced literal must be refused as unreached: {:?}", other.map(|_| ())),
    }
}

/// The Reference, "Block expressions": a block with no final operand has type `()` unless it
/// diverges, so `fn f() -> u8 { 1; }` is E0308 (rustc's `coerce_forced_unit`). The mismatch is
/// the block's: it carries the block's own range. It once carried the body's empty place
/// (`At::Body`) and every such finding stopped the check as `DiagWithoutPlace` (13 bstd bodies,
/// a `panic!` as a match arm, 2026-11-16).
#[test]
fn a_forced_unit_mismatch_carries_the_blocks_range() {
    use crate::fixture::Fx;
    let mut fx = Fx::new();
    let u8_ = fx.u8();
    let owner = fx.func("f", 0, &[], u8_, Vec::new());
    fx.finish();
    let mut b = Bb::new();
    let one = b.int(None);
    let s = b.semi(one);
    let root = b.block(&[s], None);
    let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    let codes: Vec<DiagCode> = c.diags.iter().map(|d| d.code).collect();
    assert_eq!(codes, [DiagCode::Mismatch], "one E0308");
    assert!(c.diags[0].at.end > c.diags[0].at.start, "the mismatch has the block's place: {:?}", c.diags[0].at);
}

/// Negative impls. The Reference, "Special types and traits", auto traits: "if `T` implements
/// an auto trait then ... `*const T`, `*mut T` ... implement it" unless "a negative
/// implementation" is written, and the pinned core writes `impl<T: PointeeSized> !Send for
/// *const T` (library/core/src/marker.rs). So `*const u8: Send` does NOT hold. A world that
/// answered every impl as positive (blaze-typeck's facts bridge did, 2026-11-16) made that
/// impl a positive `Send` impl and the call below checked clean; a world with no impl at all
/// proves it structurally from `u8: Send`, the wrong answer front2 gives today while its heads
/// refuse `impl !Trait`.
#[test]
fn a_negative_impl_keeps_an_auto_trait_from_holding() {
    use crate::ids::Mutbl;
    use crate::world::ImplPolarity;
    use crate::fixture::Fx;
    let mut fx = Fx::new();
    let send = fx.tr("Send", 1, Vec::new(), &[]);
    fx.auto(send);
    let unit = fx.unit();
    let t = fx.param(0);
    let ptr_t = fx.ty(PNode::Ptr(Mutbl::Not, t));
    let neg = fx.imp("impl<T> !Send for *const T", 1, ptr_t, Some((send, &[])), &[], Vec::new());
    fx.set_polarity(neg, ImplPolarity::Negative);
    let u8_ = fx.u8();
    let ptr_u8 = fx.ty(PNode::Ptr(Mutbl::Not, u8_));
    let bound = fx.bound(send, &[t]);
    let need = fx.func("need_send", 1, &[t], unit, std::vec![bound]);
    let mk = fx.func("mk", 0, &[], ptr_u8, Vec::new());
    let owner = fx.func("f", 0, &[], unit, Vec::new());
    fx.use_path("need_send", Def::Fn(need));
    fx.use_path("mk", Def::Fn(mk));
    fx.finish();
    let mut b = Bb::new();
    let mk_e = b.path(&["mk"]);
    let made = b.call(mk_e, &[]);
    let need_e = b.path(&["need_send"]);
    let call = b.call(need_e, &[made]);
    let s0 = b.semi(call);
    let root = b.block(&[s0], None);
    let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    let codes: Vec<DiagCode> = c.diags.iter().map(|d| d.code).collect();
    assert!(!codes.is_empty(), "`*const u8: Send` must not hold under `impl<T> !Send for *const T`: the call checked clean");
}

/// The front end once answered an impl header's trait arguments WITH `Self` first, where
/// `ImplHeader::trait_args` means those after `Self` (`ArgsAfterSelf`); every trait goal then
/// silently matched no impl. The Reference, "Implementations": "trait implementations ... the
/// trait being implemented" with its generic arguments; `Self` is the implementing type, not one
/// of them. Here `impl From<Missing> for Error` answers `[Error, Missing]` for `From`'s one
/// parameter besides `Self`: the checker refuses it where the answer enters, naming the impl.
#[test]
fn an_impl_header_with_self_first_is_refused_by_name() {
    use crate::error::CheckError;
    use crate::{InferCtx, Outcome, check_with};
    use crate::world::Needs;
    let (mut fx, s) = rung_7c();
    let bad = fx.key_of("impl From<Missing> for Error");
    let from = fx.key_of("From");
    fx.answer_self_first(bad);
    let mut b = Bb::new();
    let _cx = b.param("cx");
    let io = b.param("io");
    let e0 = b.local(io);
    let e1 = b.method(e0, "need_out", &[]);
    let e9 = b.try_op(e1);
    let s0 = b.semi(e9);
    let ok = b.path(&["Ok"]);
    let unit = b.tuple(&[]);
    let call = b.call(ok, &[unit]);
    let root = b.block(&[s0], Some(call));
    let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
    match check_with(&b.view(s.main, root), &fx, &mut cx, &Needs::new_in(blaze_own::testing::heap().alloc()), Plant::None, blaze_own::testing::heap().alloc()) {
        Err(CheckError::ImplTraitArity { impl_, trait_, expected, got }) => {
            assert_eq!((impl_, trait_, expected, got), (bad, from, 1, 2));
        }
        Ok(Outcome::Done(c)) => panic!("a self-first impl header passed with {} diagnostics", c.diags.len()),
        Ok(Outcome::Need(n)) => panic!("the world missed {:?}", n.questions),
        Err(e) => panic!("{e:?}"),
    }
}

/// ```text
/// fn main(cx: &Cx, io: Io) -> Result<(), Error> {
///     io.need_out()?.line(cx, "Hello, world!")?;
///     Ok(())
/// }
/// ```
/// Each `?` is `match Try::branch(e) { ControlFlow::Break(residual) => return
/// FromResidual::from_residual(residual), ControlFlow::Continue(val) => val }` (rustc_ast_lowering
/// `lower_expr_try`). `Try::branch` is a trait fn by path: `Self` a fresh variable, unified
/// with the argument, `Self: Try` selecting the `Result` impl (`instantiate_value_path`, the
/// fn's predicates); its output `ControlFlow<Self::Residual, Self::Output>` normalizes through
/// that impl to `ControlFlow<Result<Infallible, Missing>, Out>`. `from_residual` takes `Self`
/// from the `return`'s coercion to the fn's output (`check_expr_return`) and `R` from its
/// argument; `Result<(), Error>: FromResidual<Result<Infallible, Missing>>` holds by the impl
/// and its where-clause `Error: From<Missing>`. The `Break` arm diverges (`!`, coerced in the
/// match: `check_match`'s `CoerceMany`), so the match is the `Continue` payload's type.
#[test]
fn question_mark_through_try_and_from_residual() {
    let (fx, s) = rung_7c();
    let mut b = Bb::new();
    let cx = b.param("cx");
    let io = b.param("io");
    let e0 = b.local(io);
    let e1 = b.method(e0, "need_out", &[]);
    let e9 = b.try_op(e1);
    let e10 = b.local(cx);
    let e11 = b.str_();
    let e12 = b.method(e9, "line", &[e10, e11]);
    let e20 = b.try_op(e12);
    let s0 = b.semi(e20);
    let e21 = b.path(&["Ok"]);
    let e22 = b.tuple(&[]);
    let e23 = b.call(e21, &[e22]);
    let root = b.block(&[s0], Some(e23));
    assert_eq!(root, ExprId(24));
    let c = check_body(&fx, &b, s.main, root, Plant::None, InferPlant::None);
    expect(
        &fx,
        &b,
        &c,
        &Want {
            exprs: &[
                (ExprId(0), "Io"),
                (ExprId(1), "Result<Out, Missing>"),
                (ExprId(2), "fn branch<Result<Out, Missing>>"),
                (ExprId(3), "ControlFlow<Result<Infallible, Missing>, Out>"),
                (ExprId(4), "fn from_residual<Result<(), Error>, Result<Infallible, Missing>>"),
                (ExprId(5), "Result<Infallible, Missing>"),
                (ExprId(6), "Result<(), Error>"),
                (ExprId(7), "!"),
                (ExprId(8), "Out"),
                (ExprId(9), "Out"),
                (ExprId(10), "&Cx"),
                (ExprId(11), "&str"),
                (ExprId(12), "Result<(), OutError>"),
                (ExprId(13), "fn branch<Result<(), OutError>>"),
                (ExprId(14), "ControlFlow<Result<Infallible, OutError>, ()>"),
                (ExprId(15), "fn from_residual<Result<(), Error>, Result<Infallible, OutError>>"),
                (ExprId(16), "Result<Infallible, OutError>"),
                (ExprId(17), "Result<(), Error>"),
                (ExprId(18), "!"),
                (ExprId(19), "()"),
                (ExprId(20), "()"),
                (ExprId(21), "fn Result::Ok<(), Error>"),
                (ExprId(22), "()"),
                (ExprId(23), "Result<(), Error>"),
                (ExprId(24), "Result<(), Error>"),
            ],
            pats: &[
                (PatId(0), "&Cx"),
                (PatId(1), "Io"),
                (PatId(2), "Result<Infallible, Missing>"),
                (PatId(4), "Out"),
                (PatId(6), "Result<Infallible, OutError>"),
                (PatId(8), "()"),
            ],
            diags: &[],
        },
    );
    assert_eq!(callee(&fx, &c, ExprId(1)), "need_out<>");
    assert_eq!(callee(&fx, &c, ExprId(3)), "branch<Result<Out, Missing>>");
    assert_eq!(callee(&fx, &c, ExprId(6)), "from_residual<Result<(), Error>, Result<Infallible, Missing>>");
    assert_eq!(callee(&fx, &c, ExprId(12)), "line<>");
    // The resolutions the backend switches on: each `?`'s arms name `ControlFlow`'s variants.
    let defs: Vec<(PatId, Def)> =
        c.pat_defs.column::<0>().iter().copied().zip(c.pat_defs.column::<1>().iter().copied()).collect();
    let brk = Def::Ctor { adt: s.control_flow, variant: 1, kind: CtorKind::Tuple };
    let cont = Def::Ctor { adt: s.control_flow, variant: 0, kind: CtorKind::Tuple };
    assert_eq!(defs, std::vec![(PatId(3), brk), (PatId(5), cont), (PatId(7), brk), (PatId(9), cont)]);
    let ok = Def::Ctor { adt: s.result, variant: 0, kind: CtorKind::Tuple };
    let edefs: Vec<(ExprId, Def)> =
        c.expr_defs.column::<0>().iter().copied().zip(c.expr_defs.column::<1>().iter().copied()).collect();
    assert!(edefs.contains(&(ExprId(21), ok)), "{edefs:?}");
}

/// ```text
/// fn bad(io: Io) -> u32 { io.need_out()?; 0 }
/// ```
/// `u32: FromResidual<Result<Infallible, Missing>>` has no impl: E0277 at the `from_residual`
/// path whose predicate it is (rustc reports it at the `?`; the range is the desugaring's).
#[test]
fn question_mark_in_a_fn_returning_no_try() {
    let (fx, s) = rung_7c();
    let mut b = Bb::new();
    let io = b.param("io");
    let e0 = b.local(io);
    let e1 = b.method(e0, "need_out", &[]);
    let e9 = b.try_op(e1);
    let s0 = b.semi(e9);
    let e10 = b.int(None);
    let root = b.block(&[s0], Some(e10));
    let c = check_body(&fx, &b, s.bad, root, Plant::None, InferPlant::None);
    expect(
        &fx,
        &b,
        &c,
        &Want {
            exprs: &[
                (ExprId(0), "Io"),
                (ExprId(1), "Result<Out, Missing>"),
                (ExprId(2), "fn branch<Result<Out, Missing>>"),
                (ExprId(3), "ControlFlow<Result<Infallible, Missing>, Out>"),
                (ExprId(4), "fn from_residual<u32, Result<Infallible, Missing>>"),
                (ExprId(5), "Result<Infallible, Missing>"),
                (ExprId(6), "u32"),
                (ExprId(7), "!"),
                (ExprId(8), "Out"),
                (ExprId(9), "Out"),
                (ExprId(10), "u32"),
                (ExprId(11), "u32"),
            ],
            pats: &[(PatId(0), "Io")],
            diags: &[(DiagCode::Unsatisfied, ExprId(4))],
        },
    );
    // The finding names the goal entire: `u32: FromResidual<Result<Infallible, Missing>>` (no
    // impl of `FromResidual` for `u32`, so no leaf under it).
    let d = c.diags[0];
    let want = "u32: FromResidual<Result<Infallible, Missing>>";
    assert_eq!(d.because.map(|b| bound_name(&fx, c.types.view(), b)), Some(String::from(want)), "{d:?}");
    let shown = |t: Option<crate::portable::PTy>| t.map(|t| super::show(&fx, c.types.view(), t));
    assert_eq!(shown(d.found), Some("u32".into()));
}

/// An unmet goal printed: `Self: Trait<A, ..>`, or `<Self as Trait<..>>::name == Term`.
fn goal_shown(fx: &crate::fixture::Fx, types: crate::portable::PTys<'_>, g: crate::diag::UnmetGoal) -> String {
    use crate::diag::UnmetGoal;
    let (UnmetGoal::Trait { trait_, args } | UnmetGoal::Projection { trait_, args, .. }) = g;
    let all: Vec<String> = types.list(args).expect("in the table").iter().map(|&t| super::show(fx, types, t)).collect();
    let (self_, rest) = all.split_first().map_or(("?", &[][..]), |(s, r)| (s.as_str(), r));
    let tr = if rest.is_empty() { String::from(fx.name_of(trait_)) } else { format!("{}<{}>", fx.name_of(trait_), rest.join(", ")) };
    match g {
        UnmetGoal::Trait { .. } => format!("{self_}: {tr}"),
        UnmetGoal::Projection { name, term, .. } => format!("<{self_} as {tr}>::{name:?} == {}", super::show(fx, types, term)),
    }
}

/// A finding's reason printed: the unmet goal, and the leaf under it after "because".
fn bound_name(fx: &crate::fixture::Fx, types: crate::portable::PTys<'_>, b: crate::diag::Because) -> String {
    match b {
        crate::diag::Because::Unmet { goal, leaf: None } => goal_shown(fx, types, goal),
        crate::diag::Because::Unmet { goal, leaf: Some(l) } => format!("{} because {}", goal_shown(fx, types, goal), goal_shown(fx, types, l)),
        other => format!("{other:?}"),
    }
}

/// Both conversions belong to trait selection, even though a union occurs in the residual.
fn check_trait_residual(
    mut fx: crate::fixture::Fx,
    items: crate::fixture::Rung7c,
    input: crate::portable::PTy,
    output: crate::portable::PTy,
    expected: crate::ids::ItemKey,
) {
    let io = fx.adt(fx.key_of("Io"), &[]);
    let io_ref = fx.r(crate::ids::Mutbl::Not, io);
    let methods = fx.key_of("impl Io");
    fx.impl_fn(methods, "start", true, &[io_ref], input);
    fx.impl_fn(methods, "finish", true, &[io_ref], output);
    let owner = fx.func("propagate", 0, &[io], output, Vec::new());
    fx.finish();
    let (b, root) = one_try("start", "finish");
    let mut c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    assert_eq!(c.try_adjustment_of(ExprId(9)), None);
    assert_eq!(selected_impl(&fx, items.from_residual_tr, &mut c, ExprId(6)), Some(expected));
}

#[test]
fn question_mark_uses_explicit_from_for_a_union_source() {
    let (mut fx, items) = rung_7c();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let source = fx.ty(PNode::Union(members));
    let app = fx.strukt("AppErr", 0, &[]);
    let target = fx.adt(app, &[]);
    let from = fx.key_of("From");
    fx.imp("impl From<bool | char> for AppErr", 0, target, Some((from, &[source])), &[], Vec::new());
    let ok = fx.u8();
    let input = fx.adt(items.result, &[ok, source]);
    let output = fx.adt(items.result, &[ok, target]);
    let expected = items.result_from_residual;
    check_trait_residual(fx, items, input, output, expected);
}

#[test]
fn question_mark_uses_explicit_from_for_a_non_member_of_the_destination_union() {
    let (mut fx, items) = rung_7c();
    let local = fx.strukt("LocalErr", 0, &[]);
    let source = fx.adt(local, &[]);
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let target = fx.ty(PNode::Union(members));
    let from = fx.key_of("From");
    fx.imp("impl From<LocalErr> for bool | char", 0, target, Some((from, &[source])), &[], Vec::new());
    let ok = fx.u8();
    let input = fx.adt(items.result, &[ok, source]);
    let output = fx.adt(items.result, &[ok, target]);
    let expected = items.result_from_residual;
    check_trait_residual(fx, items, input, output, expected);
}

#[test]
fn question_mark_uses_explicit_from_without_widening_a_referent() {
    use crate::ids::Mutbl;

    for explicit in [false, true] {
        let (mut fx, items) = rung_7c();
        let local = fx.strukt("LocalErr", 0, &[]);
        let error = fx.adt(local, &[]);
        // The fixture stores both 'static references with their regions erased.
        let source = fx.r(Mutbl::Not, error);
        let letter = fx.ty(PNode::Char);
        let alternatives = fx.list(&[error, letter]);
        let referent = fx.ty(PNode::Union(alternatives));
        let reference = fx.r(Mutbl::Not, referent);
        let flag = fx.ty(PNode::Bool);
        let members = fx.list(&[flag, reference]);
        let target = fx.ty(PNode::Union(members));
        if explicit {
            let from = fx.key_of("From");
            fx.imp(
                "impl From<&'static LocalErr> for bool | &'static (LocalErr | char)",
                0, target, Some((from, &[source])), &[], Vec::new(),
            );
        }
        let (_, c, site) = check_result_question(fx, items, source, target);
        assert_eq!(c.try_adjustment_of(site), None);
        if explicit {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
        } else {
            assert!(c.diags.iter().any(|diag| {
                diag.code == DiagCode::Mismatch && diag.at.start == site.0
                    && matches!(diag.because, Some(crate::diag::Because::Reference { rule: "union.ref-cannot-widen", .. }))
            }), "{:?}", c.diags);
        }
    }
}

#[test]
fn question_mark_leaves_custom_ok_err_conversions_to_from_residual() {
    check_custom_residual(rung_7c_without_option_lang_items(), PNode::Uint(UintTy::U32), false);
}

#[test]
fn custom_from_residual_owns_even_a_member_of_the_destination_union() {
    check_custom_residual(rung_7c_without_option_lang_items(), PNode::Bool, false);
}

#[test]
fn no_core_custom_from_bound_does_not_authorize_union_injection() {
    check_custom_residual(rung_7c_without_option_lang_items(), PNode::Bool, true);
}

#[test]
fn no_core_custom_from_bound_does_not_authorize_union_widening() {
    let (mut fx, items) = rung_7c_without_option_lang_items();
    let (custom, expected) = custom_residual_impl(&mut fx, &items, true);
    let ok = fx.u8();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let source = fx.list(&[flag, letter]);
    let target = fx.list(&[ok, flag, letter]);
    let narrow = fx.ty(PNode::Union(source));
    let wide = fx.ty(PNode::Union(target));
    let input = fx.adt(custom, &[ok, narrow]);
    let output = fx.adt(custom, &[ok, wide]);
    check_trait_residual(fx, items, input, output, expected);
}

#[test]
fn core_result_identity_excludes_custom_from_residual_with_from_bound() {
    check_custom_residual(rung_7c(), PNode::Bool, true);
}

#[test]
fn core_result_identity_excludes_a_custom_ok_constructor_with_a_from_bound() {
    let (mut fx, items) = rung_7c();
    let (custom, expected) = custom_residual_impl(&mut fx, &items, true);
    let ok = fx.u8();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let errors = fx.ty(PNode::Union(members));
    let input = fx.adt(custom, &[ok, flag]);
    let output = fx.adt(custom, &[ok, errors]);
    let owner = fx.func("propagate", 0, &[input], output, Vec::new());
    fx.finish();

    let mut b = Bb::new();
    let x = b.param("x");
    let operand = b.local(x);
    let site = b.try_op(operand);
    let ctor = b.path(&["Custom", "Ok"]);
    let root = b.call(ctor, &[site]);
    let mut c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let expansion = crate::tests::present(crate::const_try::detect_desugared_try_match(&b.view(owner, root), site));
    assert_eq!(selected_impl(&fx, items.from_residual_tr, &mut c, expansion.residual_call), Some(expected));
    assert_eq!(c.try_adjustment_of(site), None);
}

fn custom_residual_impl(
    fx: &mut crate::fixture::Fx,
    items: &crate::fixture::Rung7c,
    require_from: bool,
) -> (crate::ids::ItemKey, crate::ids::ItemKey) {
    let (t, e, f) = (fx.param(0), fx.param(1), fx.param(2));
    let (custom, _) = fx.enum_("Custom", 2, &[("Ok", &[t]), ("Err", &[e])]);
    let infallible = fx.adt(fx.key_of("Infallible"), &[]);
    let receiver = fx.adt(custom, &[t, e]);
    let residual = fx.adt(custom, &[infallible, e]);
    let try_trait = fx.key_of("Try");
    fx.imp(
        "impl<T, E> Try for Custom<T, E>", 2, receiver, Some((try_trait, &[])),
        &[("Output", t), ("Residual", residual)], Vec::new(),
    );
    let destination = fx.adt(custom, &[t, f]);
    let (header, bounds) = if require_from {
        let from = fx.key_of("From");
        (
            "impl<T, E, F: From<E>> FromResidual<Custom<Infallible, E>> for Custom<T, F>",
            Vec::from([fx.bound(from, &[f, e])]),
        )
    } else {
        ("impl<T, E, F> FromResidual<Custom<Infallible, E>> for Custom<T, F>", Vec::new())
    };
    let expected = fx.imp(header, 3, destination, Some((items.from_residual_tr, &[residual])), &[], bounds);
    (custom, expected)
}

fn check_custom_residual(
    (mut fx, items): (crate::fixture::Fx, crate::fixture::Rung7c),
    source: PNode,
    require_from: bool,
) {
    let (custom, expected) = custom_residual_impl(&mut fx, &items, require_from);
    let ok = fx.u8();
    let source = fx.ty(source);
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let target = fx.ty(PNode::Union(members));
    let input = fx.adt(custom, &[ok, source]);
    let output = fx.adt(custom, &[ok, target]);
    check_trait_residual(fx, items, input, output, expected);
}

/// `fn <owner>(io: Io) -> R { io.<first>()?; io.<tail>() }` on rung 7c: ids as in the cases
/// above (the `?` is expressions 2 to 9, its residual binding pattern 1, its value pattern 3).
fn one_try(first: &str, tail: &str) -> (Bb, ExprId) {
    let mut b = Bb::new();
    let io = b.param("io");
    let e0 = b.local(io);
    let e1 = b.method(e0, first, &[]);
    let e9 = b.try_op(e1);
    let s0 = b.semi(e9);
    let e10 = b.local(io);
    let e11 = b.method(e10, tail, &[]);
    let root = b.block(&[s0], Some(e11));
    assert_eq!(root, ExprId(12));
    (b, root)
}

/// The Reference, "The question mark operator" (expr.try): "If applied to `Err(e)` it will
/// return `Err(From::from(e))` from the enclosing function or closure", through core's
/// `impl<T, E, F: From<E>> FromResidual<Result<Infallible, E>> for Result<T, F>`
/// (library/core/src/result.rs) with `F = E` met by `impl<T> From<T> for T`. The recorded
/// `from_residual` has every argument known, and those arguments select that impl.
/// ```text
/// fn same(io: Io) -> Result<u8, Error> { io.same()?; io.same() }
/// ```
#[test]
fn question_mark_on_result_with_the_same_error_type() {
    let (fx, s) = rung_7c();
    let (b, root) = one_try("same", "same");
    let mut c = check_body(&fx, &b, s.same, root, Plant::None, InferPlant::None);
    expect(
        &fx,
        &b,
        &c,
        &Want {
            exprs: &[
                (ExprId(0), "Io"),
                (ExprId(1), "Result<u8, Error>"),
                (ExprId(2), "fn branch<Result<u8, Error>>"),
                (ExprId(3), "ControlFlow<Result<Infallible, Error>, u8>"),
                (ExprId(4), "fn from_residual<Result<u8, Error>, Result<Infallible, Error>>"),
                (ExprId(5), "Result<Infallible, Error>"),
                (ExprId(6), "Result<u8, Error>"),
                (ExprId(7), "!"),
                (ExprId(8), "u8"),
                (ExprId(9), "u8"),
                (ExprId(10), "Io"),
                (ExprId(11), "Result<u8, Error>"),
                (ExprId(12), "Result<u8, Error>"),
            ],
            pats: &[(PatId(0), "Io"), (PatId(1), "Result<Infallible, Error>"), (PatId(3), "u8")],
            diags: &[],
        },
    );
    assert_eq!(callee(&fx, &c, ExprId(6)), "from_residual<Result<u8, Error>, Result<Infallible, Error>>");
    assert_eq!(selected_impl(&fx, s.from_residual_tr, &mut c, ExprId(6)), Some(s.result_from_residual));
}

/// `fn propagate(x: Result<u8, Src>) -> Result<u8, Dst> { Ok(x?) }`.
/// Use the actual Try and FromResidual impls, including the blanket identity From impl.
fn check_union_question(src: &[PNode], dst: &[PNode]) -> (crate::fixture::Fx, crate::Checked<'static>, ExprId) {
    let (mut fx, items) = rung_7c();
    let mut error_ty = |members: &[PNode]| {
        if let [one] = members {
            return fx.ty(*one);
        }
        let types: Vec<_> = members.iter().map(|&member| fx.ty(member)).collect();
        let list = fx.list(&types);
        fx.ty(PNode::Union(list))
    };
    let source = error_ty(src);
    let target = error_ty(dst);
    check_result_question(fx, items, source, target)
}

fn check_result_question(
    mut fx: crate::fixture::Fx,
    items: crate::fixture::Rung7c,
    source: crate::portable::PTy,
    target: crate::portable::PTy,
) -> (crate::fixture::Fx, crate::Checked<'static>, ExprId) {
    let ok = fx.u8();
    let input = fx.adt(items.result, &[ok, source]);
    let output = fx.adt(items.result, &[ok, target]);
    let owner = fx.func("propagate", 0, &[input], output, Vec::new());
    fx.finish();

    let mut b = Bb::new();
    let x = b.param("x");
    let operand = b.local(x);
    // Erase a preceding expression so the runtime `?` has a different ID.
    let snapshot = b.bind("snapshot");
    let value = b.bool();
    let ghost = b.let_(snapshot, None, value);
    let site = b.try_op(operand);
    let ctor = b.path(&["Result", "Ok"]);
    let tail = b.call(ctor, &[site]);
    let root = b.block(&[ghost], Some(tail));
    let mut c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    if c.diags.is_empty() && let Some((kind, target)) = c.try_adjustment_of(site) {
        use crate::tests::{present, success};
        let alloc = blaze_own::testing::heap().alloc();
        let body = crate::BodyView { ghost_lets: &[ghost], ..b.view(owner, root) };
        let projected = with alloc = alloc { crate::project_exec(&body, &c) };
        let exec = present(success(projected));
        let runtime = present(exec.expr(site));
        assert_ne!(runtime, site);
        let bytes = success(crate::checked_record::encode(exec.checked(), alloc));
        let decoded = success(crate::checked_record::decode(&bytes, alloc));
        let (actual, dst) = present(decoded.try_adjustment_of(runtime));
        assert_eq!(actual, kind);
        assert_eq!(super::show(&fx, decoded.types.view(), dst), super::show(&fx, c.types.view(), target));
        assert_eq!(super::adjusts(&fx, &decoded, runtime), "");
    }
    if c.diags.is_empty() {
        let Some(expansion) = crate::const_try::detect_desugared_try_match(&b.view(owner, root), site) else {
            panic!("missing question mark expansion");
        };
        let selected = selected_impl(&fx, items.from_residual_tr, &mut c, expansion.residual_call);
        assert_eq!(selected, Some(items.result_from_residual));
    }
    let Some(&success) = c.expr_ty.get(site.ix()) else { panic!("missing type for x?") };
    assert_eq!(super::show(&fx, c.types.view(), success), "u8");
    (fx, c, site)
}

#[test]
fn question_mark_injects_a_member_on_the_error_path() {
    let (fx, c, site) = check_union_question(&[PNode::Char], &[PNode::Bool, PNode::Char]);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let Some((kind, target)) = c.try_adjustment_of(site) else { panic!("missing error injection") };
    assert_eq!(kind, AdjustKind::UnionInject { variant: 1 });
    assert_eq!(super::show(&fx, c.types.view(), target), "union(bool | char)");
    assert_eq!(super::adjusts(&fx, &c, site), "");
}

#[test]
fn question_marks_sharing_a_destination_keep_the_original_member_tags() {
    let (mut fx, items) = rung_7c();
    let ok = fx.u8();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let errors = fx.ty(PNode::Union(members));
    let first = fx.adt(items.result, &[ok, letter]);
    let second = fx.adt(items.result, &[ok, flag]);
    let output = fx.adt(items.result, &[ok, errors]);
    let owner = fx.func("propagate", 0, &[first, second], output, Vec::new());
    fx.finish();

    // Visit the two error types in reverse destination order: x?; Ok(y?)
    let mut b = Bb::new();
    let x = b.param("x");
    let y = b.param("y");
    let lhs = b.local(x);
    let first_site = b.try_op(lhs);
    let stmt = b.semi(first_site);
    let rhs = b.local(y);
    let second_site = b.try_op(rhs);
    let ctor = b.path(&["Ok"]);
    let tail = b.call(ctor, &[second_site]);
    let root = b.block(&[stmt], Some(tail));
    let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    for (site, variant) in [(first_site, 1), (second_site, 0)] {
        let (kind, target) = crate::tests::present(c.try_adjustment_of(site));
        assert_eq!(kind, AdjustKind::UnionInject { variant });
        assert_eq!(super::show(&fx, c.types.view(), target), "union(bool | char)");
    }
}

#[test]
fn question_mark_injects_after_the_closure_tail_resolves_its_output() {
    let (mut fx, items) = rung_7c();
    let unit = fx.unit();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let errors = fx.ty(PNode::Union(members));
    let input = fx.adt(items.result, &[unit, letter]);
    let output = fx.adt(items.result, &[unit, errors]);
    let owner = fx.func("make", 0, &[input, output], unit, Vec::new());
    fx.finish();

    // let f = || { x?; y };
    let mut b = Bb::new();
    let x = b.param("x");
    let y = b.param("y");
    let operand = b.local(x);
    let site = b.try_op(operand);
    let stmt = b.semi(site);
    let tail = b.local(y);
    let body = b.block(&[stmt], Some(tail));
    let closure = b.closure(&[], body);
    let f = b.bind("f");
    let binding = b.let_(f, None, closure);
    let root = b.block(&[binding], None);
    let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let Some((kind, target)) = c.try_adjustment_of(site) else { panic!("missing closure error injection") };
    assert_eq!(kind, AdjustKind::UnionInject { variant: 1 });
    assert_eq!(super::show(&fx, c.types.view(), target), "union(bool | char)");
}

#[test]
fn question_mark_injects_an_unsuffixed_error_after_integer_fallback() {
    // fn propagate() -> Result<(), i32 | bool> { Ok(Err(1)?) }
    let (mut fx, items) = rung_7c();
    let number = fx.ty(PNode::Int(crate::ids::IntTy::I32));
    let flag = fx.ty(PNode::Bool);
    let members = fx.list(&[number, flag]);
    let target = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let output = fx.adt(items.result, &[unit, target]);
    let owner = fx.func("propagate", 0, &[], output, Vec::new());
    fx.finish();

    let mut b = Bb::new();
    let err = b.path(&["Err"]);
    let one = b.int_valued(None, 1);
    let operand = b.call(err, &[one]);
    let site = b.try_op(operand);
    let ok = b.path(&["Ok"]);
    let root = b.call(ok, &[site]);
    let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let Some(&ty) = c.expr_ty.get(one.ix()) else { panic!("missing literal type") };
    assert_eq!(super::show(&fx, c.types.view(), ty), "i32");
    let Some((kind, dst)) = c.try_adjustment_of(site) else { panic!("missing error injection") };
    assert_eq!(kind, AdjustKind::UnionInject { variant: 0 });
    assert_eq!(super::show(&fx, c.types.view(), dst), "union(i32 | bool)");
}

#[test]
fn question_mark_remaps_subset_tags_on_the_error_path() {
    let src = [PNode::Bool, PNode::Char];
    let dst = [PNode::Uint(UintTy::U32), PNode::Bool, PNode::Char];
    let (fx, c, site) = check_union_question(&src, &dst);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let Some((kind, target)) = c.try_adjustment_of(site) else { panic!("missing error remap") };
    assert_eq!(kind, AdjustKind::UnionWiden);
    assert_eq!(super::show(&fx, c.types.view(), target), "union(u32 | bool | char)");
    assert_eq!(recorded_error_tags(&c, target), [1, 2]);
    assert_eq!(super::adjusts(&fx, &c, site), "");
}

/// UnionWiden stores the target, not a second copy of the tag map. Recover
/// the mapping from the checked operand (the parameter x) and target lists.
fn recorded_error_tags(c: &crate::Checked<'_>, target: crate::portable::PTy) -> Vec<usize> {
    use crate::tests::success;
    let types = c.types.view();
    let Some(&operand) = c.expr_ty.first() else { panic!("missing x") };
    let PNode::Adt(_, args) = success(types.node(operand)) else { panic!("expected Result") };
    let &[_, source] = success(types.list(args)) else { panic!("expected two Result parameters") };
    let PNode::Union(from) = success(types.node(source)) else { panic!("expected source union") };
    let PNode::Union(to) = success(types.node(target)) else { panic!("expected target union") };
    let destination = success(types.list(to));
    success(types.list(from)).iter().map(|member| {
        let Some(tag) = destination.iter().position(|ty| ty == member) else { panic!("missing member") };
        tag
    }).collect()
}

#[test]
fn question_mark_rejects_reordered_error_unions_without_a_from_impl() {
    use crate::diag::{Because, UnmetGoal};

    let src = [PNode::Bool, PNode::Char];
    let dst = [PNode::Char, PNode::Bool];
    let (fx, c, site) = check_union_question(&src, &dst);
    assert!(c.diags.iter().any(|diag| {
        diag.code == DiagCode::Unsatisfied
            && matches!(diag.because, Some(Because::Unmet {
                goal: UnmetGoal::Trait { trait_, .. }, ..
            }) if fx.name_of(trait_) == "FromResidual")
    }), "{:?}", c.diags);
    assert_eq!(c.try_adjustment_of(site), None);
}

#[test]
fn no_core_result_selects_from_residual_without_a_constructor_in_the_body() {
    // #![no_core]
    // fn f(x: Result<u8, char>) -> Result<u8, bool | char> { x?; finish() }
    let (fx, items) = rung_7c_without_option_lang_items();
    check_constructor_free_residual(fx, &items, (items.result, items.result_from_residual));
}

#[test]
fn no_core_selects_the_custom_residual_without_a_constructor_in_the_body() {
    let (mut fx, items) = rung_7c_without_option_lang_items();
    let custom = custom_residual_impl(&mut fx, &items, true);
    check_constructor_free_residual(fx, &items, custom);
}

fn check_constructor_free_residual(
    mut fx: crate::fixture::Fx,
    items: &crate::fixture::Rung7c,
    (result, expected): (crate::ids::ItemKey, crate::ids::ItemKey),
) {
    let ok = fx.u8();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let errors = fx.ty(PNode::Union(members));
    let input = fx.adt(result, &[ok, letter]);
    let output = fx.adt(result, &[ok, errors]);
    fx.func("finish", 0, &[], output, Vec::new());
    let owner = fx.func("f", 0, &[input], output, Vec::new());
    fx.finish();

    let mut b = Bb::new();
    let x = b.param("x");
    let operand = b.local(x);
    let site = b.try_op(operand);
    let stmt = b.semi(site);
    let finish = b.path(&["finish"]);
    let tail = b.call(finish, &[]);
    let root = b.block(&[stmt], Some(tail));
    let mut c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let expansion = crate::tests::present(crate::const_try::detect_desugared_try_match(&b.view(owner, root), site));
    assert_eq!(selected_impl(&fx, items.from_residual_tr, &mut c, expansion.residual_call), Some(expected));
    assert_eq!(c.try_adjustment_of(site), None);
}

#[test]
fn registered_option_without_ok_or_leaves_conversion_to_the_local_result() {
    let (mut fx, items) = rung_7c();
    fx.remove_impl(fx.key_of("impl<T> Option<T>"));
    check_constructor_free_residual(fx, &items, (items.result, items.result_from_residual));
}

#[test]
fn no_core_result_infers_the_union_of_both_residuals_without_option() {
    check_no_core_inferred_union("Ok");
}

#[test]
fn no_core_result_infers_both_residuals_through_an_aliased_constructor() {
    // #![no_core] use Result::Ok as Good;
    // fn f() -> Result<u8, _> { first()?; Good(second()?) }
    check_no_core_inferred_union("Good");
}

fn check_no_core_inferred_union(constructor: &str) {
    let (mut fx, items) = crate::fixture::rung_7c_without_option_lang_items();
    fx.use_path("Good", Def::Ctor { adt: items.result, variant: 0, kind: CtorKind::Tuple });
    let ok = fx.u8();
    for (name, error) in [("first", PNode::Bool), ("second", PNode::Char)] {
        let error = fx.ty(error);
        let result = fx.adt(items.result, &[ok, error]);
        fx.func(name, 0, &[], result, Vec::new());
    }
    let hole = fx.ty(PNode::Infer);
    let output = fx.adt(items.result, &[ok, hole]);
    let owner = fx.func("f", 0, &[], output, Vec::new());
    fx.finish();

    let mut b = Bb::new();
    b.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
    let first = b.path(&["first"]);
    let lhs = b.call(first, &[]);
    let first_site = b.try_op(lhs);
    let stmt = b.semi(first_site);
    let second = b.path(&["second"]);
    let rhs = b.call(second, &[]);
    let second_site = b.try_op(rhs);
    let ctor = b.path(&[constructor]);
    let tail = b.call(ctor, &[second_site]);
    let root = b.block(&[stmt], Some(tail));
    let mut c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let inferred = crate::tests::present(c.inferred_output);
    assert_eq!(super::show(&fx, c.types.view(), inferred), "Result<u8, union(bool | char)>");
    for site in [first_site, second_site] {
        let expansion = crate::tests::present(crate::const_try::detect_desugared_try_match(&b.view(owner, root), site));
        let selected = selected_impl(&fx, items.from_residual_tr, &mut c, expansion.residual_call);
        assert_eq!(selected, Some(items.result_from_residual));
        assert_eq!(c.try_adjustment_of(site), None);
    }
}

#[test]
fn concrete_result_residual_with_from_bound_keeps_its_own_conversion() {
    let (mut fx, mut items) = rung_7c_without_option_lang_items();
    fx.remove_impl(items.result_from_residual);
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let errors = fx.ty(PNode::Union(members));
    let ok = fx.u8();
    let target = fx.adt(items.result, &[ok, errors]);
    let empty = fx.adt(fx.key_of("Infallible"), &[]);
    let residual = fx.adt(items.result, &[empty, flag]);
    let bound = fx.bound(fx.key_of("From"), &[errors, flag]);
    items.result_from_residual = fx.imp(
        "impl FromResidual<Result<Infallible, bool>> for Result<u8, bool | char>",
        0, target, Some((items.from_residual_tr, &[residual])), &[], Vec::from([bound]),
    );
    // Preserve the identity residual required by the generic Try impl.
    let (t, e) = (fx.param(0), fx.param(1));
    let operand = fx.adt(items.result, &[t, e]);
    let identity = fx.adt(items.result, &[empty, e]);
    fx.imp(
        "impl<T, E> FromResidual<Result<Infallible, E>> for Result<T, E>",
        2, operand, Some((items.from_residual_tr, &[identity])), &[], Vec::new(),
    );
    let (_, checked, site) = check_result_question(fx, items, flag, errors);
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    assert_eq!(checked.try_adjustment_of(site), None);
}

#[test]
fn no_core_result_question_mark_skips_absent_option_paths() {
    use crate::ids::LangItem;
    use crate::world::Question;

    for widen in [false, true] {
        let (mut fx, items) = crate::fixture::rung_7c_without_option_lang_items();
        let flag = fx.ty(PNode::Bool);
        let letter = fx.ty(PNode::Char);
        let members = fx.list(&[flag, letter]);
        let errors = fx.ty(PNode::Union(members));
        let source = if widen { letter } else { errors };
        let (_, c, site) = check_result_question(fx, items, source, errors);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.needs.missing.is_empty(), "{:?}", c.needs.missing);
        for item in [LangItem::OptionSome, LangItem::OptionNone] {
            assert!(!c.reads.holds(&Question::LangPath(item)));
        }
        assert_eq!(c.try_adjustment_of(site), None);
    }
}

#[test]
fn question_mark_preserves_identical_error_unions() {
    let errors = [PNode::Bool, PNode::Char];
    let (fx, c, site) = check_union_question(&errors, &errors);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    assert_eq!(c.try_adjustment_of(site), None);
    assert_eq!(super::adjusts(&fx, &c, site), "");
}

#[test]
fn question_mark_rejects_an_error_outside_the_union() {
    let src = [PNode::Uint(UintTy::U32)];
    let (fx, c, site) = check_union_question(&src, &[PNode::Bool, PNode::Char]);
    let Some(diag) = c.diags.iter().find(|diag| diag.code == DiagCode::Mismatch) else {
        panic!("missing union mismatch, got {:?}", c.diags);
    };
    assert_eq!((diag.code, diag.at.start), (DiagCode::Mismatch, site.0));
    let show = |ty| super::show(&fx, c.types.view(), ty);
    assert_eq!(diag.expected.map(show).as_deref(), Some("union(bool | char)"));
    assert_eq!(diag.found.map(show).as_deref(), Some("u32"));
    assert_eq!(c.try_adjustment_of(site), None);
}

#[test]
fn question_mark_rejects_a_partial_subset() {
    let src = [PNode::Bool, PNode::Uint(UintTy::U32)];
    let (fx, c, site) = check_union_question(&src, &[PNode::Bool, PNode::Char]);
    let Some(diag) = c.diags.iter().find(|diag| diag.code == DiagCode::Mismatch) else {
        panic!("missing union mismatch, got {:?}", c.diags);
    };
    assert_eq!((diag.code, diag.at.start), (DiagCode::Mismatch, site.0));
    assert!(matches!(diag.because, Some(crate::diag::Because::Reference { rule: "union.not-subset", .. })));
    assert_eq!(diag.found.map(|ty| super::show(&fx, c.types.view(), ty)).as_deref(), Some("u32"));
    assert_eq!(c.try_adjustment_of(site), None);
}

#[test]
fn union_match_wildcard_has_the_last_members_original_tag() {
    let mut fx = crate::fixture::Fx::new();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, Vec::new());
    fx.finish();
    let mut b = Bb::new();
    let x = b.param("x");
    let input = b.local(x);
    let bool_ty = b.ty(PNode::Bool);
    let first = b.bind_typed("flag", bool_ty);
    let rest = b.wild();
    let arms = [(first, b.tuple(&[])), (rest, b.tuple(&[]))];
    let root = b.match_(input, &arms);
    let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    assert_eq!(c.union_pat_of(rest), Some(UnionPat::Variant(1)));
    let Some(&ty) = c.pat_ty.get(rest.ix()) else { panic!("missing wildcard type") };
    assert_eq!(super::show(&fx, c.types.view(), ty), "char");
}

#[test]
fn union_match_keeps_guarded_members_in_the_residual() {
    let mut fx = crate::fixture::Fx::new();
    let flag = fx.ty(PNode::Bool);
    let number = fx.u32();
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, number, letter]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, Vec::new());
    fx.finish();
    for catch_all in [true, false] {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let bool_ty = b.ty(PNode::Bool);
        let u32_ty = b.ty(PNode::Uint(UintTy::U32));
        let guarded = b.bind_typed("flag", bool_ty);
        let guard = b.local(guarded);
        let taken = b.bind_typed("number", u32_ty);
        let mut arms = Vec::from([(guarded, Some(guard), b.tuple(&[])), (taken, None, b.tuple(&[]))]);
        let rest = catch_all.then(|| {
            let binding = b.bind("rest");
            let value = b.local(binding);
            let stmt = b.semi(value);
            arms.push((binding, None, b.block(&[stmt], None)));
            (binding, value)
        });
        let root = b.match_guarded(input, &arms);
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        assert_eq!(c.union_pat_of(guarded), Some(UnionPat::Variant(0)));
        assert_eq!(c.union_pat_of(taken), Some(UnionPat::Variant(1)));
        if let Some((binding, value)) = rest {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
            assert_eq!(c.union_pat_of(binding), Some(UnionPat::Residual));
            let Some(&ty) = c.local_ty.get(binding.ix()) else { panic!("missing residual binding") };
            assert_eq!(super::show(&fx, c.types.view(), ty), "union(bool | char)");
            assert_eq!(c.expr_ty.get(value.ix()), Some(&ty));
        } else {
            let [diag] = c.diags.as_slice() else { panic!("expected a coverage error, got {:?}", c.diags) };
            assert_eq!((diag.code, diag.at.start), (DiagCode::NonExhaustiveMatch, root.0));
        }
    }
}

/// Select the recorded `from_residual` call at its ground arguments (`Self`, `R`).
fn selected_impl(
    fx: &crate::fixture::Fx, tr: crate::ids::ItemKey, c: &mut crate::Checked<'_>, call: ExprId,
) -> Option<crate::ids::ItemKey> {
    let Some((_, _, &list)) = c.callees.iter().find(|&(expr, ..)| *expr == call) else {
        panic!("missing FromResidual callee at {call:?}");
    };
    let args = crate::tests::success(c.types.view().list(list)).to_vec();
    crate::tests::success(crate::instance::select_impl(
        fx, tr, &args, &mut c.types, blaze_own::testing::heap().alloc(),
    )).map(|(imp, _)| imp)
}

/// The Reference, expr.try: "If applied to `None`, it returns `None` from the enclosing
/// function or closure", through core's `impl<T> FromResidual<Option<Infallible>> for
/// Option<T>` (library/core/src/option.rs).
/// ```text
/// fn opt(io: Io) -> Option<u8> { io.maybe()?; io.maybe() }
/// ```
#[test]
fn question_mark_on_option() {
    let (fx, s) = rung_7c();
    let (b, root) = one_try("maybe", "maybe");
    let mut c = check_body(&fx, &b, s.opt, root, Plant::None, InferPlant::None);
    expect(
        &fx,
        &b,
        &c,
        &Want {
            exprs: &[
                (ExprId(0), "Io"),
                (ExprId(1), "Option<u8>"),
                (ExprId(2), "fn branch<Option<u8>>"),
                (ExprId(3), "ControlFlow<Option<Infallible>, u8>"),
                (ExprId(4), "fn from_residual<Option<u8>, Option<Infallible>>"),
                (ExprId(5), "Option<Infallible>"),
                (ExprId(6), "Option<u8>"),
                (ExprId(7), "!"),
                (ExprId(8), "u8"),
                (ExprId(9), "u8"),
                (ExprId(10), "Io"),
                (ExprId(11), "Option<u8>"),
                (ExprId(12), "Option<u8>"),
            ],
            pats: &[(PatId(0), "Io"), (PatId(1), "Option<Infallible>"), (PatId(3), "u8")],
            diags: &[],
        },
    );
    assert_eq!(selected_impl(&fx, s.from_residual_tr, &mut c, ExprId(6)), Some(s.option_from_residual));
}

/// The Reference, expr.try: `Err(e)` returns `Err(From::from(e))`, so the error types must
/// convert; with no `impl From<Other> for Error` the bound is unmet: E0277 naming the trait and
/// both types (rustc: "`?` couldn't convert the error to `Error`"). Before `Because::Bound`
/// this E0277 carried no trait and no type.
/// ```text
/// fn same(io: Io) -> Result<u8, Error> { io.other()?; io.same() }
/// ```
#[test]
fn question_mark_with_no_from_impl_is_e0277() {
    let (fx, s) = rung_7c();
    let (b, root) = one_try("other", "same");
    let c = check_body(&fx, &b, s.same, root, Plant::None, InferPlant::None);
    let got: Vec<String> = c
        .diags
        .iter()
        .map(|d| {
            let shown = |t: Option<crate::portable::PTy>| t.map(|t| super::show(&fx, c.types.view(), t));
            format!("{} {:?} {:?}", d.code.code(), d.because.map(|b| bound_name(&fx, c.types.view(), b)), shown(d.found))
        })
        .collect();
    // The goal entire, and the leaf a person can fix: the impl's where-clause `Error:
    // From<Other>` (the Reference, "Implementations": an impl applies only where its
    // where-clauses hold; blaze names the leaf).
    let want = "E0277 Some(\"Result<u8, Error>: FromResidual<Result<Infallible, Other>> because Error: From<Other>\") Some(\"Result<u8, Error>\")";
    assert_eq!(got, [want], "{:?}", c.diags);
}

/// The Reference, "Trait and lifetime bounds" and "Associated types": the bound `T: Tr<Out =
/// u8>` holds only where `T`'s implementation of `Tr` defines `Out` as `u8`; `B`'s defines it
/// as `u16`, so the call's where-clause `<B as Tr>::Out == u8` cannot hold. The finding names
/// that projection entire (self type, trait, name, term) at the path whose where-clause it is
/// (as `missing_impl_reported`), and no trait goal: `B: Tr` holds. The impl decides `Out`, so it
/// is E0271 ("type mismatch resolving `<B as Tr>::Out == u8`", rustc's code), naming `u16` found
/// and `u8` expected (machine.rs `projection_found`); E0277 is left for a projection whose trait
/// goal fails.
/// ```text
/// trait Tr { type Out; }   struct B;   impl Tr for B { type Out = u16; }
/// fn wants<T: Tr<Out = u8>>(t: T);
/// fn main(b: B) { wants(b); }
/// ```
#[test]
fn a_projection_that_cannot_hold_names_the_projection_and_its_term() {
    use crate::diag::{Because, UnmetGoal};
    use crate::ids::{LangItem, Name};
    let mut fx = crate::fixture::Fx::new();
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let tr = fx.tr("Tr", 1, Vec::new(), &["Out"]);
    let b_k = fx.strukt("B", 0, &[]);
    let (b_ty, u8_, u16_, unit, p0) = (fx.adt(b_k, &[]), fx.u8(), fx.u16(), fx.unit(), fx.param(0));
    fx.imp("tr_b", 0, b_ty, Some((tr, &[])), &[("Out", u16_)], Vec::new());
    let (bound, proj) = (fx.bound(tr, &[p0]), fx.proj(tr, &[p0], "Out", u8_));
    fx.func("wants", 1, &[p0], unit, std::vec![bound, proj]);
    let main = fx.func("main", 0, &[b_ty], unit, Vec::new());
    fx.finish();
    let mut b = Bb::new();
    let p = b.param("b");
    let e0 = b.path(&["wants"]);
    let e1 = b.local(p);
    let e2 = b.call(e0, &[e1]);
    let s = b.semi(e2);
    let root = b.block(&[s], None);
    let c = check_body(&fx, &b, main, root, Plant::None, InferPlant::None);
    let types = c.types.view();
    let got: Vec<String> = c
        .diags
        .iter()
        .map(|d| {
            let goal = match d.because {
                Some(Because::Unmet { goal: g @ UnmetGoal::Projection { trait_, name, .. }, leaf: None }) if trait_ == tr && name == Name::of("Out") => {
                    goal_shown(&fx, types, g)
                }
                other => format!("not the projection: {other:?}"),
            };
            format!("{} at {} {goal}", d.code.code(), d.at.start)
        })
        .collect();
    // At `b` of `wants(b)`, the argument for the input that names the clause's `T`.
    let want = format!("E0271 at {} <B as Tr>::{:?} == u8", e1.0, Name::of("Out"));
    assert_eq!(got, [want], "{:?}", c.diags);
    let shown = |t: Option<crate::portable::PTy>| t.map(|t| super::show(&fx, types, t));
    assert_eq!((shown(c.diags[0].expected), shown(c.diags[0].found)), (Some("u8".into()), Some("u16".into())), "{:?}", c.diags);
}

/// A lang item the world cannot answer is the one finding naming it: with `ControlFlow::Continue` unanswered, `x?` reports `MissingLangItem` naming
/// `Continue`, never an E0425 without a name.
#[test]
fn question_mark_without_continue_names_the_lang_item() {
    use crate::diag::Because;
    use crate::ids::LangItem;
    let (fx, s) = crate::fixture::rung_7c_without(Some(LangItem::ControlFlowContinue));
    let (b, root) = one_try("same", "same");
    let c = check_body(&fx, &b, s.same, root, Plant::None, InferPlant::None);
    let got: Vec<(DiagCode, Option<Because>)> = c.diags.iter().map(|d| (d.code, d.because)).collect();
    assert_eq!(got, [(DiagCode::MissingLangItem, Some(Because::NoLangItem(LangItem::ControlFlowContinue)))]);
}

/// bstd's `#[derive(Clone)] enum Source { Process(&'static [&'static str]), Given(Arc<[String]>) }`
/// (blaze-std args.rs): the derived `clone` clones a `&[&str]` and an `Arc<[String]>`, whose
/// impls core and alloc write over `T: PointeeSized` (the pinned core, clone.rs: `impl<T:
/// PointeeSized> Clone for &T`). The Reference, "Clone": "`Clone` ... implemented for shared
/// references `&T`" whatever `T` (`[T]: Clone` is not required for `&[T]: Clone`); RFC 3729
/// (the sized hierarchy): `PointeeSized` is the bound every type meets, the absence of any
/// sizedness bound. Here: `impl<T: PointeeSized> Clone for &T`, `impl<T: PointeeSized> Clone
/// for Shared<T>`; `x.clone()` with `x: &&[u8]` and `s.clone()` with `s: &Shared<[u8]>` are
/// `&[u8]` and `Shared<[u8]>`, no diagnostic.
#[test]
fn a_pointee_sized_bound_on_an_unsized_argument_holds() {
    use crate::fixture::Fx;
    use crate::ids::{LangItem, Mutbl};
    let mut fx = Fx::new();
    let pointee = fx.tr("PointeeSized", 1, Vec::new(), &[]);
    fx.lang(LangItem::PointeeSized, pointee);
    let clone = fx.tr("Clone", 1, Vec::new(), &[]);
    fx.lang(LangItem::Clone, clone);
    fx.use_trait(clone);
    let p0 = fx.param(0);
    let r_self = fx.r(Mutbl::Not, p0);
    fx.trait_fn(clone, "clone", true, &[r_self], p0);
    let shared = fx.strukt("Shared", 1, &[]);
    let r_t = fx.r(Mutbl::Not, p0);
    let pb = fx.bound(pointee, &[p0]);
    fx.imp("clone_ref", 1, r_t, Some((clone, &[])), &[], std::vec![pb]);
    let shared_t = fx.adt(shared, &[p0]);
    let pb = fx.bound(pointee, &[p0]);
    fx.imp("clone_shared", 1, shared_t, Some((clone, &[])), &[], std::vec![pb]);
    let u8_ = fx.u8();
    let slice = fx.ty(PNode::Slice(u8_));
    let r_slice = fx.r(Mutbl::Not, slice);
    let rr_slice = fx.r(Mutbl::Not, r_slice);
    let shared_slice = fx.adt(shared, &[slice]);
    let r_shared = fx.r(Mutbl::Not, shared_slice);
    let unit = fx.unit();
    let main = fx.func("main", 0, &[rr_slice, r_shared], unit, Vec::new());
    fx.finish();
    let mut b = Bb::new();
    let (x, s) = (b.param("x"), b.param("s"));
    let e0 = b.local(x);
    let e1 = b.method(e0, "clone", &[]);
    let s0 = b.semi(e1);
    let e2 = b.local(s);
    let e3 = b.method(e2, "clone", &[]);
    let s1 = b.semi(e3);
    let root = b.block(&[s0, s1], None);
    let c = check_body(&fx, &b, main, root, Plant::None, InferPlant::None);
    let want = Want {
        exprs: &[(e0, "&&[u8]"), (e1, "&[u8]"), (e2, "&Shared<[u8]>"), (e3, "Shared<[u8]>"), (root, "()")],
        pats: &[(x, "&&[u8]"), (s, "&Shared<[u8]>")],
        diags: &[],
    };
    expect(&fx, &b, &c, &want);
}

#[test]
fn union_match_removes_only_whole_typed_payloads() {
    let mut fx = crate::fixture::Fx::new();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, Vec::new());
    fx.finish();
    for (partial, guarded) in [(false, false), (true, false), (false, true)] {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let bool_ty = b.ty(PNode::Bool);
        let payload = if partial { b.lit_pat(crate::body::Lit::Bool(true)) } else { b.wild() };
        let first = b.bind_typed_sub("flag", bool_ty, Some(payload));
        let guard = guarded.then(|| b.local(first));
        let rest = b.bind("rest");
        let arms = [(first, guard, b.tuple(&[])), (rest, None, b.tuple(&[]))];
        let root = b.match_guarded(input, &arms);
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(c.union_pat_of(first), Some(UnionPat::Variant(0)));
        let Some(&ty) = c.local_ty.get(rest.ix()) else { panic!("missing residual binding") };
        if partial || guarded {
            assert_eq!(super::show(&fx, c.types.view(), ty), "union(bool | char)");
        } else {
            assert_eq!(c.union_pat_of(rest), Some(UnionPat::Variant(1)));
            assert_eq!(super::show(&fx, c.types.view(), ty), "char");
        }
    }
}

#[test]
fn union_match_checks_the_tuple_tail_after_a_full_byte_range() -> Result<(), crate::CheckError> {
    let mut fx = crate::fixture::Fx::new();
    let byte = fx.u8();
    let flag = fx.ty(PNode::Bool);
    let pair = fx.tuple(&[byte, flag]);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[pair, letter]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, Vec::new());
    fx.finish();

    for (end, wild_tail, exhaustive) in [(255, true, true), (255, false, false), (254, true, false)] {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let byte_ty = b.ty(PNode::Uint(UintTy::U8));
        let flag_ty = b.ty(PNode::Bool);
        let fields = b.t.intern_list(&[byte_ty, flag_ty])?;
        let pair_ty = b.ty(PNode::Tuple(fields));
        let lo = Some(b.int_pat_value(0)?);
        let hi = Some(b.int_pat_value(end)?);
        let range = b.push_pat(crate::body::Pat::Range { lo, hi, inclusive: true });
        let tail = if wild_tail { b.wild() } else { b.lit_pat(crate::body::Lit::Bool(false)) };
        let payload = b.tuple_pat(&[range, tail]);
        let first = b.bind_typed_sub("pair", pair_ty, Some(payload));
        let rest = b.bind("rest");
        let arms = [(first, b.tuple(&[])), (rest, b.tuple(&[]))];
        let root = b.match_(input, &arms);
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        let residual = c.local_ty.get(rest.ix()).map(|&ty| super::show(&fx, c.types.view(), ty));
        let expected = if exhaustive { "char" } else { "union((u8, bool) | char)" };
        assert_eq!(residual.as_deref(), Some(expected));
        assert_eq!(c.union_pat_of(rest), exhaustive.then_some(UnionPat::Variant(1)));
    }
    Ok(())
}

#[test]
fn union_match_keeps_wide_payload_after_300_distinct_literals() -> Result<(), crate::CheckError> {
    let mut fx = crate::fixture::Fx::new();
    let number = fx.u32();
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[number, letter]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, Vec::new());
    fx.finish();

    let mut b = Bb::new();
    let x = b.param("x");
    let input = b.local(x);
    let u32_ty = b.ty(PNode::Uint(UintTy::U32));
    let mut arms = Vec::new();
    for value in 0..300 {
        let point = b.int_pat_value(value)?;
        let arm = b.bind_typed_sub("number", u32_ty, Some(point));
        arms.push((arm, b.tuple(&[])));
    }
    let rest = b.wild();
    arms.push((rest, b.tuple(&[])));
    let root = b.match_(input, &arms);
    let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let original = c.expr_ty.get(input.ix());
    assert!(original.is_some());
    assert_eq!(c.pat_ty.get(rest.ix()), original);
    Ok(())
}

#[test]
fn union_match_narrows_to_char_only_after_all_256_byte_literals() -> Result<(), crate::CheckError> {
    use crate::ids::Mutbl;

    #[derive(Debug)]
    enum Payload {
        Byte,
        TypedByte,
        Tuple,
        TupleOr,
        Ref(u8),
    }
    for (payload, original) in [
        (Payload::Byte, "union(u8 | char)"),
        (Payload::TypedByte, "union(u8 | char)"),
        (Payload::Tuple, "union((u8,) | char)"),
        (Payload::TupleOr, "union((u8,) | char)"),
        (Payload::Ref(1), "union(&u8 | char)"),
        (Payload::Ref(2), "union(&&u8 | char)"),
    ] {
        let mut fx = crate::fixture::Fx::new();
        let mut byte = fx.u8();
        let depth = match payload {
            Payload::Byte | Payload::TypedByte | Payload::Tuple | Payload::TupleOr => 0,
            Payload::Ref(depth) => depth,
        };
        let tuple = matches!(payload, Payload::Tuple | Payload::TupleOr);
        if tuple {
            byte = fx.tuple(&[byte]);
        }
        for _ in 0..depth {
            byte = fx.ty(PNode::Ref(Mutbl::Not, byte));
        }
        let letter = fx.ty(PNode::Char);
        let members = fx.list(&[byte, letter]);
        let union = fx.ty(PNode::Union(members));
        let unit = fx.unit();
        let owner = fx.func("consume", 0, &[union], unit, Vec::new());
        fx.finish();

        // Bindings and alternatives must leave every unmentioned byte uncovered.
        for count in [255, 256] {
            let mut b = Bb::new();
            let x = b.param("x");
            let input = b.local(x);
            let mut byte_ty = b.ty(PNode::Uint(UintTy::U8));
            if tuple {
                let fields = b.t.intern_list(&[byte_ty])?;
                byte_ty = b.ty(PNode::Tuple(fields));
            }
            for _ in 0..depth {
                byte_ty = b.ty(PNode::Ref(Mutbl::Not, byte_ty));
            }
            let mut arms = Vec::new();
            let zero = b.int_pat_value(0)?;
            let (first, next) = match payload {
                Payload::TypedByte => (b.bind_typed_sub("alias", byte_ty, Some(zero)), 1),
                Payload::Tuple => {
                    let field = b.bind_sub("alias", zero);
                    (b.tuple_pat(&[field]), 1)
                }
                Payload::TupleOr => {
                    let one = b.int_pat_value(1)?;
                    let field = b.or_pat(&[zero, one]);
                    (b.tuple_pat(&[field]), 2)
                }
                Payload::Ref(2) => {
                    // Both alternatives interleave bindings and explicit references.
                    let alias = b.bind_sub("alias", zero);
                    let one = b.int_pat_value(1)?;
                    let second = b.bind_sub("alias", one);
                    let mut alternatives = [alias, second];
                    for point in &mut alternatives {
                        let inner = b.ref_pat(Mutbl::Not, *point);
                        let bound = b.bind_sub("inner", inner);
                        *point = b.ref_pat(Mutbl::Not, bound);
                    }
                    (b.or_pat(&alternatives), 2)
                }
                Payload::Byte | Payload::Ref(_) => (b.bind_sub("alias", zero), 1),
            };
            let arm = b.bind_typed_sub("byte", byte_ty, Some(first));
            arms.push((arm, b.tuple(&[])));
            for value in next..count {
                let mut point = b.int_pat_value(value)?;
                if tuple {
                    point = b.tuple_pat(&[point]);
                }
                if value % 2 == 1 {
                    for _ in 0..depth {
                        point = b.ref_pat(Mutbl::Not, point);
                    }
                }
                let arm = b.bind_typed_sub("byte", byte_ty, Some(point));
                arms.push((arm, b.tuple(&[])));
            }
            let rest = b.bind("rest");
            arms.push((rest, b.tuple(&[])));
            let root = b.match_(input, &arms);
            let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
            assert!(c.diags.is_empty(), "{payload:?}, {count} literals: {:?}", c.diags);
            let residual = c.local_ty.get(rest.ix()).map(|&ty| super::show(&fx, c.types.view(), ty));
            let expected = if count == 256 { "char" } else { original };
            assert_eq!(residual.as_deref(), Some(expected), "{payload:?}, {count} literals");
            assert_eq!(c.union_pat_of(rest), (count == 256).then_some(UnionPat::Variant(1)));
        }
    }
    Ok(())
}

#[test]
fn union_match_narrows_mixed_byte_range_and_literals_within_step_budget() -> Result<(), crate::CheckError> {
    let mut fx = crate::fixture::Fx::new();
    let byte = fx.u8();
    let flag = fx.ty(PNode::Bool);
    let members = fx.list(&[byte, flag]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, Vec::new());
    fx.finish();

    // Each prefix covers exactly 0 and 1. Only the final literal completes the byte domain.
    for (start, end, inclusive, last) in [
        (Some(0), 1, true, 254),
        (Some(0), 1, true, 255),
        (Some(0), 2, false, 255),
        (None, 1, true, 255),
        (None, 2, false, 255),
    ] {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let byte_ty = b.ty(PNode::Uint(UintTy::U8));
        let lo = start.map(|value| b.int_pat_value(value)).transpose()?;
        let hi = Some(b.int_pat_value(end)?);
        let range = b.push_pat(crate::body::Pat::Range { lo, hi, inclusive });
        let first = b.bind_typed_sub("byte", byte_ty, Some(range));
        let mut arms = std::vec![(first, b.tuple(&[]))];
        for value in 2..=last {
            let point = b.int_pat_value(value)?;
            let arm = b.bind_typed_sub("byte", byte_ty, Some(point));
            arms.push((arm, b.tuple(&[])));
        }
        let rest = b.bind("rest");
        arms.push((rest, b.tuple(&[])));
        let root = b.match_(input, &arms);
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        let residual = c.local_ty.get(rest.ix()).map(|&ty| super::show(&fx, c.types.view(), ty));
        let expected = if last == 255 { "bool" } else { "union(u8 | bool)" };
        assert_eq!(residual.as_deref(), Some(expected));
        assert_eq!(c.union_pat_of(rest), (last == 255).then_some(UnionPat::Variant(1)));
    }
    Ok(())
}

#[test]
fn union_match_combines_only_unguarded_bool_arms() {
    let mut fx = crate::fixture::Fx::new();
    let flag = fx.ty(PNode::Bool);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, letter]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, Vec::new());
    fx.finish();
    for (guarded, together) in [(false, false), (true, false), (false, true)] {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let flag_ty = b.ty(PNode::Bool);
        let yes = b.lit_pat(crate::body::Lit::Bool(true));
        let no = b.lit_pat(crate::body::Lit::Bool(false));
        let a = b.bind_typed_sub("a", flag_ty, Some(yes));
        let guard = guarded.then(|| b.local(a));
        let second = b.bind_typed_sub(if together { "a" } else { "b" }, flag_ty, Some(no));
        let rest = b.bind("rest");
        let root = if together {
            let either = b.or_pat(&[a, second]);
            let arms = [(either, b.tuple(&[])), (rest, b.tuple(&[]))];
            b.match_(input, &arms)
        } else {
            let arms = [(a, guard, b.tuple(&[])), (second, None, b.tuple(&[])), (rest, None, b.tuple(&[]))];
            b.match_guarded(input, &arms)
        };
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        let Some(&ty) = c.local_ty.get(rest.ix()) else { panic!("missing residual binding") };
        let expected = if guarded { "union(bool | char)" } else { "char" };
        assert_eq!(super::show(&fx, c.types.view(), ty), expected);
        assert_eq!(c.union_pat_of(rest), (!guarded).then_some(UnionPat::Variant(1)));
    }
}

#[test]
fn byte_string_patterns_cover_only_the_empty_length() {
    use crate::body::Lit;
    use crate::ids::Mutbl;

    let mut fx = crate::fixture::Fx::new();
    let byte = fx.u8();
    let slice = fx.ty(PNode::Slice(byte));
    let empty = fx.array(byte, 0);
    let singleton = fx.array(byte, 1);
    let unit = fx.unit();
    let mut consumer = |name, bytes| {
        let borrowed = fx.ty(PNode::Ref(Mutbl::Not, bytes));
        fx.func(name, 0, &[borrowed], unit, Vec::new())
    };
    let slices = consumer("slices", slice);
    let arrays = consumer("arrays", empty);
    let singletons = consumer("singletons", singleton);
    fx.finish();

    for (owner, len, with_nonempty, exhaustive) in [
        (slices, 0, true, true),
        (slices, 0, false, false),
        (arrays, 0, false, true),
        (singletons, 1, false, false),
    ] {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let literal = b.lit_pat(Lit::ByteStr(len));
        let mut arms = Vec::from([(literal, b.tuple(&[]))]);
        if with_nonempty {
            let elems = [b.wild(), b.wild()];
            arms.push((b.slice_pat(&elems, Some(1)), b.tuple(&[])));
        }
        let root = b.match_(input, &arms);
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        let expected = (!exhaustive).then_some(DiagCode::NonExhaustiveMatch);
        assert!(c.diags.iter().map(|d| d.code).eq(expected), "{owner:?}: {:?}", c.diags);
    }
}

#[test]
fn empty_byte_string_narrows_borrowed_arrays_and_slices_only_when_complete() {
    use crate::body::Lit;
    use crate::ids::Mutbl;

    for (array, with_nonempty) in [(true, false), (false, false), (false, true)] {
        let mut fx = crate::fixture::Fx::new();
        let byte = fx.u8();
        let bytes = if array { fx.array(byte, 0) } else { fx.ty(PNode::Slice(byte)) };
        let borrowed = fx.ty(PNode::Ref(Mutbl::Not, bytes));
        let letter = fx.ty(PNode::Char);
        let members = fx.list(&[borrowed, letter]);
        let union = fx.ty(PNode::Union(members));
        let unit = fx.unit();
        let owner = fx.func("consume", 0, &[union], unit, Vec::new());
        fx.finish();

        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let byte = b.ty(PNode::Uint(UintTy::U8));
        let bytes = if array {
            let usize_ty = b.ty(PNode::Uint(UintTy::Usize));
            let len = b.ty(PNode::ConstValue { ty: usize_ty, bits: 0 });
            b.ty(PNode::Array(byte, len))
        } else {
            b.ty(PNode::Slice(byte))
        };
        let ty = b.ty(PNode::Ref(Mutbl::Not, bytes));
        let empty = b.lit_pat(Lit::ByteStr(0));
        let payload = if with_nonempty {
            let elems = [b.wild(), b.wild()];
            let nonempty = b.slice_pat(&elems, Some(1));
            b.or_pat(&[empty, nonempty])
        } else {
            empty
        };
        let first = b.bind_typed_sub("taken", ty, Some(payload));
        let rest = b.bind("rest");
        let arms = [(first, b.tuple(&[])), (rest, b.tuple(&[]))];
        let root = b.match_(input, &arms);
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        let residual = c.local_ty.get(rest.ix()).map(|&ty| super::show(&fx, c.types.view(), ty));
        let covered = array || with_nonempty;
        let expected = if covered { "char" } else { "union(&[u8] | char)" };
        assert_eq!(residual.as_deref(), Some(expected));
        assert_eq!(c.union_pat_of(rest), covered.then_some(UnionPat::Variant(1)));
    }
}

#[test]
fn union_match_narrows_rest_only_slices_and_single_variant_payloads() {
    use crate::ids::{List, Mutbl};

    let mut fx = crate::fixture::Fx::new();
    let byte = fx.u8();
    let bytes = fx.ty(PNode::Slice(byte));
    let borrowed = fx.ty(PNode::Ref(Mutbl::Not, bytes));
    let (key, _) = fx.enum_("Single", 0, &[("Only", &[byte])]);
    let single = fx.adt(key, &[]);
    let letter = fx.ty(PNode::Char);
    let unit = fx.unit();
    let mut consumer = |name, member| {
        let members = fx.list(&[member, letter]);
        let union = fx.ty(PNode::Union(members));
        fx.func(name, 0, &[union], unit, Vec::new())
    };
    let slices = consumer("slices", bytes);
    let refs = consumer("refs", borrowed);
    let enums = consumer("enums", single);
    fx.finish();

    for owner in [slices, refs, enums] {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let (ty, payload) = if owner == enums {
            let wild = b.wild();
            let ty = b.ty(PNode::Adt(key, List::EMPTY));
            (ty, b.variant_pat(&["Single", "Only"], &[wild]))
        } else {
            let byte = b.ty(PNode::Uint(UintTy::U8));
            let slice = b.ty(PNode::Slice(byte));
            let ty = if owner == refs { b.ty(PNode::Ref(Mutbl::Not, slice)) } else { slice };
            let wild = b.wild();
            (ty, b.slice_pat(&[wild], Some(0)))
        };
        let first = b.bind_typed_sub("taken", ty, Some(payload));
        let rest = b.bind("rest");
        let arms = [(first, b.tuple(&[])), (rest, b.tuple(&[]))];
        let root = b.match_(input, &arms);
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(c.union_pat_of(rest), Some(UnionPat::Variant(1)));
        let Some(&ty) = c.local_ty.get(rest.ix()) else { panic!("missing residual binding") };
        assert_eq!(super::show(&fx, c.types.view(), ty), "char");
    }
}

#[test]
fn union_match_narrows_large_arrays_and_propagates_the_column_limit() {
    use crate::error::{CheckError, Limit};
    use crate::world::Needs;
    use crate::{InferCtx, check_with};

    let mut fx = crate::fixture::Fx::new();
    let flag = fx.ty(PNode::Bool);
    let array = fx.array(flag, 32);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[array, letter]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, Vec::new());
    fx.finish();

    let check = |together: bool, prefix: u32| {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let flag = b.ty(PNode::Bool);
        let usize_ty = b.ty(PNode::Uint(UintTy::Usize));
        let len = b.ty(PNode::ConstValue { ty: usize_ty, bits: 32 });
        let array = b.ty(PNode::Array(flag, len));
        let [yes, no] = [true, false].map(|value| {
            let bit = b.lit_pat(crate::body::Lit::Bool(value));
            if prefix == 0 {
                let rest = b.wild();
                return b.slice_pat(&[rest, bit], Some(0));
            }
            let mut elems = Vec::new();
            elems.push(bit);
            elems.extend((1..=prefix).map(|_| b.wild()));
            b.slice_pat(&elems, Some(prefix))
        });
        let fallback = if prefix == 0 { b.bind("rest") } else { b.wild() };
        let root = if together {
            let either = b.or_pat(&[yes, no]);
            let first = b.bind_typed_sub("a", array, Some(either));
            let arms = [(first, b.tuple(&[])), (fallback, b.tuple(&[]))];
            b.match_(input, &arms)
        } else {
            let first = b.bind_typed_sub("a", array, Some(yes));
            let second = b.bind_typed_sub("b", array, Some(no));
            let arms = [(first, b.tuple(&[])), (second, b.tuple(&[])), (fallback, b.tuple(&[]))];
            b.match_(input, &arms)
        };
        if prefix > 16 {
            let alloc = blaze_own::testing::heap().alloc();
            let mut cx = InferCtx::new_in(alloc);
            let result = check_with(&b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), Plant::None, alloc);
            assert!(matches!(result, Err(CheckError::Limit(Limit::Steps))));
        } else {
            let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
            assert!(c.diags.is_empty(), "{:?}", c.diags);
            assert_eq!(c.union_pat_of(fallback), Some(UnionPat::Variant(1)));
        }
    };
    for together in [false, true] {
        check(together, 1);
        check(together, 0);
        check(together, 17);
    }
}

#[test]
fn union_match_narrows_exhaustive_array_alternatives_and_unit_structs() {
    use crate::body::Lit;
    use crate::ids::List;

    let mut fx = crate::fixture::Fx::new();
    let flag = fx.ty(PNode::Bool);
    let array = fx.array(flag, 1);
    let key = fx.tuple_strukt("UnitErr", 0, &[]);
    fx.use_path("UnitErr", Def::Ctor { adt: key, variant: 0, kind: CtorKind::Unit });
    let error = fx.adt(key, &[]);
    let letter = fx.ty(PNode::Char);
    let unit = fx.unit();
    let mut consumer = |name, member| {
        let members = fx.list(&[member, letter]);
        let union = fx.ty(PNode::Union(members));
        fx.func(name, 0, &[union], unit, Vec::new())
    };
    let arrays = consumer("arrays", array);
    let errors = consumer("errors", error);
    fx.finish();

    for (owner, braces) in [(arrays, false), (errors, false), (errors, true)] {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let (ty, payload) = if owner == arrays {
            let flag = b.ty(PNode::Bool);
            let usize_ty = b.ty(PNode::Uint(UintTy::Usize));
            let len = b.ty(PNode::ConstValue { ty: usize_ty, bits: 1 });
            let array = b.ty(PNode::Array(flag, len));
            let alts = [true, false].map(|value| {
                let lit = b.lit_pat(Lit::Bool(value));
                b.slice_pat(&[lit], None)
            });
            (array, b.or_pat(&alts))
        } else {
            let error = b.ty(PNode::Adt(key, List::EMPTY));
            let pat = if braces { b.struct_pat(&["UnitErr"], &[], false) } else { b.path_pat(&["UnitErr"]) };
            (error, pat)
        };
        let first = b.bind_typed_sub("taken", ty, Some(payload));
        let rest = b.bind("rest");
        let arms = [(first, b.tuple(&[])), (rest, b.tuple(&[]))];
        let root = b.match_(input, &arms);
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(c.union_pat_of(rest), Some(UnionPat::Variant(1)));
        let Some(&ty) = c.local_ty.get(rest.ix()) else { panic!("missing residual binding") };
        assert_eq!(super::show(&fx, c.types.view(), ty), "char");
    }
}

#[test]
fn union_match_removes_exhaustive_bool_alternatives_and_array_patterns() {
    use crate::body::Lit;

    let mut fx = crate::fixture::Fx::new();
    let flag = fx.ty(PNode::Bool);
    let pair = fx.array(flag, 2);
    let letter = fx.ty(PNode::Char);
    let members = fx.list(&[flag, pair, letter]);
    let union = fx.ty(PNode::Union(members));
    let unit = fx.unit();
    let owner = fx.func("consume", 0, &[union], unit, Vec::new());
    fx.finish();

    for with_rest in [false, true] {
        let mut b = Bb::new();
        let x = b.param("x");
        let input = b.local(x);
        let flag_ty = b.ty(PNode::Bool);
        let usize_ty = b.ty(PNode::Uint(UintTy::Usize));
        let len = b.ty(PNode::ConstValue { ty: usize_ty, bits: 2 });
        let pair_ty = b.ty(PNode::Array(flag_ty, len));
        let yes = b.lit_pat(Lit::Bool(true));
        let no = if with_rest { b.wild() } else { b.lit_pat(Lit::Bool(false)) };
        let either = b.or_pat(&[yes, no]);
        let boolean = b.bind_typed_sub("flag", flag_ty, Some(either));
        let elems = [b.wild(), b.wild()];
        let array = b.slice_pat(&elems, with_rest.then_some(1));
        let pair = b.bind_typed_sub("pair", pair_ty, Some(array));
        let rest = b.bind("rest");
        let arms = [(boolean, None, b.tuple(&[])), (pair, None, b.tuple(&[])), (rest, None, b.tuple(&[]))];
        let root = b.match_guarded(input, &arms);
        let c = check_body(&fx, &b, owner, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(c.union_pat_of(rest), Some(UnionPat::Variant(2)));
        let Some(&ty) = c.local_ty.get(rest.ix()) else { panic!("missing residual binding") };
        assert_eq!(super::show(&fx, c.types.view(), ty), "char");
    }
}
