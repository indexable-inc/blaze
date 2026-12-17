//! Exercise the actual ZIR expansion and type check before evaluating either arm of `?`.

use alloc::string::String;

use blaze_air::const_eval_seam::{
    ConstTryKind, ConstTryPayload, ConstUsingCaps, RequiresArgBinding, RequiresConstEvaluator,
    RequiresConstVal, RequiresEvalOutcome, compute_requires_proof_digest,
};
use blaze_ty::effect_ty::{EffectRow, EffectSet};
use blaze_typeck::{BlazeEdition, Def, ItemKey, LangItem};

use super::{eval_int, eval_refusal};
use crate::const_requires::{BuiltinPredicate, ConstevalRequiresEvaluator};
use crate::fixture::World;
use crate::{At, ConstWorld, Refusal, host_index};

fn const_try_world() -> World {
    let mut w = World::new();
    w.blaze_edition(BlazeEdition::Blaze2026_11);
    w
}

/// Concrete instantiations of Result<u32, E> and Result<Infallible, E>.
fn result_branch(w: &mut World, error: &str) {
    w.enum_("Infallible", None, &[]);
    w.enum_("Result", None, &[("Ok", &["u32"], None), ("Err", &[error], None)]);
    // This fixture models Result<Infallible, E> with its own key.
    let residual = w.enum_("Residual", None, &[("Ok", &["Infallible"], None), ("Err", &[error], None)]);
    w.result_adt = Some(residual);
    let flow = w.enum_("ControlFlow", None, &[("Continue", &["u32"], None), ("Break", &["Residual"], None)]);
    let branch = w.const_fn(
        "branch", &[("r", "Result")], "ControlFlow",
        "{ match r {
            Result::Ok(v) => ControlFlow::Continue(v),
            Result::Err(e) => ControlFlow::Break(Residual::Err(e)),
        } }",
    );
    w.try_branch(branch, flow);
}

#[test]
fn continue_unwraps_in_const_static_and_inline_const() {
    let mut w = const_try_world();
    result_branch(&mut w, "i32");
    w.const_fn("ok_fn", &[], "Result", "{ Result::Ok(73) }");
    w.konst("P", "u32", "ok_fn()?");
    w.stat("S", "u32", "ok_fn()?");
    w.const_fn("inline_const", &[], "u32", "{ const { ok_fn()? } }");
    w.konst("I", "u32", "inline_const()");
    w.assert_build();
    for name in ["P", "S", "I"] {
        assert_eq!(eval_int(&mut w, name), Ok(73), "{name}");
    }
}

#[test]
fn pure_parse_and_from_str_execute_without_const_qualifiers() {
    let mut w = const_try_world();
    result_branch(&mut w, "i32");
    let from_str = w.plain_fn(
        "from_str", &[("raw", "&str")], "Result",
        r#"{ match raw { "a/b" => Result::Ok(3), other => Result::Err(42) } }"#,
    );
    let parse = w.str_method("parse", "Result", "{ from_str(raw) }");
    for item in [from_str, parse] {
        w.fn_effects(item, EffectRow::PURE, ConstUsingCaps::EMPTY);
    }
    w.konst("P", "u32", r#""a/b".parse()?"#);
    w.assert_build();
    assert_eq!(eval_int(&mut w, "P"), Ok(3));
}

fn check_failure(
    w: &mut World, item: ItemKey, source: &str, kind: ConstTryKind, payload: ConstTryPayload,
) -> Result<(), String> {
    w.assert_build();
    let error = eval_refusal(w, "BAD")?;
    let failure = error.as_const_try_failure().ok_or_else(|| alloc::format!("{error}"))?;
    assert_eq!((failure.kind, failure.payload), (kind, payload));
    let Ok(Some(typed)) = w.body(item) else { return Err(String::from("missing BAD body")) };
    assert_eq!(typed.body.blaze_edition, Some(BlazeEdition::Blaze2026_11));
    let root = typed.body.root;
    let Some(&range) = typed.body.expr_ranges.get(root.ix()) else { return Err(String::from("missing span")) };
    assert_eq!(typed.text.get(host_index(range.start)..host_index(range.end)), Some(source));
    assert_eq!(error.at, Some(At { body: item, range }));
    assert_eq!((failure.expr_index, failure.span_start, failure.span_end), (root.0, range.start, range.end));
    let message = alloc::format!("{error}");
    assert!(message.contains(&alloc::format!("{failure}")));
    assert!(!message.contains("the constant panicked"));
    Ok(())
}

#[test]
fn result_break_reports_exact_error_value_and_question_span() -> Result<(), String> {
    for (ty, value, payload) in [
        ("i32", "42", ConstTryPayload::Int(42)),
        ("i8", "-7", ConstTryPayload::Int(-7)),
        ("u64", "77", ConstTryPayload::Uint(77)),
        ("bool", "true", ConstTryPayload::Bool(true)),
        ("char", "'λ'", ConstTryPayload::Char('λ')),
        ("()", "()", ConstTryPayload::Unit),
        ("&str", r#""bad/λ""#, ConstTryPayload::from_str_trunc("bad/λ")),
        ("ParseError", "ParseError::At(-3)", ConstTryPayload::from_variant("At", 1, Some(-3))),
        ("Offset", "Offset { index: 9 }", ConstTryPayload::from_variant("Offset", 0, Some(9))),
        ("(u32, u32)", "(1, 2)", ConstTryPayload::Opaque),
    ] {
        let mut w = const_try_world();
        w.strukt("Offset", &[("index", "u32")]);
        w.enum_("ParseError", None, &[("Empty", &[], None), ("At", &["i16"], None)]);
        result_branch(&mut w, ty);
        w.const_fn("err_fn", &[], "Result", &alloc::format!("{{ Result::Err({value}) }}"));
        let item = w.konst("BAD", "u32", "err_fn()?");
        check_failure(&mut w, item, "err_fn()?", ConstTryKind::ResultErr, payload)?;
    }
    Ok(())
}

#[test]
fn option_break_and_continue() -> Result<(), String> {
    let mut w = const_try_world();
    w.enum_("Option", None, &[("Some", &["u32"], None), ("None", &[], None)]);
    let flow = w.enum_("ControlFlow", None, &[("Continue", &["u32"], None), ("Break", &["Option"], None)]);
    let branch = w.const_fn(
        "branch", &[("r", "Option")], "ControlFlow",
        "{ match r {
            Option::Some(v) => ControlFlow::Continue(v),
            Option::None => ControlFlow::Break(Option::None),
        } }",
    );
    w.try_branch(branch, flow);
    w.konst("P", "u32", "Option::Some(19)?");
    let item = w.konst("BAD", "u32", "Option::None?");
    check_failure(&mut w, item, "Option::None?", ConstTryKind::OptionNone, ConstTryPayload::None)?;
    assert_eq!(eval_int(&mut w, "P"), Ok(19));
    Ok(())
}

#[test]
fn single_none_requires_an_option_adt() -> Result<(), String> {
    for (name, kind, payload) in [
        ("Option", ConstTryKind::OptionNone, ConstTryPayload::None),
        ("Custom", ConstTryKind::ResultErr, ConstTryPayload::from_variant("None", 0, None)),
    ] {
        let mut w = const_try_world();
        w.enum_(name, None, &[("None", &[], None)]);
        let flow = w.enum_("ControlFlow", None, &[("Continue", &["u32"], None), ("Break", &[name], None)]);
        let branch = w.const_fn("branch", &[("r", name)], "ControlFlow", "{ ControlFlow::Break(r) }");
        w.try_branch(branch, flow);
        let source = alloc::format!("{name}::None?");
        let item = w.konst("BAD", "u32", &source);
        check_failure(&mut w, item, &source, kind, payload)?;
    }
    Ok(())
}

#[test]
fn known_adt_keys_distinguish_two_variant_lookalikes() -> Result<(), String> {
    for (name, source, payload) in [
        ("Maybe", "Maybe::None?", ConstTryPayload::from_variant("None", 1, None)),
        ("Outcome", "Outcome::Err(-7)?", ConstTryPayload::from_variant("Err", 1, Some(-7))),
    ] {
        let mut w = const_try_world();
        let option = w.enum_("Option", None, &[("Some", &["u32"], None), ("None", &[], None)]);
        let result = w.enum_("Result", None, &[("Ok", &["u32"], None), ("Err", &["i32"], None)]);
        w.enum_("Maybe", None, &[("Some", &["u32"], None), ("None", &[], None)]);
        w.enum_("Outcome", None, &[("Ok", &["u32"], None), ("Err", &["i32"], None)]);
        let flow = w.enum_("ControlFlow", None, &[("Continue", &["u32"], None), ("Break", &[name], None)]);
        let branch = w.const_fn("branch", &[("r", name)], "ControlFlow", "{ ControlFlow::Break(r) }");
        w.try_branch(branch, flow);
        let item = w.konst("BAD", "u32", source);
        check_failure(&mut w, item, source, ConstTryKind::ResultErr, payload)?;
        assert_eq!(w.option_adt(), Some(option));
        assert_eq!(w.result_adt(), Some(result));
    }
    Ok(())
}

#[test]
fn custom_residual_preserves_none_and_err_variants() -> Result<(), String> {
    for (value, payload) in [
        ("Residual::None", ConstTryPayload::from_variant("None", 1, None)),
        ("Residual::Err(-7)", ConstTryPayload::from_variant("Err", 2, Some(-7))),
    ] {
        let mut w = const_try_world();
        w.enum_("Residual", None, &[("Ok", &["u32"], None), ("None", &[], None), ("Err", &["i32"], None)]);
        let flow = w.enum_("ControlFlow", None, &[("Continue", &["u32"], None), ("Break", &["Residual"], None)]);
        let branch = w.const_fn("branch", &[("r", "Residual")], "ControlFlow", "{ ControlFlow::Break(r) }");
        w.try_branch(branch, flow);
        let source = alloc::format!("{value}?");
        let item = w.konst("BAD", "u32", &source);
        check_failure(&mut w, item, &source, ConstTryKind::ResultErr, payload)?;
    }
    Ok(())
}

#[test]
fn ordinary_const_fn_still_calls_from_residual() {
    let mut w = const_try_world();
    result_branch(&mut w, "u32");
    let conversion = w.const_fn(
        "from_residual", &[("r", "Residual")], "Result",
        "{ match r { Residual::Err(e) => Result::Err(e + 1), Residual::Ok(v) => Result::Ok(0) } }",
    );
    w.fx.lang_def(LangItem::TryTraitFromResidual, Def::Fn(conversion));
    let propagate = w.const_fn("propagate", &[], "Result", "{ Result::Ok(Result::Err(41)?) }");
    w.fx.set_const_fn(propagate);
    w.konst("P", "u32", "match propagate() { Result::Ok(v) => 0, Result::Err(e) => e }");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "P"), Ok(42));
}

#[test]
fn explicit_effects_gate_const_fn_calls() -> Result<(), String> {
    for (effects, caps) in [
        (EffectSet::PURE, ConstUsingCaps::FS),
        (EffectSet::FS, ConstUsingCaps::EMPTY),
        (EffectSet::NET, ConstUsingCaps::EMPTY),
        (EffectSet::STATE, ConstUsingCaps::EMPTY),
    ] {
        let mut w = World::new();
        w.blaze_edition(BlazeEdition::Blaze2026_11);
        let item = w.const_fn("answer", &[], "u32", "{ 42 }");
        w.fn_effects(item, EffectRow::Concrete(effects), caps);
        w.konst("P", "u32", "answer()");
        w.assert_build();
        assert_eq!(eval_refusal(&mut w, "P")?.refusal, Refusal::NotConstFn { item });
    }
    Ok(())
}

#[test]
fn edition_effects_and_authority_gate_unmarked_calls() -> Result<(), String> {
    for (edition, effects, caps, allowed) in [
        (Some(BlazeEdition::Blaze2026_11), EffectSet::PURE, ConstUsingCaps::EMPTY, true),
        (Some(BlazeEdition::Blaze2026_11), EffectSet::PURE, ConstUsingCaps::ALLOC, true),
        (Some(BlazeEdition::Blaze2026_11), EffectSet::ALLOC, ConstUsingCaps::ALLOC, true),
        (Some(BlazeEdition::Blaze2026_11), EffectSet::FS, ConstUsingCaps::EMPTY, false),
        (Some(BlazeEdition::Blaze2026_11), EffectSet::NET, ConstUsingCaps::EMPTY, false),
        (Some(BlazeEdition::Blaze2026_11), EffectSet::ALLOC, ConstUsingCaps::FS, false),
        (Some(BlazeEdition::Blaze2026_11), EffectSet::ALLOC.union(EffectSet::PANIC), ConstUsingCaps::ALLOC, false),
        (Some(BlazeEdition::Blaze2026_11), EffectSet::PURE, ConstUsingCaps::FS, false),
        (Some(BlazeEdition::Blaze2026_11), EffectSet::STATE, ConstUsingCaps::EMPTY, false),
        (None, EffectSet::PURE, ConstUsingCaps::EMPTY, false),
    ] {
        let mut w = World::new();
        if let Some(edition) = edition {
            w.blaze_edition(edition);
        }
        let item = w.plain_fn("answer", &[], "u32", "{ 42 }");
        w.fn_effects(item, EffectRow::Concrete(effects), caps);
        w.konst("P", "u32", "answer()");
        w.assert_build();
        if allowed {
            assert_eq!(eval_int(&mut w, "P"), Ok(42));
        } else {
            assert_eq!(eval_refusal(&mut w, "P")?.refusal, Refusal::NotConstFn { item });
        }
    }
    Ok(())
}

#[test]
fn relpath_requires_proof_and_failure_witness() -> Result<(), String> {
    let w = World::new();
    let mut evaluator = ConstevalRequiresEvaluator::new(&w);
    assert_eq!(evaluator.register_builtin(17, 5, BuiltinPredicate::RelPathValid), Ok(()));
    let predicate = "RelPath::is_valid(raw)";
    let valid = [RequiresArgBinding { param_name: "raw", value: RequiresConstVal::Str("a/b") }];
    let proof_digest = compute_requires_proof_digest(17, 5, &valid);
    for call in [8, 9] {
        assert_eq!(
            evaluator.eval_requires_predicate(17, 5, predicate, call, &valid),
            RequiresEvalOutcome::DischargedTrue { proof_digest },
        );
    }
    for raw in ["../bad", "", "/root", "a/../b", "a\0b", "a\\b"] {
        let args = [RequiresArgBinding { param_name: "raw", value: RequiresConstVal::Str(raw) }];
        let outcome = evaluator.eval_requires_predicate(17, 5, predicate, 8, &args);
        let RequiresEvalOutcome::FailedFalse(witness) = outcome else {
            return Err(alloc::format!("expected a false predicate for {raw:?}, got {outcome:?}"));
        };
        assert_eq!((witness.call_expr, witness.pred_expr), (8, 5));
        assert_eq!(witness.predicate_str(), predicate);
        assert_eq!(witness.args_str(), alloc::format!("raw = {raw:?}"));
    }
    assert_eq!(evaluator.eval_requires_predicate(17, 5, predicate, 8, &[]), RequiresEvalOutcome::RuntimeFallback);
    assert_eq!(evaluator.eval_requires_predicate(17, 9, "unknown", 8, &valid), RequiresEvalOutcome::RuntimeFallback);
    Ok(())
}

#[test]
fn integer_requires_comparison_needs_both_operands() {
    let w = World::new();
    let mut evaluator = ConstevalRequiresEvaluator::new(&w);
    assert_eq!(evaluator.register_builtin(17, 6, BuiltinPredicate::Lt), Ok(()));
    let lo = RequiresArgBinding { param_name: "lo", value: RequiresConstVal::Int(-1) };
    let hi = RequiresArgBinding { param_name: "hi", value: RequiresConstVal::Int(0) };
    assert_eq!(
        evaluator.eval_requires_predicate(17, 6, "<", 8, &[lo, hi]),
        RequiresEvalOutcome::DischargedTrue { proof_digest: compute_requires_proof_digest(17, 6, &[lo, hi]) },
    );
    assert_eq!(evaluator.eval_requires_predicate(17, 6, "<", 8, &[lo]), RequiresEvalOutcome::RuntimeFallback);
}

#[test]
fn unregistered_user_predicate_cannot_borrow_a_builtin_spelling() {
    let mut w = World::new();
    let user = w.plain_fn("is_valid", &[("raw", "&str")], "bool", "{ false }");
    w.assert_build();
    let mut evaluator = ConstevalRequiresEvaluator::new(&w);
    let args = [RequiresArgBinding { param_name: "raw", value: RequiresConstVal::Str("a/b") }];
    assert_eq!(evaluator.register_builtin(17, 5, BuiltinPredicate::RelPathValid), Ok(()));
    for (callee, pred) in [(user.0, 5), (17, 6)] {
        for spelling in ["RelPath::is_valid", "RelPath::is_valid(raw)"] {
            assert_eq!(
                evaluator.eval_requires_predicate(callee, pred, spelling, 8, &args),
                RequiresEvalOutcome::RuntimeFallback,
            );
        }
    }
}

#[test]
fn resolved_pure_body_decides_even_with_builtin_spelling() {
    let mut w = World::new();
    w.blaze_edition(BlazeEdition::Blaze2026_11);
    let item = w.plain_fn("is_valid", &[("raw", "&str")], "bool",
        r#"{ match raw { "a/b" => false, other => true } }"#);
    w.fn_effects(item, EffectRow::PURE, ConstUsingCaps::EMPTY);
    w.requires = Some((ItemKey(17), blaze_typeck::ExprId(5), item));
    w.assert_build();
    let mut evaluator = ConstevalRequiresEvaluator::new(&w);
    let check = |raw| [RequiresArgBinding { param_name: "raw", value: RequiresConstVal::Str(raw) }];
    assert!(matches!(
        evaluator.eval_requires_predicate(17, 5, "RelPath::is_valid", 8, &check("a/b")),
        RequiresEvalOutcome::FailedFalse(_),
    ));
    assert!(matches!(
        evaluator.eval_requires_predicate(17, 5, "RelPath::is_valid", 8, &check("../bad")),
        RequiresEvalOutcome::DischargedTrue { .. },
    ));
}
