use blaze_lint_defs::{Level, LintId};

use crate::body::{BinOp, BodyPath, BodyView, Expr, IntSuffix, Lit, Pat};
use crate::fixture::{Bb, Fx};
use crate::ids::{Edition, ExprId, IntTy, ItemKey, LangItem, Mutbl, Name, PatId, Range, UintTy};
use crate::portable::{PTy, PNode};
use crate::{ActiveLintMask, InferCtx, Needs, Outcome, TypedLintFinding, check_with_typed_lints};

use super::dispatch::{METHODS, Node, method_tag, visit};

fn pointer_comparison_case(lint: &'static str, make: impl Fn(&mut Fx, bool) -> PTy) {
    for positive in [false, true] {
        let mut fx = Fx::new();
        let pointer = make(&mut fx, positive);
        let output = fx.ty(PNode::Bool);
        let owner = fx.func("compare", 0, &[pointer, pointer], output, std::vec![]);
        fx.finish();
        let mut body = Bb::new();
        let left = body.param("left");
        let right = body.param("right");
        let left = body.local(left);
        let right = body.local(right);
        let comparison = body.bin(BinOp::Eq, left, right);
        assert_finding(&fx, body.view(owner, comparison), comparison, lint, positive, None);
    }
}

#[test]
fn ambiguous_wide_pointer_comparisons() {
    pointer_comparison_case("ambiguous_wide_pointer_comparisons", |fx, wide| {
        let item = fx.u32();
        let pointee = if wide { fx.ty(PNode::Slice(item)) } else { item };
        fx.ty(PNode::Ptr(Mutbl::Not, pointee))
    });
}

#[test]
fn unpredictable_function_pointer_comparisons() {
    pointer_comparison_case("unpredictable_function_pointer_comparisons", |fx, function| {
        let output = fx.u32();
        if function {
            let signature = fx.list(&[output]);
            fx.ty(PNode::FnPtr(signature, crate::ids::FnPtrHeader::RUST))
        } else {
            fx.ty(PNode::Ptr(Mutbl::Not, output))
        }
    });
}

#[path = "dispatch_wave2_tests.rs"]
mod wave2;

fn check(fx: &Fx, view: BodyView<'_>, active: ActiveLintMask, source: Option<&str>) -> std::vec::Vec<TypedLintFinding> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut tys = InferCtx::new_in(alloc);
    let (outcome, findings) =
        check_with_typed_lints(&view, fx, &mut tys, &Needs::new_in(alloc), active, source, alloc).unwrap();
    use blaze_own::DropWith;
    let findings = blaze_own::LinearGuard::new(findings, |v| v.drop_with(alloc));
    let Outcome::Done(checked) = outcome else { panic!("fixture world should answer every question") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    std::vec::Vec::from(findings.as_slice())
}

fn pair(
    lint: &'static str,
    signature: impl Fn(&mut Fx) -> (std::vec::Vec<PTy>, PTy),
    build: impl Fn(&mut Bb, bool) -> (ExprId, ExprId),
) {
    pair_with_text(lint, signature, |body, positive| {
        let (root, target) = build(body, positive);
        (root, target, std::vec![])
    });
}

fn assert_finding(fx: &Fx, view: BodyView<'_>, target: ExprId, lint: &'static str, positive: bool, source: Option<&str>) {
    let id = LintId::named(lint);
    let active = ActiveLintMask::for_body(view.edition, |candidate| {
        Some(if candidate == id { Level::Warn } else { Level::Allow })
    });
    let findings = check(fx, view, active, source);
    let disabled = ActiveLintMask::for_body(view.edition, |_| Some(Level::Allow));
    assert!(check(fx, view, disabled, source).is_empty(), "disabled {lint}");
    if positive {
        assert_eq!(findings.len(), 1, "{lint}: {findings:?}");
        assert_eq!(findings[0].lint, id);
        assert_eq!(findings[0].at, view.expr_range(target));
        let unrelated = LintId::named(if lint == "path_statements" {
            "noop_method_call"
        } else {
            "path_statements"
        });
        let disabled = ActiveLintMask::for_body(view.edition, |candidate| {
            Some(if candidate == unrelated { Level::Warn } else { Level::Allow })
        });
        let findings = check(fx, view, disabled, source);
        assert!(findings.iter().all(|finding| finding.lint != id), "{lint}: {findings:?}");
    } else {
        assert!(findings.is_empty(), "{lint}: {findings:?}");
    }
}

/// Runs both cases with source ranges for literals whose spelling the lint inspects.
fn pair_with_text(
    lint: &'static str,
    signature: impl Fn(&mut Fx) -> (std::vec::Vec<PTy>, PTy),
    build: impl Fn(&mut Bb, bool) -> (ExprId, ExprId, std::vec::Vec<(ExprId, &'static str)>),
) {
    for positive in [false, true] {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, std::vec![], &[]);
        fx.lang(LangItem::Sized, sized);
        let (inputs, output) = signature(&mut fx);
        let owner = fx.func("test", 0, &inputs, output, std::vec![]);
        fx.finish();
        let mut body = Bb::new();
        let (root, target, text) = build(&mut body, positive);
        let mut view = body.view(owner, root);
        let mut ranges = view.expr_ranges.to_vec();
        let mut source = std::string::String::new();
        for (expr, text) in text {
            let start = u32::try_from(source.len()).expect("fixture start fits a source range");
            source.push_str(text);
            let end = u32::try_from(source.len()).expect("fixture end fits a source range");
            ranges[expr.ix()] = Range { start, end };
        }
        view.expr_ranges = &ranges;
        let source = (!source.is_empty()).then_some(source.as_str());
        assert_finding(&fx, view, target, lint, positive, source);
    }
}

fn bool_binary(positive: bool, body: &mut Bb, rhs: impl FnOnce(&mut Bb, bool, PatId, PatId) -> ExprId) -> (ExprId, ExprId) {
    let left = body.param("left");
    let right = body.param("right");
    let lhs = body.local(left);
    let rhs = rhs(body, positive, left, right);
    let root = body.bin(BinOp::Eq, lhs, rhs);
    (root, root)
}

// Lowering represents a range as a struct whose lang-item path has no name segments.
fn range_paths(view: BodyView<'_>, range: ExprId, lang: LangItem) -> std::vec::Vec<BodyPath> {
    let Expr::Struct { path, .. } = view.expr(range).unwrap() else { unreachable!() };
    let mut paths = view.paths.to_vec();
    paths[path.ix()].segments = crate::ids::List::EMPTY;
    paths[path.ix()].lang = Some(lang);
    paths
}

#[test]
fn manual_memcpy() {
    for positive in [false, true] {
        let (mut fx, _) = crate::fixture::loops();
        let item = fx.u32();
        let array = fx.array(item, 4);
        let unit = fx.unit();
        let owner = fx.func("copy_arrays", 0, &[array, array], unit, std::vec![]);
        fx.finish();
        let mut body = Bb::new();
        let dst = body.param_mut("dst");
        let src = body.param("src");
        // for i in 0..4 { dst[i] = src[i]; }; a nonzero start is the control.
        let start = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), u128::from(!positive));
        let end = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), 4);
        let range = body.struct_lit(&[], &[("start", start), ("end", end)], None);
        let into_iter = body.lang(LangItem::IntoIterIntoIter);
        let scrutinee = body.call(into_iter, &[range]);
        let iter = body.bind_mut("iter");
        let iter_expr = body.local(iter);
        let iter_ref = body.borrow(Mutbl::Mut, iter_expr);
        let next = body.lang(LangItem::IteratorNext);
        let next = body.call(next, &[iter_ref]);
        let none = body.path_pat(&[]);
        let exit = body.break_(ExprId(0));
        let index = body.bind("i");
        let some = body.lang_variant_pat(LangItem::OptionSome, &[index]);
        let dst = body.local(dst);
        let lhs_index = body.local(index);
        let lhs = body.index(dst, lhs_index);
        let src = body.local(src);
        let rhs_index = body.local(index);
        let rhs = body.index(src, rhs_index);
        let assign = body.assign_expr(lhs, rhs);
        let assign = body.semi(assign);
        let copied = body.block(&[assign], None);
        let step = body.match_(next, &[(none, exit), (some, copied)]);
        let step = body.semi(step);
        let loop_body = body.block(&[step], None);
        let loop_ = body.loop_(loop_body);
        body.patch_break_target(exit, loop_);
        let root = body.match_(scrutinee, &[(iter, loop_)]);
        let mut view = body.view(owner, root);
        let mut paths = range_paths(view, range, LangItem::Range);
        let Pat::Path(none_path) = view.pat(none).unwrap() else { unreachable!() };
        paths[none_path.ix()].lang = Some(LangItem::OptionNone);
        view.paths = &paths;
        assert_finding(&fx, view, root, "clippy::manual_memcpy", positive, None);
    }
}

#[test]
fn useless_vec() {
    pair_with_text("clippy::useless_vec", |fx| {
        let item = fx.u32();
        let slice = fx.ty(PNode::Slice(item));
        let slice_ref = fx.r(Mutbl::Not, slice);
        let vec = fx.strukt("Vec", 0, &[]);
        let vec = fx.adt(vec, &[]);
        let deref = fx.tr("Deref", 1, std::vec![], &["Target"]);
        fx.lang(LangItem::Deref, deref);
        let self_ty = fx.param(0);
        let self_ref = fx.r(Mutbl::Not, self_ty);
        let target = fx.alias(deref, "Target", &[self_ty]);
        let target_ref = fx.r(Mutbl::Not, target);
        fx.trait_fn(deref, "deref", true, &[self_ref], target_ref);
        fx.imp("vec_deref", 0, vec, Some((deref, &[])), &[("Target", slice)], std::vec![]);
        fx.func("make_vec", 0, &[], vec, std::vec![]);
        let usize_ = fx.usize();
        let implementation = fx.imp("slice", 0, slice, None, &[], std::vec![]);
        fx.impl_fn(implementation, "len", true, &[slice_ref], usize_);
        (std::vec![], usize_)
    }, |body, positive| {
        let factory = body.path(&["make_vec"]);
        let vector = body.call(factory, &[]);
        let root = body.method(vector, "len", &[]);
        // Both calls dereference to a slice; only the macro expansion should warn.
        (root, vector, std::vec![(vector, if positive { "vec![1u32]" } else { "make_vec()" })])
    });
}

#[test]
fn cmp_owned() {
    pair("clippy::cmp_owned", |fx| {
        let str_ = fx.ty(PNode::Str);
        let text = fx.r(Mutbl::Not, str_);
        let string = fx.strukt("String", 0, &[]);
        let string = fx.adt(string, &[]);
        let implementation = fx.imp("str", 0, str_, None, &[], std::vec![]);
        fx.impl_fn(implementation, "to_owned", true, &[text], string);
        let eq = fx.tr("PartialEq", 2, std::vec![], &[]);
        fx.lang(LangItem::PartialEq, eq);
        let self_ty = fx.param(0);
        let rhs_ty = fx.param(1);
        let self_ref = fx.r(Mutbl::Not, self_ty);
        let rhs_ref = fx.r(Mutbl::Not, rhs_ty);
        let flag = fx.ty(PNode::Bool);
        fx.trait_fn(eq, "eq", true, &[self_ref, rhs_ref], flag);
        fx.imp("string_eq_str", 0, string, Some((eq, &[text])), &[], std::vec![]);
        (std::vec![text, string, text], flag)
    }, |body, positive| {
        let text = body.param("text");
        let owned = body.param("owned");
        let other = body.param("other");
        // Comparing an existing owned string does not allocate for the comparison.
        let lhs = if positive {
            let text = body.local(text);
            body.method(text, "to_owned", &[])
        } else {
            body.local(owned)
        };
        let rhs = body.local(other);
        let root = body.bin(BinOp::Eq, lhs, rhs);
        (root, root)
    });
}

#[test]
fn manual_strip() {
    for positive in [false, true] {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, std::vec![], &[]);
        fx.lang(LangItem::Sized, sized);
        let str_ = fx.ty(PNode::Str);
        let text = fx.r(Mutbl::Not, str_);
        let usize_ = fx.usize();
        let flag = fx.ty(PNode::Bool);
        let range = fx.strukt("RangeFrom", 0, &[("start", usize_)]);
        fx.lang_def(LangItem::RangeFrom, crate::world::Def::Adt(range));
        let range = fx.adt(range, &[]);
        let implementation = fx.imp("str", 0, str_, None, &[], std::vec![]);
        fx.impl_fn(implementation, "starts_with", true, &[text, text], flag);
        fx.impl_fn(implementation, "len", true, &[text], usize_);
        let index = fx.tr("Index", 2, std::vec![], &["Output"]);
        fx.lang(LangItem::Index, index);
        let self_ty = fx.param(0);
        let index_ty = fx.param(1);
        let self_ref = fx.r(Mutbl::Not, self_ty);
        let output = fx.alias(index, "Output", &[self_ty, index_ty]);
        let output_ref = fx.r(Mutbl::Not, output);
        fx.trait_fn(index, "index", true, &[self_ref, index_ty], output_ref);
        fx.imp("str_index_range", 0, str_, Some((index, &[range])), &[("Output", str_)], std::vec![]);
        let unit = fx.unit();
        let owner = fx.func("strip", 0, &[text, text, text], unit, std::vec![]);
        fx.finish();
        let mut body = Bb::new();
        let text = body.param("text");
        let prefix = body.param("prefix");
        let other = body.param("other");
        let receiver = body.local(text);
        let pattern = body.local(prefix);
        let cond = body.method(receiver, "starts_with", &[pattern]);
        // The control slices by another pattern's length after the same prefix check.
        let pattern = body.local(if positive { prefix } else { other });
        let start = body.method(pattern, "len", &[]);
        let range = body.struct_lit(&[], &[("start", start)], None);
        let base = body.local(text);
        let slice = body.index(base, range);
        let slice = body.borrow(Mutbl::Not, slice);
        let suffix = body.bind("suffix");
        let suffix = body.let_(suffix, None, slice);
        let then = body.block(&[suffix], None);
        let root = body.if_(cond, then, None);
        let mut view = body.view(owner, root);
        let paths = range_paths(view, range, LangItem::RangeFrom);
        view.paths = &paths;
        assert_finding(&fx, view, root, "clippy::manual_strip", positive, None);
    }
}

#[test]
fn redundant_clone() {
    pair("clippy::redundant_clone", |fx| {
        let clone = fx.tr("Clone", 1, std::vec![], &[]);
        fx.lang(LangItem::Clone, clone);
        fx.use_trait(clone);
        let self_ty = fx.param(0);
        let self_ref = fx.r(Mutbl::Not, self_ty);
        fx.trait_fn(clone, "clone", true, &[self_ref], self_ty);
        let data = fx.strukt("Data", 0, &[]);
        let data = fx.adt(data, &[]);
        fx.imp("data_clone", 0, data, Some((clone, &[])), &[], std::vec![]);
        (std::vec![data], data)
    }, |body, positive| {
        let seed = body.param("seed");
        let seed = body.local(seed);
        let value = body.bind("value");
        let init = body.let_(value, None, seed);
        let mut stmts = std::vec![init];
        if !positive {
            // A second use prevents treating this as a single-use local clone.
            let read = body.local(value);
            let read = body.borrow(Mutbl::Not, read);
            stmts.push(body.semi(read));
        }
        let receiver = body.local(value);
        let cloned = body.method(receiver, "clone", &[]);
        (body.block(&stmts, Some(cloned)), cloned)
    });
}

#[test]
fn significant_drop_in_scrutinee() {
    pair("clippy::significant_drop_in_scrutinee", |fx| {
        let flag = fx.ty(PNode::Bool);
        let guard = fx.strukt("Guard", 0, &[("value", flag)]);
        let guard = fx.adt(guard, &[]);
        let mutex = fx.strukt("Mutex", 0, &[]);
        let mutex = fx.adt(mutex, &[]);
        let mutex_ref = fx.r(Mutbl::Not, mutex);
        let implementation = fx.imp("mutex", 0, mutex, None, &[], std::vec![]);
        fx.impl_fn(implementation, "lock", true, &[mutex_ref], guard);
        (std::vec![mutex], fx.unit())
    }, |body, positive| {
        let mutex = body.param("mutex");
        let receiver = body.local(mutex);
        let lock = body.method(receiver, "lock", &[]);
        let mut stmts = std::vec![];
        let guard = if positive { lock } else {
            // A named guard has an explicit lifetime outside the match scrutinee.
            let guard = body.bind("guard");
            stmts.push(body.let_(guard, None, lock));
            body.local(guard)
        };
        let scrutinee = body.field_expr(guard, "value");
        let arm = body.wild();
        let arm_body = body.block(&[], None);
        let matched = body.match_(scrutinee, &[(arm, arm_body)]);
        (body.block(&stmts, Some(matched)), scrutinee)
    });
}

#[test]
fn collection_is_never_read() {
    for positive in [false, true] {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, std::vec![], &[]);
        fx.lang(LangItem::Sized, sized);
        let item = fx.u32();
        let vec = fx.strukt("Vec", 0, &[]);
        let vec = fx.adt(vec, &[]);
        let vec_mut = fx.r(Mutbl::Mut, vec);
        let vec_ref = fx.r(Mutbl::Not, vec);
        let unit = fx.unit();
        let usize_ = fx.usize();
        fx.func("make_vec", 0, &[], vec, std::vec![]);
        let implementation = fx.imp("vec", 0, vec, None, &[], std::vec![]);
        fx.impl_fn(implementation, "push", true, &[vec_mut, item], unit);
        fx.impl_fn(implementation, "len", true, &[vec_ref], usize_);
        let owner = fx.func("fill", 0, &[], unit, std::vec![]);
        fx.finish();
        let mut body = Bb::new();
        let factory = body.path(&["make_vec"]);
        let init = body.call(factory, &[]);
        let vector = body.bind_mut("vector");
        let init = body.let_(vector, None, init);
        let mut stmts = std::vec![init];
        for value in [1, 2] {
            let receiver = body.local(vector);
            let value = body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), value);
            let push = body.method(receiver, "push", &[value]);
            stmts.push(body.semi(push));
        }
        if !positive {
            let receiver = body.local(vector);
            let read = body.method(receiver, "len", &[]);
            stmts.push(body.semi(read));
        }
        let root = body.block(&stmts, None);
        let view = body.view(owner, root);
        let id = LintId::named("clippy::collection_is_never_read");
        let active = ActiveLintMask::for_body(view.edition, |candidate| {
            Some(if candidate == id { Level::Warn } else { Level::Allow })
        });
        let findings = check(&fx, view, active, None);
        assert_eq!(findings.len(), usize::from(positive), "{findings:?}");
        if positive {
            assert_eq!(findings[0].lint, id);
            assert_eq!(findings[0].at, view.pat_range(vector));
        }
    }
}

fn bools_to_bool(fx: &mut Fx) -> (std::vec::Vec<PTy>, PTy) {
    let flag = fx.ty(PNode::Bool);
    (std::vec![flag, flag], flag)
}

#[test]
fn path_statements() {
    pair("path_statements", |fx| (std::vec![fx.u32()], fx.unit()), |body, positive| {
        let binding = body.param("value");
        let expr = if positive { body.local(binding) } else { body.bool() };
        let stmt = body.semi(expr);
        (body.block(&[stmt], None), expr)
    });
}

#[test]
fn unreachable_code() {
    pair("unreachable_code", |fx| (std::vec![], fx.unit()), |body, positive| {
        let exit = body.e(Expr::Return { value: None });
        let live_or_dead = body.bool();
        let exit_stmt = body.semi(exit);
        let following_stmt = body.semi(live_or_dead);
        let order = if positive { [exit_stmt, following_stmt] } else { [following_stmt, exit_stmt] };
        (body.block(&order, None), live_or_dead)
    });
}

#[test]
fn eq_op() {
    pair("clippy::eq_op", bools_to_bool, |body, positive| {
        bool_binary(positive, body, |body, positive, left, right| {
            body.local(if positive { left } else { right })
        })
    });
}

#[test]
fn bool_comparison() {
    pair("clippy::bool_comparison", bools_to_bool, |body, positive| {
        bool_binary(positive, body, |body, positive, _, right| {
            if positive { body.bool() } else { body.local(right) }
        })
    });
}

#[test]
fn unnecessary_cast() {
    pair("clippy::unnecessary_cast", |fx| (std::vec![fx.u32()], fx.u32()), |body, positive| {
        let binding = body.param("value");
        let operand = body.local(binding);
        let ty = body.ty(PNode::Uint(UintTy::U32));
        let operand = if positive {
            operand
        } else {
            let narrow = body.ty(PNode::Uint(UintTy::U8));
            body.e(Expr::Cast { operand, ty: narrow })
        };
        let cast = body.e(Expr::Cast { operand, ty });
        (cast, cast)
    });
}

#[test]
fn cast_abs_to_unsigned() {
    pair("clippy::cast_abs_to_unsigned", |fx| {
        let signed = fx.ty(PNode::Int(IntTy::I32));
        let inherent = fx.imp("Signed", 0, signed, None, &[], std::vec![]);
        fx.impl_fn(inherent, "abs", true, &[signed], signed);
        fx.impl_fn(inherent, "signum", true, &[signed], signed);
        (std::vec![signed], fx.u32())
    }, |body, positive| {
        let param = body.param("value");
        let receiver = body.local(param);
        let operand = body.method(receiver, if positive { "abs" } else { "signum" }, &[]);
        let ty = body.ty(PNode::Uint(UintTy::U32));
        let cast = body.e(Expr::Cast { operand, ty });
        (cast, cast)
    });
}

#[test]
fn self_assignment() {
    pair("clippy::self_assignment", |fx| {
        let value = fx.u32();
        (std::vec![value, value], fx.unit())
    }, |body, positive| {
        let first = body.param_mut("first");
        let second = body.param("second");
        let lhs = body.local(first);
        let rhs = body.local(if positive { first } else { second });
        let assign = body.e(Expr::Assign { lhs, rhs });
        (assign, assign)
    });
}

#[test]
fn erasing_op() {
    pair("clippy::erasing_op", |fx| (std::vec![fx.u32()], fx.u32()), |body, positive| {
        let binding = body.param("value");
        let lhs = body.local(binding);
        let rhs = body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), u128::from(!positive));
        let op = body.bin(BinOp::Mul, lhs, rhs);
        (op, op)
    });
}

#[test]
fn out_of_bounds_indexing() {
    pair("clippy::out_of_bounds_indexing", |fx| {
        let item = fx.u32();
        (std::vec![fx.array(item, 1)], item)
    }, |body, positive| {
        let array = body.param("array");
        let array = body.local(array);
        let offset = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), u128::from(positive));
        let index = body.index(array, offset);
        (index, index)
    });
}

#[test]
fn never_loop() {
    pair("clippy::never_loop", |fx| (std::vec![], fx.unit()), |body, positive| {
        let target = ExprId(2);
        let exit = if positive { body.break_(target) } else { body.e(Expr::Continue { target }) };
        let stmt = body.semi(exit);
        let block = body.block(&[stmt], None);
        let root = body.e(Expr::Loop { body: block });
        assert_eq!(root, target);
        (root, root)
    });
}

#[test]
fn match_bool() {
    pair("clippy::match_bool", bools_to_bool, |body, positive| {
        let left = body.param("left");
        let right = body.param("right");
        let scrutinee = body.local(left);
        let yes = body.local(right);
        let no = body.e(Expr::Lit(Lit::Bool(false)));
        let root = if positive {
            let truth = body.lit_pat(Lit::Bool(true));
            let falsity = body.lit_pat(Lit::Bool(false));
            body.match_(scrutinee, &[(truth, yes), (falsity, no)])
        } else {
            body.e(Expr::If { cond: scrutinee, then: yes, else_: Some(no) })
        };
        (root, root)
    });
}

#[test]
fn method_hash_matches_linear_search() {
    let spellings = METHODS.iter().map(|&(_, spelling)| spelling);
    for spelling in spellings.chain(["", "Clone", "clone_", "unknown", "iter_mut"]) {
        let linear = METHODS.iter().find_map(|&(tag, candidate)| (candidate == spelling).then_some(tag));
        assert_eq!(method_tag(Name::of(spelling)), linear, "{spelling:?}");
    }
}

#[test]
fn absurd_extreme_comparisons() {
    pair("clippy::absurd_extreme_comparisons", |fx| {
        (std::vec![fx.u32()], fx.ty(PNode::Bool))
    }, |body, positive| {
        let binding = body.param("value");
        let lhs = body.local(binding);
        let rhs = body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), u128::from(!positive));
        let op = body.bin(BinOp::Lt, lhs, rhs);
        (op, op)
    });
}

#[test]
fn ineffective_bit_mask() {
    pair("clippy::ineffective_bit_mask", |fx| {
        (std::vec![fx.u32()], fx.ty(PNode::Bool))
    }, |body, positive| {
        let binding = body.param("value");
        let value = body.local(binding);
        let bit = body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), 1);
        let masked = body.bin(BinOp::BitOr, value, bit);
        let threshold = body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), if positive { 3 } else { 2 });
        let root = body.bin(BinOp::Gt, masked, threshold);
        (root, root)
    });
}

#[test]
fn misrefactored_assign_op() {
    pair("clippy::misrefactored_assign_op", |fx| {
        let int = fx.u32();
        (std::vec![int, int], fx.unit())
    }, |body, positive| {
        let binding = body.param_mut("value");
        let other = body.param("other");
        let lhs = body.local(binding);
        let inner_lhs = body.local(if positive { binding } else { other });
        let inner_rhs = body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), 1);
        let rhs = body.bin(BinOp::Add, inner_lhs, inner_rhs);
        let root = body.e(Expr::AssignOp { op: BinOp::Add, lhs, rhs });
        (root, root)
    });
}

#[test]
fn unused_assignments() {
    pair("unused_assignments", |fx| (std::vec![fx.u32()], fx.u32()), |body, positive| {
        let value = body.param_mut("value");
        let lhs = body.local(value);
        let literal = body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), 1);
        let first = body.assign_expr(lhs, literal);
        let first_stmt = body.semi(first);
        let lhs = body.local(value);
        let rhs = if positive {
            body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), 2)
        } else {
            body.local(value)
        };
        let last = body.assign_expr(lhs, rhs);
        let last_stmt = body.semi(last);
        let tail = body.local(value);
        (body.block(&[first_stmt, last_stmt], Some(tail)), first)
    });
}

#[test]
fn unused_variables_respects_underscore() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, std::vec![], &[]);
    fx.lang(LangItem::Sized, sized);
    let input = fx.u32();
    let output = fx.unit();
    let owner = fx.func("test", 0, &[input], output, std::vec![]);
    fx.finish();
    let id = LintId::named("unused_variables");
    for (name, expected) in [("x", 1), ("_", 0)] {
        let mut body = Bb::new();
        let param = body.param(name);
        let root = body.block(&[], None);
        let view = body.view(owner, root);
        let active = ActiveLintMask::for_body(view.edition, |candidate| {
            Some(if candidate == id { Level::Warn } else { Level::Allow })
        });
        let source = std::format!("{}{name}", " ".repeat(1000));
        let findings = check(&fx, view, active, Some(&source));
        assert_eq!(findings.len(), expected, "{findings:?}");
        if expected != 0 {
            assert_eq!(findings[0].lint, id);
            assert_eq!(findings[0].at, view.pat_range(param));
        }
    }
}

#[test]
fn defaults_and_explicit_levels() {
    let edition = Edition::E2021;
    let defaults = ActiveLintMask::for_body(edition, |_| None);
    for name in [
        "path_statements", "clippy::eq_op", "clippy::misrefactored_assign_op",
        "clippy::bool_comparison", "clippy::single_match",
    ] {
        assert!(defaults.contains(LintId::named(name)), "{name}");
    }
    for name in [
        "clippy::redundant_clone", "clippy::significant_drop_in_scrutinee",
        "clippy::option_if_let_else", "clippy::equatable_if_let",
        "clippy::collection_is_never_read", "clippy::match_bool",
    ] {
        assert!(!defaults.contains(LintId::named(name)), "{name}");
    }
    let builtin = LintId::named("path_statements");
    let nursery = LintId::named("clippy::equatable_if_let");
    let overridden = ActiveLintMask::for_body(edition, |id| {
        if id == nursery { Some(Level::Warn) } else { (id == builtin).then_some(Level::Allow) }
    });
    assert!(!overridden.contains(builtin));
    assert!(overridden.contains(nursery));
}

#[test]
fn empty_mask_skips_every_visit_and_handler() {
    let mut body = Bb::new();
    let binding = body.bind("value");
    let value = body.bool();
    let init = body.let_(binding, None, value);
    let read = body.local(binding);
    let statement = body.semi(read);
    let root = body.block(&[init, statement], None);
    let view = body.view(ItemKey(0), root);
    visit::<()>(
        view,
        ActiveLintMask::EMPTY,
        |_| panic!("empty mask visited a node"),
        |_, _| panic!("empty mask entered a handler"),
    ).unwrap();
}

#[test]
fn visits_each_flat_column_once() {
    let mut body = Bb::new();
    let binding = body.bind("value");
    let value = body.bool();
    let init = body.let_(binding, None, value);
    let read = body.local(binding);
    let statement = body.semi(read);
    let root = body.block(&[init, statement], None);
    let view = body.view(ItemKey(0), root);
    let mut expr_visits = std::vec![0; view.exprs.len()];
    let mut pat_visits = std::vec![0; view.pats.len()];
    let mut stmt_visits = std::vec![0; view.stmts.len()];
    let active = ActiveLintMask::for_body(view.edition, |_| None);
    visit::<()>(
        view,
        active,
        |node| match node {
            Node::Expr(id, _) => expr_visits[id.ix()] += 1,
            Node::Pat(id, _) => pat_visits[id.ix()] += 1,
            Node::Stmt(id, _) => stmt_visits[id.ix()] += 1,
        },
        |_, _| Ok(()),
    ).unwrap();
    assert!(expr_visits.into_iter().chain(pat_visits).chain(stmt_visits).all(|n| n == 1));
}

fn literal_if_let(body: &mut Bb, positive: bool, literal: Lit) -> (ExprId, ExprId) {
    let value = body.param("value");
    let cond = if positive {
        let init = body.local(value);
        let pat = body.lit_pat(literal);
        body.e(Expr::Let { pat, init })
    } else {
        body.bool()
    };
    let yes = body.bool();
    let no = body.e(Expr::Lit(Lit::Bool(false)));
    let root = body.e(Expr::If { cond, then: yes, else_: Some(no) });
    (root, cond)
}

#[test]
fn redundant_pattern_matching() {
    pair("clippy::redundant_pattern_matching", |fx| {
        let flag = fx.ty(PNode::Bool);
        (std::vec![flag], flag)
    }, |body, positive| literal_if_let(body, positive, Lit::Bool(true)));
}

#[test]
fn equatable_if_let() {
    pair("clippy::equatable_if_let",
        |fx| (std::vec![fx.ty(PNode::Char)], fx.ty(PNode::Bool)),
        |body, positive| literal_if_let(body, positive, Lit::Char));
}

#[test]
fn single_match() {
    pair("clippy::single_match", |fx| (std::vec![fx.ty(PNode::Char)], fx.unit()), |body, positive| {
        let binding = body.param("value");
        let scrutinee = body.local(binding);
        let pat = body.lit_pat(Lit::Char);
        let wildcard = body.wild();
        let nontrivial = body.e(Expr::Return { value: None });
        let other = if positive { body.block(&[], None) } else { body.e(Expr::Return { value: None }) };
        let matched = body.match_(scrutinee, &[(pat, nontrivial), (wildcard, other)]);
        let statement = body.semi(matched);
        (body.block(&[statement], None), matched)
    });
}

fn clone_fixture(lint: &'static str, noop: bool) {
    let id = LintId::named(lint);
    for positive in [false, true] {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, std::vec![], &[]);
        fx.lang(LangItem::Sized, sized);
        let clone = fx.tr("Clone", 1, std::vec![], &[]);
        fx.lang(LangItem::Clone, clone);
        fx.use_trait(clone);
        let self_ty = fx.param(0);
        let self_ref = fx.r(Mutbl::Not, self_ty);
        fx.trait_fn(clone, "clone", true, &[self_ref], self_ty);
        let data = fx.strukt("Data", 0, &[]);
        let data = fx.adt(data, &[]);
        let data_ref = fx.r(Mutbl::Not, data);
        let int = fx.u32();
        let ordinary_self = if noop || !positive { data } else { int };
        let actual_self = if noop && positive { data_ref } else { ordinary_self };
        if !noop && !positive {
            let inherent = fx.imp("Data_inherent", 0, data, None, &[], std::vec![]);
            fx.impl_fn(inherent, "clone", true, &[data_ref], data);
        } else {
            fx.imp("Clone_impl", 0, actual_self, Some((clone, &[])), &[], std::vec![]);
        }
        let input = if noop { data_ref } else { actual_self };
        let owner = fx.func("test", 0, &[input], actual_self, std::vec![]);
        fx.finish();
        let mut body = Bb::new();
        let input = body.param("value");
        let input = body.local(input);
        let method = body.method(input, "clone", &[]);
        let view = body.view(owner, method);
        let active = ActiveLintMask::for_body(view.edition, |candidate| {
            Some(if candidate == id { Level::Warn } else { Level::Allow })
        });
        let findings = check(&fx, view, active, None);
        assert_eq!(findings.len(), usize::from(positive), "{lint}: {findings:?}");
        if positive {
            assert_eq!(findings[0].lint, id);
            assert_eq!(findings[0].at, view.expr_range(method));
        }
    }
}

#[test]
fn clone_on_copy() {
    clone_fixture("clippy::clone_on_copy", false);
}

#[test]
fn noop_method_call() {
    clone_fixture("noop_method_call", true);
}

#[test]
fn len_zero() {
    pair("clippy::len_zero", |fx| {
        let str_ = fx.ty(PNode::Str);
        let input = fx.r(Mutbl::Not, str_);
        let usize_ = fx.ty(PNode::Uint(UintTy::Usize));
        let inherent = fx.imp("str", 0, str_, None, &[], std::vec![]);
        fx.impl_fn(inherent, "len", true, &[input], usize_);
        (std::vec![input], fx.ty(PNode::Bool))
    }, |body, positive| {
        let text = body.param("text");
        let text = body.local(text);
        let len = body.method(text, "len", &[]);
        let bound = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), u128::from(!positive));
        let root = body.bin(BinOp::Eq, len, bound);
        (root, root)
    });
}

fn option(fx: &mut Fx) -> PTy {
    let value = fx.u32();
    let (adt, _) = fx.enum_("Option", 0, &[("None", &[]), ("Some", &[value])]);
    fx.lang_def(LangItem::OptionSome, crate::world::Def::Ctor {
        adt, variant: 1, kind: crate::world::CtorKind::Tuple,
    });
    fx.adt(adt, &[])
}

#[test]
fn or_then_unwrap() {
    pair("clippy::or_then_unwrap", |fx| {
        let option = option(fx);
        let value = fx.u32();
        let implementation = fx.imp("option_methods", 0, option, None, &[], std::vec![]);
        fx.impl_fn(implementation, "or", true, &[option, option], option);
        fx.impl_fn(implementation, "unwrap", true, &[option], value);
        (std::vec![option, option], value)
    }, |body, positive| {
        let a = body.param("a");
        let b = body.param("b");
        let a = body.local(a);
        let receiver = if positive {
            let b = body.local(b);
            body.method(a, "or", &[b])
        } else { a };
        let root = body.method(receiver, "unwrap", &[]);
        (root, root)
    });
}

#[test]
fn single_char_pattern() {
    pair_with_text("clippy::single_char_pattern", |fx| {
        let str_ = fx.ty(PNode::Str);
        let text = fx.r(Mutbl::Not, str_);
        let flag = fx.ty(PNode::Bool);
        let implementation = fx.imp("str", 0, str_, None, &[], std::vec![]);
        fx.impl_fn(implementation, "contains", true, &[text, text], flag);
        (std::vec![text], flag)
    }, |body, positive| {
        let text = body.param("text");
        let text = body.local(text);
        let pattern = body.str_();
        let root = body.method(text, "contains", &[pattern]);
        (root, root, std::vec![(pattern, if positive { "\"é\"" } else { "\"ab\"" })])
    });
}

fn iterator_fixture(lint: &'static str, method: &'static str) {
    pair(lint, |fx| {
        let value = fx.u32();
        let slice = fx.ty(PNode::Slice(value));
        let slice_ref = fx.r(Mutbl::Not, slice);
        let iterator = fx.tr("Iterator", 1, std::vec![], &[]);
        fx.use_trait(iterator);
        let self_ty = fx.param(0);
        let option = option(fx);
        let usize_ = fx.ty(PNode::Uint(UintTy::Usize));
        let next = fx.trait_fn(iterator, "next", true, &[self_ty], option);
        fx.lang_def(LangItem::IteratorNext, crate::world::Def::Fn(next));
        fx.trait_fn(iterator, "nth", true, &[self_ty, usize_], option);
        fx.trait_fn(iterator, "count", true, &[self_ty], usize_);
        let iter = fx.strukt("Iter", 0, &[]);
        let iter = fx.adt(iter, &[]);
        fx.imp("iter_iterator", 0, iter, Some((iterator, &[])), &[], std::vec![]);
        let implementation = fx.imp("slice", 0, slice, None, &[], std::vec![]);
        fx.impl_fn(implementation, "iter", true, &[slice_ref], iter);
        (std::vec![slice_ref, iter], if method == "nth" { option } else { usize_ })
    }, |body, positive| {
        let sequence = body.param("sequence");
        let iter = body.param("iter");
        let receiver = if positive {
            let sequence = body.local(sequence);
            body.method(sequence, "iter", &[])
        } else {
            body.local(iter)
        };
        let root = if method == "nth" {
            let index = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), 1);
            body.method(receiver, method, &[index])
        } else {
            body.method(receiver, method, &[])
        };
        (root, root)
    });
}

#[test]
fn iter_nth() {
    iterator_fixture("clippy::iter_nth", "nth");
}

#[test]
fn iter_count() {
    iterator_fixture("clippy::iter_count", "count");
}

fn option_call_fixture(lint: &'static str, method: &'static str, message: bool) {
    pair(lint, |fx| {
        let option = option(fx);
        let value = fx.u32();
        let fallback = if message {
            let str_ = fx.ty(PNode::Str);
            fx.r(Mutbl::Not, str_)
        } else { value };
        fx.func("fallback", 0, &[], fallback, std::vec![]);
        let implementation = fx.imp("option_methods", 0, option, None, &[], std::vec![]);
        fx.impl_fn(implementation, method, true, &[option, fallback], value);
        (std::vec![option], value)
    }, |body, positive| {
        let value = body.param("value");
        let value = body.local(value);
        let fallback = if positive {
            let function = body.path(&["fallback"]);
            body.call(function, &[])
        } else if message {
            body.str_()
        } else {
            body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), 0)
        };
        let root = body.method(value, method, &[fallback]);
        (root, root)
    });
}

#[test]
fn or_fun_call() {
    option_call_fixture("clippy::or_fun_call", "unwrap_or", false);
}

#[test]
fn expect_fun_call() {
    option_call_fixture("clippy::expect_fun_call", "expect", true);
}

#[test]
fn almost_complete_range() {
    for positive in [false, true] {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, std::vec![], &[]);
        fx.lang(LangItem::Sized, sized);
        let char_ = fx.ty(PNode::Char);
        let range = fx.strukt("Range", 0, &[("start", char_), ("end", char_)]);
        fx.lang_def(LangItem::Range, crate::world::Def::Adt(range));
        let range = fx.adt(range, &[]);
        let owner = fx.func("test", 0, &[], range, std::vec![]);
        fx.finish();
        let mut body = Bb::new();
        let start = body.e(Expr::Lit(Lit::Char));
        let end = body.e(Expr::Lit(Lit::Char));
        let root = body.struct_lit(&[], &[("start", start), ("end", end)], None);
        let mut view = body.view(owner, root);
        let paths = range_paths(view, root, LangItem::Range);
        view.paths = &paths;
        let mut ranges = view.expr_ranges.to_vec();
        ranges[start.ix()] = Range { start: 0, end: 3 };
        ranges[end.ix()] = Range { start: 3, end: 6 };
        view.expr_ranges = &ranges;
        let source = if positive { "'a''z'" } else { "'a''y'" };
        assert_finding(&fx, view, root, "clippy::almost_complete_range", positive, Some(source));
    }
}

#[test]
fn option_if_let_else() {
    pair("clippy::option_if_let_else", |fx| {
        let option = option(fx);
        (std::vec![option], fx.unit())
    }, |body, positive| {
        let value = body.param("value");
        let init = body.local(value);
        let binding = if positive { body.bind("inner") } else { body.wild() };
        let pat = body.lang_variant_pat(LangItem::OptionSome, &[binding]);
        let cond = body.e(Expr::Let { pat, init });
        let yes = body.block(&[], None);
        let no = body.block(&[], None);
        let root = body.if_(cond, yes, Some(no));
        (root, root)
    });
}
