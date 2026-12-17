use super::{
    ActiveLintMask, Bb, BinOp, BodyView, Expr, ExprId, Fx, IntSuffix, LangItem, Level, LintId,
    Mutbl, PNode, PTy, UintTy, assert_finding, check, pair, pair_with_text, range_paths,
};
use crate::body::UnOp;
use crate::ids::FnPtrHeader;
use crate::world::{CtorKind, Def};

#[test]
fn while_immutable_condition() {
    let mut fx = Fx::new();
    let flag = fx.ty(PNode::Bool);
    let unit = fx.unit();
    let owner = fx.func("test", 0, &[flag], unit, std::vec![]);
    fx.finish();

    for (mutation, exits, written_loop) in [
        (false, false, false),
        (true, false, false),
        (false, true, false),
        (false, false, true),
    ] {
        let mut body = Bb::new();
        let flag = body.param_mut("flag");
        let cond = body.local(flag);
        let lp = body.e(Expr::Missing);
        let work = if mutation {
            let lhs = body.local(flag);
            let rhs = body.bool();
            let assign = body.e(Expr::Assign { lhs, rhs });
            let stmt = body.semi(assign);
            body.block(&[stmt], None)
        } else if exits {
            let exit = body.break_(lp);
            let stmt = body.semi(exit);
            body.block(&[stmt], None)
        } else {
            body.block(&[], None)
        };
        let exit = body.break_(lp);
        let stmt = body.semi(exit);
        let other = body.block(&[stmt], None);
        let branch = body.if_(cond, work, Some(other));
        let wrapper = body.block(&[], Some(branch));
        body.exprs[lp.ix()] = Expr::Loop { body: wrapper };
        let mut view = body.view(owner, lp);
        let mut stmts = view.stmts.to_vec();
        stmts[stmt.ix()] = crate::body::Stmt::Expr { expr: exit, semi: false };
        view.stmts = &stmts;
        let mut ranges = view.expr_ranges.to_vec();
        if !written_loop {
            for synthetic in [exit, other, branch, wrapper] {
                ranges[synthetic.ix()] = ranges[lp.ix()];
            }
        }
        view.expr_ranges = &ranges;
        assert_finding(&fx, view, cond, "clippy::while_immutable_condition",
            !mutation && !exits && !written_loop, None);
    }
}

fn ref_and_copy_calls(lint: &'static str, call: &'static str, reference: bool) {
    pair_with_text(lint, |fx| {
        let value = fx.u32();
        let generic = fx.param(0);
        let unit = fx.unit();
        fx.func(if call == "std::mem::drop" { "drop" } else { "forget" }, 1, &[generic], unit, std::vec![]);
        (std::vec![value], unit)
    }, |body, positive| {
        let param = body.param("value");
        let value = body.local(param);
        let argument = if positive == reference { body.borrow(Mutbl::Not, value) } else { value };
        let callee = body.path(&[if call == "std::mem::drop" { "drop" } else { "forget" }]);
        let root = body.call(callee, &[argument]);
        (root, root, std::vec![(callee, call)])
    });
}

#[test]
fn dropping_references() { ref_and_copy_calls("dropping_references", "std::mem::drop", true); }
#[test]
fn dropping_copy_types() { ref_and_copy_calls("dropping_copy_types", "std::mem::drop", false); }
#[test]
fn forgetting_references() { ref_and_copy_calls("forgetting_references", "std::mem::forget", true); }
#[test]
fn forgetting_copy_types() { ref_and_copy_calls("forgetting_copy_types", "std::mem::forget", false); }

#[test]
fn function_item_references() {
    pair("function_item_references", |fx| {
        let unit = fx.unit();
        let sig = fx.list(&[unit]);
        let fn_ptr = fx.ty(PNode::FnPtr(sig, FnPtrHeader::RUST));
        fx.func("target", 0, &[], unit, std::vec![]);
        (std::vec![fn_ptr], unit)
    }, |body, positive| {
        let callback = body.param("callback");
        let value = if positive { body.path(&["target"]) } else { body.local(callback) };
        let borrow = body.borrow(Mutbl::Not, value);
        let stmt = body.semi(borrow);
        (body.block(&[stmt], None), borrow)
    });
}

#[test]
fn uninit_vec() {
    pair_with_text("clippy::uninit_vec", |fx| {
        let len = fx.ty(PNode::Uint(UintTy::Usize));
        let key = fx.strukt("Vec", 0, &[]);
        let vec = fx.adt(key, &[]);
        let recv = fx.ty(PNode::Ref(Mutbl::Mut, vec));
        let unit = fx.unit();
        let imp = fx.imp("vector", 0, vec, None, &[], std::vec![]);
        fx.impl_fn(imp, "set_len", true, &[recv, len], unit);
        fx.func("with_capacity", 0, &[len], vec, std::vec![]);
        (std::vec![], unit)
    }, |body, positive| {
        let constructor = body.path(&["with_capacity"]);
        let size = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), 4);
        let receiver = body.call(constructor, &[size]);
        let len = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), if positive { 4 } else { 0 });
        let root = body.method(receiver, "set_len", &[len]);
        (root, root, std::vec![(constructor, "std::vec::Vec::with_capacity"), (len, if positive { "4" } else { "0" })])
    });
}

#[test]
fn unit_return_expecting_ord() {
    pair("clippy::unit_return_expecting_ord", |fx| {
        let item = fx.u32();
        let unit = fx.unit();
        let slice = fx.ty(PNode::Slice(item));
        let recv = fx.ty(PNode::Ref(Mutbl::Mut, slice));
        let callback_param = fx.ty(PNode::Ref(Mutbl::Not, item));
        let k = fx.param(0);
        let sig = fx.list(&[callback_param, k]);
        let callback = fx.ty(PNode::FnPtr(sig, FnPtrHeader::RUST));
        let imp = fx.imp("slice", 0, slice, None, &[], std::vec![]);
        fx.impl_fn_own(imp, "sort_by_key", true, 1, &[recv, callback], unit, std::vec![]);
        (std::vec![recv], unit)
    }, |body, positive| {
        let input = body.param("slice");
        let receiver = body.local(input);
        let arg = body.bind("element");
        let value = if positive { body.tuple(&[]) } else { uint(body, 3) };
        let key = body.closure(&[arg], value);
        let root = body.method(receiver, "sort_by_key", &[key]);
        (root, key)
    });
}

#[test]
fn infinite_iter() {
    pair_with_text("clippy::infinite_iter", |fx| {
        let item = fx.u32();
        let iterator = fx.tr("Iterator", 1, std::vec![], &[]);
        fx.use_trait(iterator);
        let self_ty = fx.param(0);
        let option = option_with_none(fx);
        let next = fx.trait_fn(iterator, "next", true, &[self_ty], option);
        fx.lang_def(LangItem::IteratorNext, Def::Fn(next));
        fx.trait_fn(iterator, "count", true, &[self_ty], item);
        let ty = fx.strukt("Repeat", 0, &[]);
        let iter = fx.adt(ty, &[]);
        fx.imp("iterator", 0, iter, Some((iterator, &[])), &[], std::vec![]);
        fx.func("repeat", 0, &[item], iter, std::vec![]);
        (std::vec![], item)
    }, |body, positive| {
        let repeat = body.path(&["repeat"]);
        let item = uint(body, 0);
        let iter = body.call(repeat, &[item]);
        let root = body.method(iter, "count", &[]);
        (root, root, std::vec![(repeat, if positive { "std::iter::repeat" } else { "repeat" })])
    });
}

fn uint(body: &mut Bb, n: u128) -> ExprId {
    body.int_valued(Some(IntSuffix::Uint(UintTy::U32)), n)
}

#[test]
fn cast_slice_different_sizes() {
    pair("clippy::cast_slice_different_sizes", |fx| {
        let item = fx.u32();
        let slice = fx.ty(PNode::Slice(item));
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, slice));
        (std::vec![ptr], fx.unit())
    }, |body, positive| {
        let p = body.param("p");
        let operand = body.local(p);
        let item = body.ty(PNode::Uint(if positive { UintTy::U8 } else { UintTy::U32 }));
        let slice = body.ty(PNode::Slice(item));
        let ty = body.ty(PNode::Ptr(Mutbl::Not, slice));
        let cast = body.e(Expr::Cast { operand, ty });
        let root = body.semi(cast);
        (body.block(&[root], None), cast)
    });
}

fn comparisons(lint: &'static str, redundant: bool) {
    pair(lint, |fx| {
        let item = fx.u32();
        (std::vec![item], fx.ty(PNode::Bool))
    }, |body, positive| {
        let x = body.param("x");
        let a = body.local(x);
        let n = uint(body, 3);
        let a = body.bin(BinOp::Lt, a, n);
        let b = body.local(x);
        let n = uint(body, if positive { 5 } else { 1 });
        let b = body.bin(if redundant && positive { BinOp::Lt } else { BinOp::Gt }, b, n);
        let root = body.bin(BinOp::And, a, b);
        (root, root)
    });
}

#[test]
fn impossible_comparisons() { comparisons("clippy::impossible_comparisons", false); }

#[test]
fn redundant_comparisons() { comparisons("clippy::redundant_comparisons", true); }

#[test]
fn inverted_saturating_sub() {
    pair("clippy::inverted_saturating_sub", |fx| {
        let item = fx.u32();
        (std::vec![item, item], item)
    }, |body, positive| {
        let a = body.param("a");
        let b = body.param("b");
        let lhs = body.local(a);
        let rhs = body.local(b);
        let cond = body.bin(if positive { BinOp::Lt } else { BinOp::Gt }, lhs, rhs);
        let lhs = body.local(a);
        let rhs = body.local(b);
        let then = body.bin(BinOp::Sub, lhs, rhs);
        let other = uint(body, 0);
        let root = body.if_(cond, then, Some(other));
        (root, root)
    });
}

fn option_with_none(fx: &mut Fx) -> PTy {
    let value = fx.u32();
    let (adt, _) = fx.enum_("Option", 0, &[("None", &[]), ("Some", &[value])]);
    fx.lang_def(LangItem::OptionSome, Def::Ctor { adt, variant: 1, kind: CtorKind::Tuple });
    fx.lang_def(LangItem::OptionNone, Def::Ctor { adt, variant: 0, kind: CtorKind::Unit });
    fx.adt(adt, &[])
}

#[test]
fn iter_next_loop() {
    pair("clippy::iter_next_loop", |fx| {
        let option = option_with_none(fx);
        let unit = fx.unit();
        let next = fx.func("next", 0, &[], option, std::vec![]);
        fx.lang_def(LangItem::IteratorNext, Def::Fn(next));
        fx.func("other", 0, &[], option, std::vec![]);
        let into_iter = fx.func("into_iter", 0, &[option], unit, std::vec![]);
        fx.lang_def(LangItem::IntoIterIntoIter, Def::Fn(into_iter));
        (std::vec![], unit)
    }, |body, positive| {
        let callee = body.path(&[if positive { "next" } else { "other" }]);
        let input = body.call(callee, &[]);
        let into_iter = body.lang(LangItem::IntoIterIntoIter);
        let scrutinee = body.call(into_iter, &[input]);
        let pattern = body.wild();
        let result = body.block(&[], None);
        let root = body.match_(scrutinee, &[(pattern, result)]);
        (root, input)
    });
}

#[test]
fn panicking_unwrap() {
    pair("clippy::panicking_unwrap", |fx| {
        let option = option_with_none(fx);
        let output = fx.u32();
        let imp = fx.imp("option", 0, option, None, &[], std::vec![]);
        fx.impl_fn(imp, "unwrap", true, &[option], output);
        (std::vec![option], output)
    }, |body, positive| {
        let option = body.param("option");
        let receiver = if positive { body.lang(LangItem::OptionNone) } else { body.local(option) };
        let root = body.method(receiver, "unwrap", &[]);
        (root, root)
    });
}

#[test]
fn option_zip_none() {
    pair("clippy::option_zip_none", |fx| {
        let option = option_with_none(fx);
        let imp = fx.imp("option", 0, option, None, &[], std::vec![]);
        fx.impl_fn(imp, "zip", true, &[option, option], option);
        (std::vec![option, option], option)
    }, |body, positive| {
        let a = body.param("a");
        let b = body.param("b");
        let receiver = body.local(a);
        let argument = if positive { body.lang(LangItem::OptionNone) } else { body.local(b) };
        let root = body.method(receiver, "zip", &[argument]);
        (root, root)
    });
}

#[test]
fn const_is_empty() {
    pair("clippy::const_is_empty", |fx| {
        let text = fx.ty(PNode::Str);
        let input = fx.r(Mutbl::Not, text);
        let output = fx.ty(PNode::Bool);
        let imp = fx.imp("str", 0, text, None, &[], std::vec![]);
        fx.impl_fn(imp, "is_empty", true, &[input], output);
        (std::vec![input], output)
    }, |body, positive| {
        let text = body.param("text");
        let receiver = if positive { body.str_() } else { body.local(text) };
        let root = body.method(receiver, "is_empty", &[]);
        (root, root)
    });
}

fn iter_array(lint: &'static str, length: u64) {
    pair(lint, |fx| {
        let item = fx.u32();
        let array = fx.array(item, length);
        let other = fx.array(item, 2);
        let slice = fx.ty(PNode::Slice(item));
        let receiver = fx.r(Mutbl::Not, slice);
        let iter = fx.strukt("Iter", 0, &[]);
        let iter = fx.adt(iter, &[]);
        let imp = fx.imp("slice", 0, slice, None, &[], std::vec![]);
        fx.impl_fn(imp, "iter", true, &[receiver], iter);
        (std::vec![array, other], iter)
    }, |body, positive| {
        let a = body.param("a");
        let b = body.param("b");
        let receiver = body.local(if positive { a } else { b });
        let root = body.method(receiver, "iter", &[]);
        (root, root)
    });
}

#[test]
fn iter_on_empty_collections() { iter_array("clippy::iter_on_empty_collections", 0); }

#[test]
fn iter_on_single_items() { iter_array("clippy::iter_on_single_items", 1); }

#[test]
fn as_ptr_cast_mut() {
    pair("clippy::as_ptr_cast_mut", |fx| {
        let item = fx.u32();
        let slice = fx.ty(PNode::Slice(item));
        let input = fx.r(Mutbl::Not, slice);
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, item));
        let output = fx.ty(PNode::Ptr(Mutbl::Mut, item));
        let imp = fx.imp("slice", 0, slice, None, &[], std::vec![]);
        fx.impl_fn(imp, "as_ptr", true, &[input], ptr);
        (std::vec![input, ptr], output)
    }, |body, positive| {
        let slice = body.param("slice");
        let p = body.param("p");
        let operand = if positive {
            let receiver = body.local(slice);
            body.method(receiver, "as_ptr", &[])
        } else { body.local(p) };
        let item = body.ty(PNode::Uint(UintTy::U32));
        let ty = body.ty(PNode::Ptr(Mutbl::Mut, item));
        let root = body.e(Expr::Cast { operand, ty });
        (root, root)
    });
}

#[test]
fn zst_offset() {
    pair("clippy::zst_offset", |fx| {
        let unit = fx.unit();
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, unit));
        let item = fx.u32();
        let other = fx.ty(PNode::Ptr(Mutbl::Not, item));
        let param = fx.param(0);
        let pointer_self = fx.ty(PNode::Ptr(Mutbl::Not, param));
        let imp = fx.imp("pointer", 1, pointer_self, None, &[], std::vec![]);
        let param = fx.param(0);
        let self_ty = fx.ty(PNode::Ptr(Mutbl::Not, param));
        let count = fx.usize();
        fx.impl_fn(imp, "wrapping_add", true, &[self_ty, count], self_ty);
        (std::vec![ptr, other], fx.unit())
    }, |body, positive| {
        let a = body.param("a");
        let b = body.param("b");
        let receiver = body.local(if positive { a } else { b });
        let n = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), 1);
        let call = body.method(receiver, "wrapping_add", &[n]);
        let stmt = body.semi(call);
        (body.block(&[stmt], None), call)
    });
}

#[test]
fn search_is_some() {
    pair("clippy::search_is_some", |fx| {
        let option = option_with_none(fx);
        let flag = fx.ty(PNode::Bool);
        let imp = fx.imp("option", 0, option, None, &[], std::vec![]);
        fx.impl_fn(imp, "is_some", true, &[option], flag);
        let text = fx.ty(PNode::Str);
        let input = fx.r(Mutbl::Not, text);
        let imp = fx.imp("str", 0, text, None, &[], std::vec![]);
        fx.impl_fn(imp, "find", true, &[input, input], option);
        (std::vec![input, option], flag)
    }, |body, positive| {
        let text = body.param("text");
        let option = body.param("option");
        let receiver = if positive {
            let text = body.local(text);
            let pattern = body.str_();
            body.method(text, "find", &[pattern])
        } else { body.local(option) };
        let root = body.method(receiver, "is_some", &[]);
        (root, root)
    });
}

#[test]
fn unnecessary_struct_initialization() {
    pair("clippy::unnecessary_struct_initialization", |fx| {
        let item = fx.u32();
        let s = fx.strukt("S", 0, &[("item", item)]);
        let s = fx.adt(s, &[]);
        (std::vec![s], s)
    }, |body, positive| {
        let original = body.param("original");
        let original = body.local(original);
        let fields = if positive { std::vec![] } else { std::vec![("item", uint(body, 1))] };
        let root = body.struct_lit(&["S"], &fields, Some(original));
        (root, root)
    });
}

#[test]
fn zero_repeat_side_effects() {
    pair("clippy::zero_repeat_side_effects", |fx| {
        let item = fx.u32();
        let make = fx.func("make", 0, &[], item, std::vec![]);
        fx.set_non_const_fn(make);
        (std::vec![], fx.unit())
    }, |body, positive| {
        let callee = body.path(&["make"]);
        let elem = body.call(callee, &[]);
        let array = body.repeat(elem, if positive { 0 } else { 1 });
        let stmt = body.semi(array);
        (body.block(&[stmt], None), array)
    });
}

#[test]
fn unconditional_panic() {
    pair("unconditional_panic", |fx| (std::vec![fx.u32()], fx.u32()), |body, positive| {
        let x = body.param("x");
        let lhs = body.local(x);
        let rhs = uint(body, u128::from(!positive));
        let root = body.bin(BinOp::Div, lhs, rhs);
        (root, root)
    });
}

#[test]
fn trivial_numeric_casts() {
    pair("trivial_numeric_casts", |fx| (std::vec![fx.u32()], fx.unit()), |body, positive| {
        let x = body.param("x");
        let operand = body.local(x);
        let ty = body.ty(PNode::Uint(if positive { UintTy::U32 } else { UintTy::U64 }));
        let cast = body.e(Expr::Cast { operand, ty });
        let stmt = body.semi(cast);
        (body.block(&[stmt], None), cast)
    });
}

#[test]
fn trivial_casts() {
    pair("trivial_casts", |fx| {
        let item = fx.u32();
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, item));
        (std::vec![ptr], fx.unit())
    }, |body, positive| {
        let x = body.param("x");
        let operand = body.local(x);
        let item = body.ty(PNode::Uint(if positive { UintTy::U32 } else { UintTy::U8 }));
        let ty = body.ty(PNode::Ptr(Mutbl::Not, item));
        let cast = body.e(Expr::Cast { operand, ty });
        let stmt = body.semi(cast);
        (body.block(&[stmt], None), cast)
    });
}

#[test]
fn unused_results() {
    pair("unused_results", |fx| {
        let item = fx.u32();
        fx.func("get", 0, &[], item, std::vec![]);
        (std::vec![], item)
    }, |body, positive| {
        let callee = body.path(&["get"]);
        let call = body.call(callee, &[]);
        let root = if positive {
            let stmt = body.semi(call);
            let tail = uint(body, 1);
            body.block(&[stmt], Some(tail))
        } else { call };
        (root, call)
    });
}

#[test]
fn redundant_locals() {
    for positive in [false, true] {
        let mut fx = Fx::new();
        let item = fx.u32();
        let unit = fx.unit();
        let owner = fx.func("test", 0, &[item], unit, std::vec![]);
        fx.finish();
        let mut body = Bb::new();
        let old = body.param("value");
        let init = body.local(old);
        let new = body.bind(if positive { "value" } else { "other" });
        let stmt = body.let_(new, None, init);
        let root = body.block(&[stmt], None);
        let view = body.view(owner, root);
        let id = LintId::named("clippy::redundant_locals");
        for enabled in [false, true] {
            let active = ActiveLintMask::for_body(view.edition, |candidate| {
                Some(if enabled && candidate == id { Level::Warn } else { Level::Allow })
            });
            let findings = check(&fx, view, active, None);
            assert_eq!(findings.len(), usize::from(positive && enabled), "{findings:?}");
            if positive && enabled {
                assert_eq!(findings[0].lint, id);
                assert_eq!(findings[0].at, view.pat_range(new));
            }
        }
    }
}

#[test]
fn single_range_in_vec_init() {
    for positive in [false, true] {
        let (mut fx, _) = crate::fixture::loops();
        let unit = fx.unit();
        let owner = fx.func("test", 0, &[], unit, std::vec![]);
        fx.finish();
        let mut body = Bb::new();
        let start = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), 0);
        let end = body.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), 3);
        let range = body.struct_lit(&[], &[("start", start), ("end", end)], None);
        let (root, array) = if positive {
            let array = body.array(&[range]);
            let stmt = body.semi(array);
            (body.block(&[stmt], None), array)
        } else {
            let binding = body.bind("range");
            let init = body.let_(binding, None, range);
            let local = body.local(binding);
            let array = body.array(&[local]);
            let stmt = body.semi(array);
            (body.block(&[init, stmt], None), array)
        };
        let view = body.view(owner, root);
        let paths = range_paths(view, range, LangItem::Range);
        let view = BodyView { paths: &paths, ..view };
        assert_finding(&fx, view, array, "clippy::single_range_in_vec_init", positive, None);
    }
}

#[test]
fn manual_contains() {
    pair("clippy::manual_contains", |fx| {
        let item = fx.u32();
        let slice = fx.ty(PNode::Slice(item));
        let input = fx.r(Mutbl::Not, slice);
        let item_ref = fx.r(Mutbl::Not, item);
        let flag = fx.ty(PNode::Bool);
        let signature = fx.list(&[item_ref, flag]);
        let predicate = fx.ty(PNode::FnPtr(signature, FnPtrHeader::RUST));
        let iterator = fx.tr("Iterator", 1, std::vec![], &[]);
        fx.use_trait(iterator);
        let self_ty = fx.param(0);
        let option = option_with_none(fx);
        let next = fx.trait_fn(iterator, "next", true, &[self_ty], option);
        fx.lang_def(LangItem::IteratorNext, Def::Fn(next));
        fx.trait_fn(iterator, "any", true, &[self_ty, predicate], flag);
        let iter = fx.strukt("Iter", 0, &[]);
        let iter = fx.adt(iter, &[]);
        fx.imp("iterator", 0, iter, Some((iterator, &[])), &[], std::vec![]);
        let imp = fx.imp("slice", 0, slice, None, &[], std::vec![]);
        fx.impl_fn(imp, "iter", true, &[input], iter);
        (std::vec![input], flag)
    }, |body, positive| {
        let slice = body.param("slice");
        let receiver = body.local(slice);
        let receiver = body.method(receiver, "iter", &[]);
        let param = body.bind("element");
        let local = body.local(param);
        let lhs = body.e(Expr::Unary { op: UnOp::Deref, operand: local });
        let rhs = uint(body, 1);
        let comparison = body.bin(if positive { BinOp::Eq } else { BinOp::Ne }, lhs, rhs);
        let closure = body.closure(&[param], comparison);
        let root = body.method(receiver, "any", &[closure]);
        (root, root)
    });
}
