use blaze_ty::effect_ty::{EffectRow, EffectSet};

use crate::fixture::{Bb, Fx, loops};
use crate::{
    BinOp, BlazeEdition, BodyView, CheckError, CtorKind, Def, DiagCode, Expr, ExprId, InferCtx, IntSuffix,
    LangItem, LoopCost, Malformed, Mutbl, Name, Needs, Node, Outcome, PNode, UintTy, UnOp, check,
};

/// Exercise the whole effect pass, including bodies with no call sites.
fn assert_row(fx: &Fx, body: BodyView<'_>, violation: Option<ExprId>) -> Result<(), CheckError> {
    assert_rows(fx, body, violation.as_slice())
}

fn assert_rows(fx: &Fx, mut body: BodyView<'_>, violations: &[ExprId]) -> Result<(), CheckError> {
    body.blaze_edition = Some(BlazeEdition::Blaze2026_11);
    let alloc = blaze_own::testing::heap().alloc();
    let mut types = InferCtx::analysis_in(alloc);
    let Outcome::Done(checked) = check(&body, fx, &mut types, &Needs::new_in(alloc), alloc)? else {
        return Err(CheckError::Malformed(Malformed::HoleInAnswer));
    };
    assert_eq!(checked.diags.len(), violations.len(), "{:?}", checked.diags);
    for &site in violations {
        let diag = checked.diags.iter().find(|d| d.node == Some(Node::Expr(site)))
            .ok_or(CheckError::Malformed(Malformed::Expr(site)))?;
        assert_eq!(diag.code, DiagCode::EffectRowViolation);
        assert_eq!(diag.name, Some(Name::of("diverge")));
    }
    Ok(())
}

#[test]
fn loop_without_a_back_edge_is_pure() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let unit = fx.unit();
    let owner = fx.func("once", 0, &[], unit, [].into());
    fx.set_effect_row(owner, EffectRow::concrete(EffectSet::PURE));
    fx.finish();
    for returns in [false, true] {
        let mut b = Bb::new();
        let exit = if returns { b.ret(None) } else { b.break_(ExprId(0)) };
        let stmt = b.semi(exit);
        let body = b.block(&[stmt], None);
        let lp = b.loop_(body);
        if !returns { b.patch_break_target(exit, lp) }
        assert_row(&fx, b.view(owner, lp), None)?;
    }
    for (repeats, with_else) in [(false, true), (false, false), (true, false)] {
        let mut b = Bb::new();
        let lp = b.e(Expr::Missing);
        let cond = b.bool();
        let yes = if repeats { b.e(Expr::Continue { target: lp }) } else { b.ret(None) };
        let no = b.break_(lp);
        let branch = b.if_(cond, yes, with_else.then_some(no));
        let body = if with_else {
            b.block(&[], Some(branch))
        } else {
            let guard = b.semi(branch);
            let exit = b.semi(no);
            b.block(&[guard, exit], None)
        };
        *b.exprs.get_mut(lp.ix()).ok_or(CheckError::Malformed(Malformed::Expr(lp)))? = Expr::Loop { body };
        assert_row(&fx, b.view(owner, lp), repeats.then_some(lp))?;
    }
    Ok(())
}

#[test]
fn indices_and_cost_marks_alone_do_not_prove_progress() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let item = fx.u32();
    let array = fx.array(item, 4);
    let unit = fx.unit();
    let owner = fx.func("walk", 0, &[array], unit, [].into());
    fx.finish();
    let mut b = Bb::new();
    let col = b.param("col");
    let index = b.bind("i");
    let init = b.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), 0);
    let binding = b.let_(index, None, init);
    let empty = b.block(&[], None);
    let lp = b.loop_(empty);
    let root = b.block(&[binding], Some(lp));
    assert_row(&fx, b.view(owner, root), Some(lp))?;
    b.mark_for_indices(lp, index, col);
    assert_row(&fx, b.view(owner, root), Some(lp))?;
    let mut b = Bb::new();
    b.param("col");
    let empty = b.block(&[], None);
    let bounded = b.loop_with_cost(empty, LoopCost::Bounded);
    assert_row(&fx, b.view(owner, bounded), Some(bounded))
}

#[test]
fn finite_for_requires_a_canonical_source_and_unmodified_iterator() -> Result<(), CheckError> {
    // loops registers the IntoIterator and Iterator methods and both Option constructors.
    let (mut fx, core) = loops();
    let range = fx.key_of("Range");
    fx.lang(LangItem::Range, range);
    let iterator = fx.key_of("Iterator");
    let index = fx.usize();
    let inclusive = fx.strukt("RangeInclusive", 1, &[]);
    let inclusive_ty = fx.adt(inclusive, &[index]);
    let constructor = fx.imp("impl RangeInclusive<usize>", 0, inclusive_ty, None, &[], [].into());
    let new = fx.impl_fn(constructor, "new", false, &[index, index], inclusive_ty);
    fx.set_param_names(new, &[Some(Name::of("lo")), Some(Name::of("hi"))]);
    fx.lang_def(LangItem::RangeInclusiveNew, Def::Fn(new));
    fx.imp("impl Iterator for RangeInclusive<usize>", 0, inclusive_ty, Some((iterator, &[])), &[("Item", index)], [].into());

    // The user Range has the same name and fields but next always returns Some(0).
    let fake = fx.strukt("Range", 0, &[("start", index), ("end", index)]);
    fx.use_path("UserRange", Def::Adt(fake));
    let fake_ty = fx.adt(fake, &[]);
    let implementation = fx.imp("impl Iterator for user::Range", 0, fake_ty, Some((iterator, &[])), &[("Item", index)], [].into());
    let receiver = fx.r(Mutbl::Mut, fake_ty);
    let output = fx.adt(core.option, &[index]);
    let next = fx.impl_fn(implementation, "next", true, &[receiver], output);
    let item = fx.u32();
    let slice = fx.ty(PNode::Slice(item));
    let reference = fx.r(Mutbl::Not, slice);
    let extension = fx.tr("Extension", 1, [].into(), &[]);
    let self_ty = fx.param(0);
    fx.trait_fn(extension, "iter", true, &[self_ty], fake_ty);
    fx.imp("impl Extension for &[u32]", 0, reference, Some((extension, &[])), &[], [].into());
    fx.use_trait(extension);
    let range_ty = fx.adt(range, &[index]);
    let range_mut = fx.r(Mutbl::Mut, range_ty);
    fx.func("next", 0, &[range_mut], output, [].into());
    let unit = fx.unit();
    let owner = fx.func("walk", 0, &[reference], unit, [].into());
    let row = fx.strukt("Row", 0, &[("value", item)]);
    let row_ty = fx.adt(row, &[]);
    let soa = fx.strukt("Soa", 1, &[]);
    fx.lang(LangItem::Soa, soa);
    let rows = fx.adt(soa, &[row_ty]);
    let walk_indices = fx.func("walk_indices", 0, &[rows], unit, [].into());
    fx.finish();
    let mut b = Bb::new();
    b.param("self");
    let some = b.lang(LangItem::OptionSome);
    let zero = b.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), 0);
    let always_some = b.call(some, &[zero]);
    assert_row(&fx, b.view(next, always_some), None)?;

    enum Source { Range, Inclusive, Fake, Slice, Indices, Reset, Extension, FakeNext }
    for kind in [
        Source::Range, Source::Inclusive, Source::Fake, Source::Slice, Source::Indices,
        Source::Reset, Source::Extension, Source::FakeNext,
    ] {
        let mut b = Bb::new();
        let xs = b.param("xs");
        let range = matches!(kind, Source::Range | Source::Inclusive | Source::Fake | Source::FakeNext);
        let source = if range {
            let suffix = Some(IntSuffix::Uint(UintTy::Usize));
            let start = b.int_valued(suffix, 0);
            let end = b.int_valued(suffix, 4);
            if matches!(kind, Source::Inclusive) {
                let new = b.lang(LangItem::RangeInclusiveNew);
                b.call(new, &[start, end])
            } else {
                let name = if matches!(kind, Source::Fake) { "UserRange" } else { "Range" };
                b.struct_lit(&[name], &[("start", start), ("end", end)], None)
            }
        } else if matches!(kind, Source::Indices) {
            let local = b.local(xs);
            b.method(local, "indices", &[])
        } else if matches!(kind, Source::Extension) {
            let local = b.local(xs);
            b.method(local, "iter", &[])
        } else {
            b.local(xs)
        };
        let into = b.lang(LangItem::IntoIterIntoIter);
        let init = b.call(into, &[source]);
        let iter = b.bind_mut("iter");
        let local = b.local(iter);
        let borrow = b.borrow(Mutbl::Mut, local);
        let next = if matches!(kind, Source::FakeNext) {
            b.path(&["next"])
        } else {
            b.lang(LangItem::IteratorNext)
        };
        let step = b.call(next, &[borrow]);
        let none = b.path_pat(&["Option", "None"]);
        let done = b.break_(ExprId(0));
        let item = b.bind("value");
        let some = b.lang_variant_pat(LangItem::OptionSome, &[item]);
        let work = if matches!(kind, Source::Reset) {
            let place = b.local(iter);
            let into = b.lang(LangItem::IntoIterIntoIter);
            let input = b.local(xs);
            let fresh = b.call(into, &[input]);
            b.assign_expr(place, fresh)
        } else {
            b.block(&[], None)
        };
        let dispatch = b.match_(step, &[(none, done), (some, work)]);
        let stmt = b.semi(dispatch);
        let body = b.block(&[stmt], None);
        let lp = b.loop_(body);
        b.patch_break_target(done, lp);
        let root = if range {
            let binding = b.let_(iter, None, init);
            b.block(&[binding], Some(lp))
        } else {
            // ZIR extends the temporary's lifetime with an outer match.
            b.match_(init, &[(iter, lp)])
        };
        if matches!(kind, Source::Indices) {
            assert_row(&fx, b.view(walk_indices, root), None)?;
            b.mark_for_indices(lp, item, xs);
            assert_row(&fx, b.view(walk_indices, root), None)?;
            continue;
        }
        let unbounded = matches!(kind, Source::Fake | Source::Reset | Source::Extension | Source::FakeNext);
        assert_row(&fx, b.view(owner, root), unbounded.then_some(lp))?;
    }
    Ok(())
}

#[test]
fn increasing_counter_requires_progress_on_every_back_edge() -> Result<(), CheckError> {
    for allow_diverge in [false, true] {
        let mut fx = Fx::new();
        let uint = fx.u32();
        let unit = fx.unit();
        let owner = fx.func("walk", 0, &[uint, uint], unit, [].into());
        let allowed = if allow_diverge { EffectSet::PANIC.union(EffectSet::DIVERGE) } else { EffectSet::PANIC };
        fx.set_effect_row(owner, EffectRow::concrete(allowed));
        fx.finish();
        for (step, skip, terminates) in [
            (Some(BinOp::Add), false, true),
            (None, false, false),
            (Some(BinOp::Sub), false, false),
            (Some(BinOp::Add), true, false),
        ] {
            let mut b = Bb::new();
            let i = b.param_mut("i");
            let len = b.param("len");
            let lp = b.e(Expr::Missing);
            let lhs = b.local(i);
            let rhs = b.local(len);
            let cond = b.bin(BinOp::Lt, lhs, rhs);
            let work = if let Some(op) = step {
                let lhs = b.local(i);
                let rhs = b.int_valued(None, 1);
                let assign = b.e(Expr::AssignOp { op, lhs, rhs });
                let update = b.semi(assign);
                if skip {
                    let flag = b.bool();
                    let jump = b.e(Expr::Continue { target: lp });
                    let conditional = b.if_(flag, jump, None);
                    let guard = b.semi(conditional);
                    b.block(&[guard, update], None)
                } else {
                    b.block(&[update], None)
                }
            } else {
                b.block(&[], None)
            };
            let exit = b.break_(lp);
            let brk = b.semi(exit);
            let other = b.block(&[brk], None);
            let branch = b.if_(cond, work, Some(other));
            let body = b.block(&[], Some(branch));
            *b.exprs.get_mut(lp.ix()).ok_or(CheckError::Malformed(Malformed::Expr(lp)))? = Expr::Loop { body };
            assert_row(&fx, b.view(owner, lp), (!terminates && !allow_diverge).then_some(lp))?;
        }
    }
    Ok(())
}

#[test]
fn only_a_nonempty_split_prefix_proves_progress() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let item = fx.u32();
    let slice = fx.ty(PNode::Slice(item));
    let reference = fx.r(Mutbl::Not, slice);
    let pair = fx.tuple(&[reference, reference]);
    let size = fx.usize();
    let unit = fx.unit();
    let imp = fx.imp("impl [u32]", 0, slice, None, &[], [].into());
    fx.impl_fn(imp, "len", true, &[reference], size);
    fx.impl_fn(imp, "split_at", true, &[reference, size], pair);
    let owner = fx.func("consume", 0, &[reference], unit, [].into());
    fx.finish();
    for k in [0, 1] {
        let mut b = Bb::new();
        let rem = b.param_mut("rem");
        let receiver = b.local(rem);
        let len = b.method(receiver, "len", &[]);
        let zero = b.int_valued(None, 0);
        let cond = b.bin(BinOp::Gt, len, zero);
        let place = b.local(rem);
        let receiver = b.local(rem);
        let start = b.int_valued(None, k);
        let base = b.method(receiver, "split_at", &[start]);
        let suffix = b.e(Expr::TupleField { base, index: 1 });
        let update = b.assign_expr(place, suffix);
        let exit = b.break_(ExprId(0));
        let branch = b.if_(cond, update, Some(exit));
        let lp = b.loop_(branch);
        b.patch_break_target(exit, lp);
        assert_row(&fx, b.view(owner, lp), (k == 0).then_some(lp))?;
    }
    Ok(())
}

#[test]
fn split_first_requires_inherent_methods_and_the_option_constructor() -> Result<(), CheckError> {
    enum Case { Canonical, MutableLen, TraitSplit, FakeSome }
    for case in [Case::Canonical, Case::MutableLen, Case::TraitSplit, Case::FakeSome] {
        let mut fx = Fx::new();
        let item = fx.u32();
        let slice = fx.ty(PNode::Slice(item));
        let reference = fx.r(Mutbl::Not, slice);
        let head = fx.r(Mutbl::Not, item);
        let pair = fx.tuple(&[head, reference]);
        let param = fx.param(0);
        let (option, _) = fx.enum_("Option", 1, &[("None", &[]), ("Some", &[param])]);
        fx.lang_def(LangItem::OptionSome, Def::Ctor { adt: option, variant: 1, kind: CtorKind::Tuple });
        // Keep the same payload and variant index so only constructor identity differs.
        let (enum_name, result) = if matches!(case, Case::FakeSome) {
            let (fake, _) = fx.enum_("Fake", 1, &[("None", &[]), ("Some", &[param])]);
            ("Fake", fx.adt(fake, &[pair]))
        } else {
            ("Option", fx.adt(option, &[pair]))
        };
        let size = fx.usize();
        let imp = fx.imp("impl [u32]", 0, slice, None, &[], [].into());
        if matches!(case, Case::MutableLen) {
            // A mutable borrow of the cursor can reset it on every guard evaluation.
            let tr = fx.tr("Reset", 1, [].into(), &[]);
            let receiver = fx.r(Mutbl::Mut, param);
            fx.trait_fn(tr, "len", true, &[receiver], size);
            fx.imp("impl Reset for &[u32]", 0, reference, Some((tr, &[])), &[], [].into());
            fx.use_trait(tr);
        } else {
            fx.impl_fn(imp, "len", true, &[reference], size);
        }
        if matches!(case, Case::TraitSplit) {
            // Even a shared receiver can return the whole input as its tail.
            let tr = fx.tr("Repeat", 1, [].into(), &[]);
            let receiver = fx.r(Mutbl::Not, param);
            fx.trait_fn(tr, "split_first", true, &[receiver], result);
            fx.imp("impl Repeat for [u32]", 0, slice, Some((tr, &[])), &[], [].into());
            fx.use_trait(tr);
        } else {
            fx.impl_fn(imp, "split_first", true, &[reference], result);
        }
        let unit = fx.unit();
        let owner = fx.func("consume", 0, &[reference], unit, [].into());
        fx.finish();

        let mut b = Bb::new();
        let rem = b.param_mut("rem");
        let receiver = b.local(rem);
        let len = b.method(receiver, "len", &[]);
        let zero = b.int_valued(None, 0);
        let cond = b.bin(BinOp::Gt, len, zero);
        let receiver = b.local(rem);
        let split = b.method(receiver, "split_first", &[]);
        let ignored = b.wild();
        let rest = b.bind("rest");
        let pair = b.tuple_pat(&[ignored, rest]);
        let some = b.variant_pat(&[enum_name, "Some"], &[pair]);
        let failed = b.break_(ExprId(0));
        let binding = b.let_else(some, None, split, failed);
        let place = b.local(rem);
        let tail = b.local(rest);
        let update = b.assign_expr(place, tail);
        let work = b.block(&[binding], Some(update));
        let exit = b.break_(ExprId(0));
        let branch = b.if_(cond, work, Some(exit));
        let lp = b.loop_(branch);
        b.patch_break_target(failed, lp);
        b.patch_break_target(exit, lp);
        assert_row(&fx, b.view(owner, lp), (!matches!(case, Case::Canonical)).then_some(lp))?;
    }
    Ok(())
}

#[test]
fn pattern_borrow_can_reset_the_counter_before_a_wrapping_step() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let uint = fx.u32();
    let unit = fx.unit();
    let reference = fx.r(Mutbl::Mut, uint);
    let imp = fx.imp("Unsigned", 0, uint, None, &[], [].into());
    fx.impl_fn(imp, "wrapping_add", true, &[uint, uint], uint);
    fx.func("reset", 0, &[reference], unit, [].into());
    let owner = fx.func("walk", 0, &[uint, uint], unit, [].into());
    fx.finish();
    for aliases_counter in [true, false] {
        let mut b = Bb::new();
        let i = b.param_mut("i");
        let other = b.param_mut("other");
        let lhs = b.local(i);
        let two = b.int_valued(None, 2);
        let cond = b.bin(BinOp::Lt, lhs, two);
        let scrutinee = b.local(if aliases_counter { i } else { other });
        let x = b.bind_ref("x", Mutbl::Mut);
        let reset = b.path(&["reset"]);
        let arg = b.local(x);
        let call = b.call(reset, &[arg]);
        let matched = b.match_(scrutinee, &[(x, call)]);
        let first = b.semi(matched);
        let place = b.local(i);
        let receiver = b.local(i);
        let one = b.int_valued(None, 1);
        let step = b.method(receiver, "wrapping_add", &[one]);
        let update = b.assign_expr(place, step);
        let second = b.semi(update);
        let work = b.block(&[first, second], None);
        let exit = b.break_(ExprId(0));
        let branch = b.if_(cond, work, Some(exit));
        let lp = b.loop_(branch);
        b.patch_break_target(exit, lp);
        assert_row(&fx, b.view(owner, lp), aliases_counter.then_some(lp))?;
    }
    Ok(())
}

#[test]
fn guarded_wrapping_decrement_is_pure() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let uint = fx.u32();
    let unit = fx.unit();
    let imp = fx.imp("Unsigned", 0, uint, None, &[], [].into());
    fx.impl_fn(imp, "wrapping_sub", true, &[uint, uint], uint);
    let owner = fx.func("countdown", 0, &[uint], unit, [].into());
    fx.finish();
    let mut b = Bb::new();
    let n = b.param_mut("n");
    let lhs = b.local(n);
    let zero = b.int_valued(None, 0);
    let cond = b.bin(BinOp::Ne, lhs, zero);
    let place = b.local(n);
    let receiver = b.local(n);
    let one = b.int_valued(None, 1);
    let smaller = b.method(receiver, "wrapping_sub", &[one]);
    let assign = b.assign_expr(place, smaller);
    let exit = b.break_(ExprId(0));
    let branch = b.if_(cond, assign, Some(exit));
    let lp = b.loop_(branch);
    b.patch_break_target(exit, lp);
    assert_row(&fx, b.view(owner, lp), None)
}

fn check_counter_borrows(mutbl: Mutbl) -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let uint = fx.u32();
    let unit = fx.unit();
    let imp = fx.imp("Unsigned", 0, uint, None, &[], [].into());
    fx.impl_fn(imp, "wrapping_sub", true, &[uint, uint], uint);
    let owner = fx.func("countdown", 0, &[uint], unit, [].into());
    fx.finish();
    for raw in [false, true] {
        let mut b = Bb::new();
        let i = b.param_mut("i");
        let lhs = b.local(i);
        let zero = b.int_valued(None, 0);
        let cond = b.bin(BinOp::Ne, lhs, zero);
        let binding = b.bind("_r");
        let operand = b.local(i);
        let borrow = if raw { b.e(Expr::RawRef { mutbl, operand }) } else { b.borrow(mutbl, operand) };
        let read = b.let_(binding, None, borrow);
        let place = b.local(i);
        let receiver = b.local(i);
        let one = b.int_valued(None, 1);
        let smaller = b.method(receiver, "wrapping_sub", &[one]);
        let assign = b.assign_expr(place, smaller);
        let work = b.block(&[read], Some(assign));
        let exit = b.break_(ExprId(0));
        let branch = b.if_(cond, work, Some(exit));
        let lp = b.loop_(branch);
        b.patch_break_target(exit, lp);
        assert_row(&fx, b.view(owner, lp), (raw || mutbl == Mutbl::Mut).then_some(lp))?;
    }
    Ok(())
}

#[test]
fn shared_counter_borrow_preserves_progress_but_raw_const_does_not() -> Result<(), CheckError> {
    check_counter_borrows(Mutbl::Not)
}

#[test]
fn mutable_counter_borrows_invalidate_progress() -> Result<(), CheckError> {
    check_counter_borrows(Mutbl::Mut)
}

#[test]
fn recursion_decreases_only_on_a_strict_split_tail() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let item = fx.u32();
    let slice = fx.ty(PNode::Slice(item));
    let reference = fx.r(Mutbl::Not, slice);
    let pair = fx.tuple(&[reference, reference]);
    let size = fx.usize();
    let flag = fx.ty(PNode::Bool);
    let unit = fx.unit();
    let imp = fx.imp("impl [u32]", 0, slice, None, &[], [].into());
    fx.impl_fn(imp, "is_empty", true, &[reference], flag);
    fx.impl_fn(imp, "split_at", true, &[reference, size], pair);
    let owner = fx.func("walk", 0, &[reference], unit, [].into());
    fx.finish();
    for (k, index) in [(1, 1), (0, 1), (1, 0)] {
        let mut b = Bb::new();
        let s = b.param("s");
        let receiver = b.local(s);
        let operand = b.method(receiver, "is_empty", &[]);
        let cond = b.e(Expr::Unary { op: UnOp::Not, operand });
        let callee = b.path(&["walk"]);
        let receiver = b.local(s);
        let start = b.int_valued(None, k);
        let base = b.method(receiver, "split_at", &[start]);
        let arg = b.e(Expr::TupleField { base, index });
        let call = b.call(callee, &[arg]);
        let root = b.if_(cond, call, None);
        assert_row(&fx, b.view(owner, root), (k == 0 || index == 0).then_some(call))?;
    }
    Ok(())
}

#[test]
fn unbounded_loops_and_recursion_require_diverge() -> Result<(), CheckError> {
    for allowed in [EffectSet::PURE, EffectSet::DIVERGE] {
        let mut fx = Fx::new();
        let unit = fx.unit();
        let owner = fx.func("spin", 0, &[], unit, [].into());
        let flag = fx.ty(PNode::Bool);
        let wait = fx.func("wait", 0, &[flag], unit, [].into());
        fx.set_effect_row(owner, EffectRow::concrete(allowed));
        fx.set_effect_row(wait, EffectRow::concrete(allowed));
        fx.finish();
        let mut b = Bb::new();
        let empty = b.block(&[], None);
        let lp = b.loop_(empty);
        assert_row(&fx, b.view(owner, lp), (allowed == EffectSet::PURE).then_some(lp))?;
        let measure = [b.int_valued(None, 0)];
        let mut view = b.view(owner, lp);
        view.decreases = &measure;
        assert_row(&fx, view, (allowed == EffectSet::PURE).then_some(lp))?;
        let mut b = Bb::new();
        let callee = b.path(&["spin"]);
        let call = b.call(callee, &[]);
        assert_row(&fx, b.view(owner, call), (allowed == EffectSet::PURE).then_some(call))?;
        let measure = [b.int_valued(None, 0)];
        let mut view = b.view(owner, call);
        view.decreases = &measure;
        assert_row(&fx, view, (allowed == EffectSet::PURE).then_some(call))?;
        let mut b = Bb::new();
        let flag = b.param("flag");
        let cond = b.local(flag);
        let work = b.block(&[], None);
        let exit = b.break_(ExprId(0));
        let branch = b.if_(cond, work, Some(exit));
        let lp = b.loop_(branch);
        b.patch_break_target(exit, lp);
        assert_row(&fx, b.view(wait, lp), (allowed == EffectSet::PURE).then_some(lp))?;
        let closure = b.closure(&[], lp);
        let cb = b.bind("cb");
        let binding = b.let_(cb, None, closure);
        let latent = b.block(&[binding], None);
        assert_row(&fx, b.view(wait, latent), None)?;
        let callee = b.local(cb);
        let call = b.call(callee, &[]);
        let invoked = b.block(&[binding], Some(call));
        assert_row(&fx, b.view(wait, invoked), (allowed == EffectSet::PURE).then_some(call))?;
        let measure = [b.int_valued(None, 0)];
        let mut view = b.view(wait, invoked);
        view.decreases = &measure;
        assert_row(&fx, view, (allowed == EffectSet::PURE).then_some(call))?;
    }
    Ok(())
}

#[test]
fn explicit_measure_requires_actual_descent() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let uint = fx.u32();
    let unit = fx.unit();
    let owner = fx.func("visit", 0, &[uint], unit, [].into());
    fx.finish();
    for smaller in [false, true] {
        let mut b = Bb::new();
        let n = b.param("n");
        let measure = [b.local(n)];
        let constant = [b.int_valued(None, 0)];
        let lhs = b.local(n);
        let zero = b.int_valued(None, 0);
        let cond = b.bin(BinOp::Gt, lhs, zero);
        let callee = b.path(&["visit"]);
        let value = b.local(n);
        let arg = if smaller {
            let one = b.int_valued(None, 1);
            b.bin(BinOp::Sub, value, one)
        } else {
            value
        };
        let call = b.call(callee, &[arg]);
        let root = b.if_(cond, call, None);
        let mut view = b.view(owner, root);
        view.decreases = &measure;
        assert_row(&fx, view, (!smaller).then_some(call))?;
        view.decreases = &constant;
        assert_row(&fx, view, Some(call))?;
    }
    Ok(())
}

#[test]
fn division_and_shift_require_dominating_nonzero_evidence() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let uint = fx.u32();
    let unit = fx.unit();
    let owner = fx.func("spin", 0, &[uint], unit, [].into());
    fx.finish();
    for (op, k) in [(BinOp::Div, 2), (BinOp::Shr, 1)] {
        for (guard, nonzero) in [
            (None, false), (Some(BinOp::Le), false), (Some(BinOp::Gt), true),
            (Some(BinOp::Lt), true), (Some(BinOp::Ne), true), (Some(BinOp::Ge), true),
            (Some(BinOp::Eq), true),
        ] {
            let mut b = Bb::new();
            let n = b.param("n");
            let callee = b.path(&["spin"]);
            let value = b.local(n);
            let divisor = b.int_valued(None, k);
            let arg = b.bin(op, value, divisor);
            let call = b.call(callee, &[arg]);
            let root = if let Some(cmp) = guard {
                let value = b.local(n);
                let bound = b.int_valued(None, u128::from(cmp == BinOp::Ge));
                let cond = if cmp == BinOp::Lt {
                    b.bin(cmp, bound, value)
                } else {
                    b.bin(cmp, value, bound)
                };
                if cmp == BinOp::Eq {
                    let done = b.block(&[], None);
                    b.if_(cond, done, Some(call))
                } else {
                    b.if_(cond, call, None)
                }
            } else {
                call
            };
            assert_row(&fx, b.view(owner, root), (!nonzero).then_some(call))?;
        }
    }
    Ok(())
}

#[test]
fn recursive_edges_must_share_one_ranking() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let uint = fx.u32();
    let unit = fx.unit();
    let imp = fx.imp("Unsigned", 0, uint, None, &[], [].into());
    fx.impl_fn(imp, "wrapping_sub", true, &[uint, uint], uint);
    let owner = fx.func("visit", 0, &[uint, uint], unit, [].into());
    fx.set_param_names(owner, &[Some(Name::of("a")), Some(Name::of("b"))]);
    fx.finish();
    // With a reset on each branch, even two individually strict decreases
    // allow (1, 0) -> (0, 1) -> (1, 0). The tuple permits only the first reset.
    for (wrapping, preserve_first) in [(true, false), (false, false), (false, true)] {
        let mut b = Bb::new();
        let a = b.param("a");
        let second = b.param("b");
        let x = b.local(a);
        let y = b.local(second);
        let measure = [b.tuple(&[x, y])];
        let lhs = b.local(a);
        let zero = b.int_valued(None, 0);
        let cond = b.bin(BinOp::Gt, lhs, zero);
        let callee = b.path(&["visit"]);
        let x = b.local(a);
        let one = b.int_valued(None, 1);
        let smaller = if wrapping { b.method(x, "wrapping_sub", &[one]) } else { b.bin(BinOp::Sub, x, one) };
        let reset = b.int_valued(None, 1);
        let left = b.call(callee, &[smaller, reset]);
        let callee = b.path(&["visit"]);
        let first = if preserve_first { b.local(a) } else { b.int_valued(None, 1) };
        let y = b.local(second);
        let one = b.int_valued(None, 1);
        let smaller = if wrapping { b.method(y, "wrapping_sub", &[one]) } else { b.bin(BinOp::Sub, y, one) };
        let right = b.call(callee, &[first, smaller]);
        let otherwise = if wrapping {
            right
        } else {
            let lhs = b.local(second);
            let zero = b.int_valued(None, 0);
            let positive = b.bin(BinOp::Gt, lhs, zero);
            b.if_(positive, right, None)
        };
        let root = b.if_(cond, left, Some(otherwise));
        let mut view = b.view(owner, root);
        assert_rows(&fx, view, &[left, right])?;
        view.decreases = &measure;
        let sites = [left, right];
        assert_rows(&fx, view, if preserve_first { &[] } else { &sites })?;
    }
    Ok(())
}

#[test]
fn a_reference_field_can_lead_back_to_the_same_node() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let node = fx.strukt("Node", 0, &[]);
    let ty = fx.adt(node, &[]);
    let reference = fx.r(Mutbl::Not, ty);
    fx.set_struct_fields(node, &[("next", reference)]);
    let unit = fx.unit();
    let owner = fx.func("walk", 0, &[reference], unit, [].into());
    fx.finish();
    let mut b = Bb::new();
    let n = b.param("n");
    let callee = b.path(&["walk"]);
    let base = b.local(n);
    let next = b.e(Expr::Field { base, name: Name::of("next") });
    let call = b.call(callee, &[next]);
    assert_row(&fx, b.view(owner, call), Some(call))
}

#[test]
fn only_a_strict_subslice_decreases() -> Result<(), CheckError> {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    let item = fx.u32();
    let slice = fx.ty(PNode::Slice(item));
    let reference = fx.r(Mutbl::Not, slice);
    let size = fx.usize();
    let range = fx.strukt("RangeFrom", 0, &[("start", size)]);
    fx.lang_def(LangItem::RangeFrom, Def::Adt(range));
    let range = fx.adt(range, &[]);
    let index = fx.tr("Index", 2, [].into(), &["Output"]);
    fx.lang(LangItem::Index, index);
    let receiver = fx.param(0);
    let arg = fx.param(1);
    let receiver_ref = fx.r(Mutbl::Not, receiver);
    let output = fx.alias(index, "Output", &[receiver, arg]);
    let output_ref = fx.r(Mutbl::Not, output);
    fx.trait_fn(index, "index", true, &[receiver_ref, arg], output_ref);
    fx.imp("slice_index_range", 0, slice, Some((index, &[range])), &[("Output", slice)], [].into());
    let unit = fx.unit();
    let owner = fx.func("walk", 0, &[reference], unit, [].into());
    fx.finish();
    for k in [0, 1] {
        let mut b = Bb::new();
        let s = b.param("s");
        let callee = b.path(&["walk"]);
        let base = b.local(s);
        let start = b.int_valued(Some(IntSuffix::Uint(UintTy::Usize)), k);
        let range = b.struct_lit(&[], &[("start", start)], None);
        let suffix = b.index(base, range);
        let borrow = b.borrow(Mutbl::Not, suffix);
        let call = b.call(callee, &[borrow]);
        let mut view = b.view(owner, call);
        let Expr::Struct { path, .. } = view.expr(range)? else {
            return Err(CheckError::Malformed(Malformed::Expr(range)));
        };
        let mut paths = view.paths.to_vec();
        paths.get_mut(path.ix()).ok_or(CheckError::Malformed(Malformed::Expr(range)))?.lang = Some(LangItem::RangeFrom);
        view.paths = &paths;
        assert_row(&fx, view, (k == 0).then_some(call))?;
    }
    Ok(())
}

#[test]
fn range_requires_a_known_finite_step_type() -> Result<(), CheckError> {
    let (mut fx, _) = loops();
    let range = fx.key_of("Range");
    fx.lang(LangItem::Range, range);
    let iterator = fx.key_of("Iterator");
    let custom = fx.strukt("CustomType", 0, &[]);
    let custom = fx.adt(custom, &[]);
    let uint = fx.u32();
    let size = fx.usize();
    let unit = fx.unit();
    let custom_range = fx.adt(range, &[custom]);
    let inclusive = fx.strukt("RangeInclusive", 1, &[]);
    let custom_inclusive = fx.adt(inclusive, &[custom]);
    let constructor = fx.imp("impl RangeInclusive<CustomType>", 0, custom_inclusive, None, &[], [].into());
    let new = fx.impl_fn(constructor, "new", false, &[custom, custom], custom_inclusive);
    fx.lang_def(LangItem::RangeInclusiveNew, Def::Fn(new));
    let uint_range = fx.adt(range, &[uint]);
    let size_range = fx.adt(range, &[size]);
    // loops already provides Iterator for Range<usize>.
    fx.imp("impl Iterator for Range<CustomType>", 0, custom_range, Some((iterator, &[])), &[("Item", custom)], [].into());
    fx.imp("impl Iterator for RangeInclusive<CustomType>", 0, custom_inclusive,
        Some((iterator, &[])), &[("Item", custom)], [].into());
    fx.imp("impl Iterator for Range<u32>", 0, uint_range, Some((iterator, &[])), &[("Item", uint)], [].into());
    let walk_custom = fx.func("walk_custom", 0, &[custom_range], unit, [].into());
    let walk_inclusive = fx.func("walk_inclusive", 0, &[custom_inclusive], unit, [].into());
    let walk_uint = fx.func("walk_uint", 0, &[uint_range], unit, [].into());
    let walk_size = fx.func("walk_size", 0, &[size_range], unit, [].into());
    fx.finish();

    let mut b = Bb::new();
    let xs = b.param("xs");
    let source = b.local(xs);
    let into = b.lang(LangItem::IntoIterIntoIter);
    let init = b.call(into, &[source]);
    let iter = b.bind_mut("iter");
    let local = b.local(iter);
    let borrow = b.borrow(Mutbl::Mut, local);
    let next = b.lang(LangItem::IteratorNext);
    let step = b.call(next, &[borrow]);
    let none = b.path_pat(&["Option", "None"]);
    let done = b.break_(ExprId(0));
    let any = b.wild();
    let work = b.block(&[], None);
    let dispatch = b.match_(step, &[(none, done), (any, work)]);
    let lp = b.loop_(dispatch);
    b.patch_break_target(done, lp);
    let root = b.match_(init, &[(iter, lp)]);
    assert_row(&fx, b.view(walk_custom, root), Some(lp))?;
    assert_row(&fx, b.view(walk_inclusive, root), Some(lp))?;
    assert_row(&fx, b.view(walk_uint, root), None)?;
    assert_row(&fx, b.view(walk_size, root), None)
}
