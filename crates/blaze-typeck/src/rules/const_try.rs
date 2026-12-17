//! Recognize the ZIR expansion of `?` without consulting the typechecking world.

use crate::{BindAnn, BodyView, Expr, ExprId, LangItem, Pat, PatId};

/// Arm indices are relative to this match. Pattern IDs refer to the entire variant pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DesugaredTryMatch {
    pub match_expr: ExprId,
    pub scrutinee: ExprId,
    pub operand: ExprId,
    pub break_arm: u32,
    pub break_pat: PatId,
    pub break_body: ExprId,
    pub residual_call: ExprId,
    pub continue_arm: u32,
    pub continue_pat: PatId,
    pub continue_body: ExprId,
}

impl DesugaredTryMatch {
    /// The local use to typecheck even when consteval takes over the residual conversion.
    pub fn residual_operand(&self, body: &BodyView<'_>) -> Option<ExprId> {
        unary_lang_call(body, self.residual_call, LangItem::TryTraitFromResidual)
    }
}

fn unary_lang_call(body: &BodyView<'_>, call: ExprId, item: LangItem) -> Option<ExprId> {
    let Ok(Expr::Call { callee, args }) = body.expr(call) else { return None };
    let Ok(Expr::Path(path)) = body.expr(callee) else { return None };
    let Ok(path) = body.path(path) else { return None };
    // A projected branch can be an ordinary path. Require the generated FromResidual
    // lang item and both ControlFlow lang patterns even in that case.
    if path.lang != Some(item) && !(item == LangItem::TryTraitBranch && path.lang.is_none()) {
        return None;
    }
    let Ok(&[arg]) = body.expr_list(args) else { return None };
    Some(arg)
}

fn variant_binding(body: &BodyView<'_>, pat: PatId, item: LangItem) -> Option<PatId> {
    let Ok(Pat::TupleStruct { path, elems, rest: None }) = body.pat(pat) else { return None };
    let Ok(path) = body.path(path) else { return None };
    if path.lang != Some(item) {
        return None;
    }
    let Ok(&[binding]) = body.pat_list(elems) else { return None };
    let Ok(Pat::Bind { ann: BindAnn { by_ref: None, mutable: false }, sub: None, ty: None, .. }) =
        body.pat(binding)
    else {
        return None;
    };
    Some(binding)
}

/// Recognize either arm order of `try_op`. A jump into an enclosing `try` block
/// remains ordinary propagation, as do guarded arms and unrelated early returns.
pub fn detect_desugared_try_match(body: &BodyView<'_>, match_expr: ExprId) -> Option<DesugaredTryMatch> {
    let Ok(Expr::Match { scrutinee, arms }) = body.expr(match_expr) else { return None };
    let Ok(&[first, second]) = body.arm_list(arms) else { return None };
    if first.guard.is_some() || second.guard.is_some() {
        return None;
    }
    let operand = unary_lang_call(body, scrutinee, LangItem::TryTraitBranch)?;
    let (brk, cont, break_arm, continue_arm) = if matches!(body.expr(first.body), Ok(Expr::Return { .. })) {
        (first, second, 0, 1)
    } else {
        (second, first, 1, 0)
    };
    let residual = variant_binding(body, brk.pat, LangItem::ControlFlowBreak)?;
    let output = variant_binding(body, cont.pat, LangItem::ControlFlowContinue)?;
    let Ok(Expr::Return { value: Some(residual_call) }) = body.expr(brk.body) else { return None };
    let residual_use = unary_lang_call(body, residual_call, LangItem::TryTraitFromResidual)?;
    if residual == output
        || !matches!(body.expr(residual_use), Ok(Expr::Local(p)) if p == residual)
        || !matches!(body.expr(cont.body), Ok(Expr::Local(p)) if p == output)
    {
        return None;
    }
    Some(DesugaredTryMatch {
        match_expr,
        scrutinee,
        operand,
        break_arm,
        break_pat: brk.pat,
        break_body: brk.body,
        residual_call,
        continue_arm,
        continue_pat: cont.pat,
        continue_body: cont.body,
    })
}

/// Recover a verified const discharge from the settled writeback columns.
pub fn is_const_try_discharged(body: &BodyView<'_>, checked: &crate::Checked<'_>, match_expr: ExprId) -> bool {
    if !body.package_edition().is_blaze() {
        return false;
    }
    let Some(site) = detect_desugared_try_match(body, match_expr) else { return false };
    let types = checked.types.view();
    !checked.callees.column::<0>().contains(&site.residual_call)
        && [site.break_body, site.residual_call].into_iter().all(|e| {
            matches!(checked.expr_ty.get(e.ix()).and_then(|&ty| types.get(ty)), Some(crate::PNode::Never))
        })
}

#[cfg(test)]
mod tests {
    use super::detect_desugared_try_match;
    use crate::diag::DiagCode;
    use crate::fixture::{Bb, Fx, rung_7c, show};
    use crate::ids::{ExprId, ItemKey};
    use crate::infer::InferCtx;
    use crate::machine::Plant;
    use crate::world::Reads;
    use crate::{BodyView, CheckError, Checked, Malformed, Outcome, Stop};
    use blaze_air::const_eval_seam::ConstTryDischarge;

    struct TryWorld {
        fx: Fx,
        item: ItemKey,
        runtime: ItemKey,
        with_arg: ItemKey,
        propagate: ItemKey,
        scalar_fn: ItemKey,
        result_item: ItemKey,
        option_item: ItemKey,
    }

    fn blaze_body() -> Bb {
        let mut b = Bb::new();
        b.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        b
    }

    fn try_world() -> TryWorld {
        try_world_with(rung_7c())
    }

    fn try_world_with((mut fx, items): (Fx, crate::fixture::Rung7c)) -> TryWorld {
        let n = fx.u32();
        let result = fx.adt(items.result, &[n, n]);
        let option = fx.adt(items.option, &[n]);
        let ok = fx.func("ok_fn", 0, &[], result, Default::default());
        let some = fx.func("some_fn", 0, &[], option, Default::default());
        let item = fx.func("P", 0, &[], n, Default::default());
        let runtime = fx.func("runtime", 0, &[], n, Default::default());
        let with_arg = fx.func("with_arg", 0, &[result], n, Default::default());
        let propagate = fx.func("propagate", 0, &[], result, Default::default());
        let scalar_fn = fx.func("scalar_fn", 0, &[], n, Default::default());
        let result_item = fx.func("RESULT", 0, &[], result, Default::default());
        let option_item = fx.func("OPTION", 0, &[], option, Default::default());
        for initializer in [item, result_item, option_item] {
            fx.set_const_initializer(initializer);
        }
        fx.set_const_fn(scalar_fn);
        fx.set_const_strict(true);
        for function in [ok, some, propagate, fx.key_of("branch"), fx.key_of("from_residual")] {
            fx.set_const_fn(function);
        }
        fx.finish();
        TryWorld { fx, item, runtime, with_arg, propagate, scalar_fn, result_item, option_item }
    }

    // Inspect the transient evidence before writeback consumes the machine.
    fn checked(
        fx: &Fx,
        view: BodyView<'_>,
        discharge: Option<ConstTryDischarge>,
    ) -> Result<Checked<'static>, Stop> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut ctx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(fx, alloc);
        let mut machine = crate::machine_boxed(view, reads, &mut ctx, Plant::None, alloc)?;
        crate::walk(&mut *machine, None)?;
        assert_eq!(machine.const_block_depth, 0);
        assert_eq!(machine.const_try_discharges(), discharge.as_slice());
        let Outcome::Done(body) = crate::writeback_boxed(machine, &mut None)? else {
            return Err(CheckError::Malformed(Malformed::HoleInAnswer).into());
        };
        Ok(body)
    }

    fn site(view: &BodyView<'_>, expr: ExprId, is_option: bool) -> ConstTryDischarge {
        let range = view.expr_range(expr);
        ConstTryDischarge {
            expr_index: expr.0,
            is_option,
            span_start: range.start,
            span_end: range.end,
        }
    }

    fn assert_type(fx: &Fx, body: &Checked<'_>, expr: ExprId, expected: &str) {
        let actual = body.expr_ty.get(expr.ix()).map(|&ty| show(fx, body.types.view(), ty));
        assert_eq!(actual.as_deref(), Some(expected), "{expr:?}");
    }

    #[test]
    fn const_item_discharges_try_in_either_arm_order() -> Result<(), Stop> {
        let TryWorld { fx, item, .. } = try_world();
        let mut b = blaze_body();
        let callee = b.path(&["ok_fn"]);
        let operand = b.call(callee, &[]);
        let q = b.try_op(operand);
        let mut view = b.view(item, q);
        let mut reversed = view.arms.to_vec();
        reversed.reverse();
        for break_index in [0, 1] {
            if break_index == 1 {
                view.arms = &reversed;
            }
            let shape = detect_desugared_try_match(&view, q).ok_or(CheckError::Malformed(Malformed::Expr(q)))?;
            assert_eq!(shape.operand, operand);
            assert_eq!(shape.break_arm, break_index);
            let body = checked(&fx, view, Some(site(&view, q, false)))?;
            assert!(super::is_const_try_discharged(&view, &body, q));
            assert!(body.diags.is_empty(), "{:?}", body.diags);
            assert_type(&fx, &body, q, "u32");
            assert_type(&fx, &body, shape.continue_body, "u32");
            assert_type(&fx, &body, shape.residual_call, "!");
            assert_type(&fx, &body, shape.break_body, "!");
        }
        Ok(())
    }

    #[test]
    fn legacy_const_items_and_blocks_require_from_residual() -> Result<(), Stop> {
        let TryWorld { fx, item, runtime, .. } = try_world();
        for edition in [crate::Edition::E2018, crate::Edition::E2021, crate::Edition::E2024] {
            for (owner, inline) in [(item, false), (runtime, true)] {
                let mut b = Bb::new();
                b.body_edition(edition);
                let callee = b.path(&["ok_fn"]);
                let operand = b.call(callee, &[]);
                let q = b.try_op(operand);
                let root = if inline { b.e_const_block(&[], Some(q)) } else { q };
                let view = b.view(owner, root);
                let shape = detect_desugared_try_match(&view, q).ok_or(CheckError::Malformed(Malformed::Expr(q)))?;
                let body = checked(&fx, view, None)?;
                assert!(body.callees.column::<0>().contains(&shape.residual_call));
                assert!(body.diags.iter().any(|d| d.code == DiagCode::Unsatisfied), "{:?}", body.diags);
                assert!(!super::is_const_try_discharged(&view, &body, q));
            }
        }
        Ok(())
    }

    #[test]
    fn const_block_discharges_result_and_option_in_runtime_fn() -> Result<(), Stop> {
        let TryWorld { fx, runtime, .. } = try_world();
        for (name, is_option) in [("ok_fn", false), ("some_fn", true)] {
            let mut b = blaze_body();
            let callee = b.path(&[name]);
            let operand = b.call(callee, &[]);
            let q = b.try_op(operand);
            let block = b.e_const_block(&[], Some(q));
            let view = b.view(runtime, block);
            let body = checked(&fx, view, Some(site(&view, q, is_option)))?;
            assert!(body.diags.is_empty(), "{:?}", body.diags);
            assert_type(&fx, &body, block, "u32");
        }
        Ok(())
    }

    #[test]
    fn const_check_rejects_unchecked_or_out_of_context_discharge() -> Result<(), Stop> {
        let TryWorld { fx, runtime, .. } = try_world();
        let mut b = blaze_body();
        let callee = b.path(&["ok_fn"]);
        let operand = b.call(callee, &[]);
        let q = b.try_op(operand);
        let block = b.e_const_block(&[], Some(q));
        let view = b.view(runtime, block);
        let malformed = CheckError::Malformed(Malformed::Expr(q));
        let residual = detect_desugared_try_match(&view, q)
            .and_then(|site| site.residual_operand(&view)).ok_or(malformed)?;
        let alloc = blaze_own::testing::heap().alloc();
        let mut ctx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(&fx, alloc);
        let mut machine = crate::machine_boxed(view, reads, &mut ctx, Plant::None, alloc)?;
        crate::walk(&mut *machine, None)?;
        *machine.reached.get_mut(residual.ix()).ok_or(malformed)? = false;
        assert_eq!(machine.const_check(), Err(Stop::Error(malformed)));
        *machine.reached.get_mut(residual.ix()).ok_or(malformed)? = true;
        machine.body.root = q;
        assert_eq!(machine.const_check(), Err(Stop::Error(malformed)));
        machine.body.root = block;
        machine.const_check()?;
        let Outcome::Done(body) = crate::writeback_boxed(machine, &mut None)? else {
            return Err(CheckError::Malformed(Malformed::HoleInAnswer).into());
        };
        assert!(super::is_const_try_discharged(&view, &body, q));
        Ok(())
    }

    #[test]
    fn const_block_rejects_runtime_try_operand_at_local_use() -> Result<(), Stop> {
        let TryWorld { fx, with_arg, .. } = try_world();
        let mut b = blaze_body();
        let x = b.param("x");
        let operand = b.local(x);
        let q = b.try_op(operand);
        let block = b.e_const_block(&[], Some(q));
        let view = b.view(with_arg, block);
        let body = checked(&fx, view, Some(site(&view, q, false)))?;
        assert_eq!(body.diags.len(), 1, "{:?}", body.diags);
        let diag = body.diags.first().map(|d| (d.code, d.at));
        assert_eq!(diag, Some((DiagCode::ConstBlockRuntimeLocal, view.expr_range(operand))));
        Ok(())
    }

    #[test]
    fn nested_const_block_has_its_own_binding_boundary() -> Result<(), Stop> {
        let TryWorld { fx, runtime, .. } = try_world();
        for nested in [false, true] {
            let mut b = blaze_body();
            let callee = b.path(&["ok_fn"]);
            let init = b.call(callee, &[]);
            let x = b.bind("x");
            let stmt = b.let_(x, None, init);
            let operand = b.local(x);
            let q = b.try_op(operand);
            let tail = if nested { b.e_const_block(&[], Some(q)) } else { q };
            let block = b.e_const_block(&[stmt], Some(tail));
            let view = b.view(runtime, block);
            let body = checked(&fx, view, Some(site(&view, q, false)))?;
            assert_eq!(body.diags.len(), usize::from(nested), "{:?}", body.diags);
            let diag = body.diags.first().map(|d| (d.code, d.at));
            assert_eq!(diag, nested.then_some((DiagCode::ConstBlockRuntimeLocal, view.expr_range(operand))));
        }
        Ok(())
    }

    #[test]
    fn guarded_match_is_not_a_try_discharge() -> Result<(), Stop> {
        let mut b = blaze_body();
        let callee = b.path(&["ok_fn"]);
        let operand = b.call(callee, &[]);
        let q = b.try_op(operand);
        let mut view = b.view(ItemKey(1), q);
        let mut arms = view.arms.to_vec();
        let first = arms.first_mut().ok_or(CheckError::Malformed(Malformed::Expr(q)))?;
        first.guard = Some(operand);
        view.arms = &arms;
        assert!(detect_desugared_try_match(&view, q).is_none());
        Ok(())
    }

    #[test]
    fn deferred_bodies_pause_then_restore_const_discharge() -> Result<(), Stop> {
        let TryWorld { fx, item, .. } = try_world();
        for asynchronous in [false, true] {
            check_deferred_body(&fx, item, asynchronous)?;
        }
        Ok(())
    }

    fn check_deferred_body(fx: &Fx, item: ItemKey, asynchronous: bool) -> Result<(), Stop> {
        let mut b = blaze_body();
        let callee = b.path(&["ok_fn"]);
        let operand = b.call(callee, &[]);
        let inner = b.try_op(operand);
        let stmt = b.semi(inner);
        let tail_fn = b.path(&["ok_fn"]);
        let tail = b.call(tail_fn, &[]);
        let deferred_body = b.block(&[stmt], Some(tail));
        let deferred = if asynchronous {
            b.async_block(deferred_body, crate::Capture::Move)
        } else {
            b.closure(&[], deferred_body)
        };
        let definition = b.semi(deferred);
        let outer_fn = b.path(&["ok_fn"]);
        let outer_arg = b.call(outer_fn, &[]);
        let outer = b.try_op(outer_arg);
        let root = b.e_const_block(&[definition], Some(outer));
        let view = b.view(item, root);
        let shape = detect_desugared_try_match(&view, inner)
            .ok_or(CheckError::Malformed(Malformed::Expr(inner)))?;
        let body = checked(fx, view, Some(site(&view, outer, false)))?;
        assert_eq!(body.diags.len(), usize::from(asynchronous), "{:?}", body.diags);
        if asynchronous {
            assert_eq!(body.diags.first().map(|d| d.code), Some(DiagCode::BlazeEditionAsyncDenied));
        }
        assert_type(fx, &body, shape.residual_call, "Result<u32, u32>");
        assert_type(fx, &body, outer, "u32");
        Ok(())
    }

    #[test]
    fn zero_parameter_scalar_const_fn_requires_from_residual() -> Result<(), Stop> {
        let TryWorld { fx, scalar_fn, .. } = try_world();
        let mut b = blaze_body();
        let callee = b.path(&["ok_fn"]);
        let operand = b.call(callee, &[]);
        let q = b.try_op(operand);
        let view = b.view(scalar_fn, q);
        let shape = detect_desugared_try_match(&view, q).ok_or(CheckError::Malformed(Malformed::Expr(q)))?;
        let body = checked(&fx, view, None)?;
        assert!(!super::is_const_try_discharged(&view, &body, q));
        assert!(body.diags.iter().any(|diag| diag.code == DiagCode::Unsatisfied), "{:?}", body.diags);
        assert!(body.callees.column::<0>().contains(&shape.residual_call));
        assert_type(&fx, &body, shape.residual_call, "u32");
        Ok(())
    }

    #[test]
    fn no_core_status_without_try_discharges_option_in_const_initializer() -> Result<(), Stop> {
        let (mut fx, items) = crate::fixture::rung_7c_without_option_lang_items();
        let (t, e) = (fx.param(0), fx.param(1));
        let (status, _) = fx.enum_("Status", 2, &[("Ok", &[t]), ("Err", &[e])]);
        let n = fx.u32();
        let output = fx.adt(status, &[n, n]);
        let owner = fx.func("STATUS", 0, &[], output, Default::default());
        fx.set_const_initializer(owner);
        let TryWorld { fx, .. } = try_world_with((fx, items));

        let mut b = blaze_body();
        let callee = b.path(&["some_fn"]);
        let operand = b.call(callee, &[]);
        let q = b.try_op(operand);
        let ctor = b.path(&["Status", "Ok"]);
        let root = b.call(ctor, &[q]);
        let view = b.view(owner, root);
        let body = checked(&fx, view, Some(site(&view, q, true)))?;
        assert!(body.diags.is_empty(), "{:?}", body.diags);
        assert!(super::is_const_try_discharged(&view, &body, q));
        Ok(())
    }

    #[test]
    fn result_and_option_return_sites_still_propagate() -> Result<(), Stop> {
        let TryWorld { fx, propagate, result_item, option_item, .. } = try_world();
        let no_core = try_world_with(crate::fixture::rung_7c_without_option_lang_items());
        for (fx, owner, function, constructor, expected) in [
            (&fx, propagate, "ok_fn", ["Result", "Ok"], "Result<u32, u32>"),
            (&fx, result_item, "ok_fn", ["Result", "Ok"], "Result<u32, u32>"),
            (&fx, option_item, "some_fn", ["Option", "Some"], "Option<u32>"),
            (&no_core.fx, no_core.result_item, "ok_fn", ["Result", "Ok"], "Result<u32, u32>"),
            (&no_core.fx, no_core.option_item, "some_fn", ["Option", "Some"], "Option<u32>"),
        ] {
            let mut b = blaze_body();
            let callee = b.path(&[function]);
            let operand = b.call(callee, &[]);
            let q = b.try_op(operand);
            let ctor = b.path(&constructor);
            let root = b.call(ctor, &[q]);
            let view = b.view(owner, root);
            let shape = detect_desugared_try_match(&view, q).ok_or(CheckError::Malformed(Malformed::Expr(q)))?;
            let body = checked(fx, view, None)?;
            assert!(body.diags.is_empty(), "{:?}", body.diags);
            assert!(!super::is_const_try_discharged(&view, &body, q));
            assert_type(fx, &body, q, "u32");
            assert_type(fx, &body, shape.residual_call, expected);
            assert!(body.callees.column::<0>().contains(&shape.residual_call));
        }
        Ok(())
    }
}
