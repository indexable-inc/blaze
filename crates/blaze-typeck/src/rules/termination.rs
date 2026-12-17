//! Local termination evidence for the effect checker. Arithmetic progress
//! assumes a trapping operator, whose panic effect is checked independently.

mod finite;
mod monotone;
#[cfg(test)]
mod tests;

use blaze_own::cap::Vec;
use crate::body::{Expr, Pat, Stmt, UnOp};
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::expr_buckets::ExprArchetype;
use crate::ids::{ExprId, PatId};
use crate::machine::Machine;
use crate::ty::{TyView, TypeCtx};
use crate::world::World;
use super::checked_arith::StrictDecrease;
use super::named_args::CallSite;

const TABLE_LIMIT: CheckError = CheckError::Limit(Limit::Table);

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    pub(super) fn collect_unbounded_loops(&mut self, out: &mut Vec<ExprId>) -> Result<(), Stop> {
        let body = self.body;
        let loops = self.expr_buckets.of(ExprArchetype::Loop);
        if loops.is_empty() { return Ok(()) }
        // A continue bypasses the rest of its loop body. A labeled break
        // can likewise bypass a later exit in the block it targets.
        let mut bypassed = crate::scratch_vec(self.alloc);
        for &jump in self.expr_buckets.of(ExprArchetype::Continue).iter()
            .chain(self.expr_buckets.of(ExprArchetype::Break))
        {
            if !self.reached.get(jump.ix()).copied().ok_or(TABLE_LIMIT)? { continue }
            let node = body.expr(jump)?;
            if let Expr::Continue { target } | Expr::Break { target, .. } = node
                && (matches!(node, Expr::Continue { .. }) || matches!(body.expr(target)?, Expr::Block { .. }))
            {
                with alloc = self.alloc { bypassed.try_push(target) }.map_err(|e| table_alloc(e.why))?;
            }
        }
        bypassed.sort_unstable();
        let mut bindings = crate::scratch_vec(self.alloc);
        with alloc = self.alloc { bindings.try_resize(loops.len(), None) }.map_err(table_alloc)?;

        // Only these two parents can establish an iterator binding. The loop
        // bucket is sorted by expression id, independent of lexical nesting.
        for &parent in self.expr_buckets.of(ExprArchetype::Block).iter()
            .chain(self.expr_buckets.of(ExprArchetype::Match))
        {
            if !self.reached.get(parent.ix()).copied().ok_or(TABLE_LIMIT)? {
                continue;
            }
            let mut record = |child: ExprId, binding| -> Result<(), CheckError> {
                if matches!(body.expr(child)?, Expr::Loop { .. }) {
                    let i = loops.binary_search(&child).map_err(|insertion| {
                        CheckError::Malformed(crate::Malformed::MissingLoop { expr: child, insertion })
                    })?;
                    *bindings.get_mut(i).ok_or(TABLE_LIMIT)? = Some(binding);
                }
                Ok(())
            };
            let node = body.expr(parent)?;
            if let Expr::Block { stmts, tail, .. } = node {
                let mut previous = None;
                for &stmt in body.stmt_list(stmts)? {
                    let statement = body.stmt(stmt)?;
                    if let Stmt::Expr { expr, .. } = statement && let Some(binding) = previous {
                        record(expr, binding)?;
                    }
                    previous = if let Stmt::Let { pat, init: Some(init), else_: None, .. } = statement {
                        Some((pat, init))
                    } else {
                        None
                    };
                }
                if let (Some(expr), Some(binding)) = (tail, previous) {
                    record(expr, binding)?;
                }
            } else if let Expr::Match { arms, scrutinee } = node
                && let [arm] = body.arm_list(arms)? && arm.guard.is_none()
            {
                record(arm.body, (arm.pat, scrutinee))?;
            }
        }
        for (i, &binding) in bindings.iter().enumerate() {
            let id = *self.expr_buckets.of(ExprArchetype::Loop).get(i).ok_or(TABLE_LIMIT)?;
            if !self.reached.get(id.ix()).copied().ok_or(TABLE_LIMIT)? {
                continue;
            }
            let Expr::Loop { body: inner } = body.expr(id)? else {
                return Err(CheckError::Malformed(crate::Malformed::Expr(id)).into());
            };
            let mut remaining = body.nodes();
            if bypassed.binary_search(&id).is_err()
                && self.exits_loop(inner, id, &bypassed, &mut remaining, 64)?
            {
                continue;
            }
            // ForIndices describes a binding, not progress. Its lowered loop
            // must also advance the iterator and break on exhaustion.
            if !self.finite_for(id, inner, binding)? && !self.monotone_while(id, inner)? {
                with alloc = self.alloc { out.try_push(id) }.map_err(|e| table_alloc(e.why))?;
            }
        }
        Ok(())
    }

    // A loop body is coerced to unit, so its type alone cannot prove exit.
    fn exits_loop(
        &self,
        expr: ExprId,
        target: ExprId,
        bypassed: &[ExprId],
        remaining: &mut usize,
        depth: u8,
    ) -> Result<bool, Stop> {
        let depth = depth.checked_sub(1).ok_or(CheckError::Limit(Limit::Frames))?;
        *remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
        let id = self.unparen(expr)?;
        let node = self.body.expr(id)?;
        let mut exits = |child| self.exits_loop(child, target, bypassed, remaining, depth);
        if let Expr::Block { stmts, tail, .. } = node {
            if bypassed.binary_search(&id).is_ok() { return Ok(false) }
            for &stmt in self.body.stmt_list(stmts)? {
                if let Stmt::Expr { expr, .. } = self.body.stmt(stmt)? && exits(expr)? {
                    return Ok(true);
                }
            }
            if let Some(tail) = tail { return exits(tail) }
        } else if let Expr::If { then, else_: Some(other), .. } = node {
            return Ok(exits(then)? && exits(other)?);
        } else if let Expr::Match { arms, .. } = node {
            for arm in self.body.arm_list(arms)? {
                if !exits(arm.body)? { return Ok(false) }
            }
            return Ok(arms.len != 0);
        }
        Ok(matches!(node, Expr::Return { .. }) || matches!(node, Expr::Break { target: to, .. } if to == target))
    }

    /// Inference chooses one slot for the entire body. An explicit clause
    /// fixes the lexicographic order, including every unchanged prefix.
    pub(super) fn recursion_decreases(&mut self, descent: &[StrictDecrease]) -> Result<bool, Stop> {
        let body = self.body;
        let mut calls = crate::scratch_vec(self.alloc);
        for &site in self.call_sites.iter() {
            if site.callee == body.owner && site.enclosing_closure.is_none() {
                with alloc = self.alloc { calls.try_push(site) }.map_err(|e| table_alloc(e.why))?;
            }
        }
        if calls.is_empty() { return Ok(false) }
        if body.decreases.is_empty() {
            for slot in 0..body.params.len() {
                if self.ranks_calls(&calls, &[slot], descent)? { return Ok(true) }
            }
            return Ok(false);
        }
        let mut order = crate::scratch_vec(self.alloc);
        for &measure in body.decreases {
            let components = if let Expr::Tuple { elems } = body.expr(self.unparen(measure)?)? {
                body.expr_list(elems)?
            } else {
                core::slice::from_ref(&measure)
            };
            if components.is_empty() { return Ok(false) }
            for &expr in components {
                let Some(local) = self.measure_local(expr)? else { return Ok(false) };
                let Some(slot) = body.params.iter().position(|&p| p == local) else { return Ok(false) };
                with alloc = self.alloc { order.try_push(slot) }.map_err(|e| table_alloc(e.why))?;
            }
        }
        self.ranks_calls(&calls, &order, descent)
    }

    fn ranks_calls(&mut self, calls: &[CallSite], order: &[usize], descent: &[StrictDecrease]) -> Result<bool, Stop> {
        let body = self.body;
        for &slot in order {
            let param = *body.params.get(slot).ok_or(TABLE_LIMIT)?;
            if !matches!(body.pat(param)?, Pat::Bind { ann, sub: None, .. }
                if !ann.mutable && ann.by_ref.is_none())
            {
                return Ok(false);
            }
        }
        'sites: for &site in calls {
            let args = body.expr_list(site.args)?;
            for &slot in order {
                let param = *body.params.get(slot).ok_or(TABLE_LIMIT)?;
                let arg = if site.has_self && slot == 0 {
                    let Expr::MethodCall { receiver, .. } = body.expr(site.call)? else {
                        return Err(CheckError::Malformed(crate::Malformed::Expr(site.call)).into());
                    };
                    receiver
                } else {
                    let source = self.param_to_source(site.call, slot - usize::from(site.has_self));
                    let Some(&arg) = args.get(source) else { return Ok(false) };
                    arg
                };
                let plain = self.unparen(arg)?;
                // Coercing a suffix to the same slice reference may insert
                // a builtin reborrow. No user code can run on that path.
                for expr in [arg, plain] {
                    for i in self.adjust.rows_rev(expr) {
                        use crate::columns::AdjustKind;
                        let (_, kind, _) = self.adjust.get(i).ok_or(TABLE_LIMIT)?;
                        if !matches!(body.expr(plain)?, Expr::Ref { .. })
                            || !matches!(kind, AdjustKind::Deref { overloaded: None }
                                | AdjustKind::Borrow { raw: false, .. })
                        {
                            return Ok(false);
                        }
                    }
                }
                if self.measure_local(plain)? == Some(param) { continue }
                if self.smaller_argument(plain, param, descent)? { continue 'sites }
                return Ok(false);
            }
            return Ok(false);
        }
        Ok(true)
    }

    fn smaller_argument(&mut self, arg: ExprId, param: PatId, descent: &[StrictDecrease]) -> Result<bool, Stop> {
        if matches!(self.body.expr(arg)?, Expr::Binary { .. }) {
            return Ok(StrictDecrease::proves(descent, arg, param));
        }
        let ty = self.checked_local_ty(param)?;
        let view = self.view(ty);
        if let TyView::Ref(_, inner) = view {
            return Ok(matches!(self.view(inner), TyView::Slice(_) | TyView::Str)
                && matches!(self.body.expr(arg)?, Expr::Ref { .. })
                && self.shrinking_suffix(arg, param)?);
        }
        if !matches!(view, TyView::Adt(..) | TyView::Tuple(_)) || self.adjust.has(arg) {
            return Ok(false);
        }
        let mut projection = arg;
        let mut proper = false;
        for _ in 0..self.body.exprs.len() {
            let node = self.body.expr(self.unparen(projection)?)?;
            if let Expr::Local(p) = node {
                return Ok(proper && p == param);
            }
            let base = if let Expr::Field { base, .. } | Expr::TupleField { base, .. } = node {
                let target = self.adjust.last_ty(base).unwrap_or(self.checked_expr_ty(base)?);
                let owner = self.view(target);
                if let TyView::Adt(key, _) = owner {
                    if !self.reads.adt_header(key)?.is_some_and(|adt| matches!(adt.kind,
                        crate::world::AdtKind::Struct | crate::world::AdtKind::Enum))
                    {
                        return Ok(false);
                    }
                } else if !matches!(owner, TyView::Tuple(_)) {
                    return Ok(false);
                }
                base
            } else if let Expr::Unary { op: UnOp::Deref, operand } = node {
                // Builtin reference and pointer derefs have no adjustment.
                if !self.adjust.has(operand) { return Ok(false) }
                operand
            } else {
                return Ok(false);
            };
            // Field lookup can silently cross several Deref impls. Check
            // every link, including the explicit unary deref recorded on
            // its operand. Only Box owns the value it dereferences to.
            if self.adjust.has(base) {
                let Some(owned_box) = self.lang(crate::ids::LangItem::OwnedBox)? else { return Ok(false) };
                let source = self.checked_expr_ty(base)?;
                if !matches!(self.view(source), TyView::Adt(k, _) if k == owned_box) {
                    return Ok(false);
                }
                for (depth, i) in self.adjust.rows_rev(base).enumerate() {
                    let (_, kind, &target) = self.adjust.get(i).ok_or(TABLE_LIMIT)?;
                    if !matches!(kind, crate::columns::AdjustKind::Deref { .. }) {
                        return Ok(false);
                    }
                    if depth != 0 {
                        let intermediate = self.ty.shallow_resolve(target);
                        if !matches!(self.ty.view(intermediate), TyView::Adt(k, _) if k == owned_box) {
                            return Ok(false);
                        }
                    }
                }
            }
            proper = true;
            projection = base;
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }
}
