//! Prove progress on each back edge. Keep the guard's strict bound only until
//! the first possible write, so two wrapping unit steps cannot cancel progress.

use blaze_own::cap::Vec;
use crate::body::{BinOp, Expr, Lit, Pat, Stmt, StructBase, UnOp};
use crate::columns::AdjustKind;
use crate::error::{CheckError, Limit, Stop};
use crate::ids::{ExprId, LangItem, Mutbl, Name, PatId};
use crate::machine::Machine;
use crate::ty::{TyView, TypeCtx};
use crate::world::{AssocKind, World};
use crate::PNode;
use super::TABLE_LIMIT;

#[derive(Clone, Copy)]
enum Measure {
    Up { strict: bool },
    Down { strict: bool, to_zero: bool },
    Length,
}

#[derive(Clone, Copy)]
struct Guard {
    local: PatId,
    bound: Option<PatId>,
    measure: Measure,
    target: ExprId,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Flow {
    Initial,
    Maybe,
    Stepped,
    Exit,
    Invalid,
}

impl Flow {
    fn join(self, other: Self) -> Self {
        if self == Self::Invalid || other == Self::Invalid {
            Self::Invalid
        } else if self == Self::Exit {
            other
        } else if other == Self::Exit || self == other {
            self
        } else {
            Self::Maybe
        }
    }
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    pub(super) fn loop_inner(&self, mut id: ExprId) -> Result<Expr, Stop> {
        for _ in 0..self.body.exprs.len() {
            let node = self.body.expr(id)?;
            if let Expr::Paren(inner) = node {
                id = inner;
            } else if let Expr::Block { stmts, tail, .. } = node
                && stmts.len == 0 && let Some(inner) = tail
            {
                id = inner;
            } else if let Expr::Block { stmts, tail: None, .. } = node
                && let &[stmt] = self.body.stmt_list(stmts)?
                && let Stmt::Expr { expr, .. } = self.body.stmt(stmt)?
            {
                id = expr;
            } else {
                return Ok(node);
            }
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    pub(in crate::rules) fn measure_local(&self, e: ExprId) -> Result<Option<PatId>, Stop> {
        if let Expr::Local(p) = self.body.expr(self.unparen(e)?)? {
            return Ok(Some(p));
        }
        Ok(None)
    }

    pub(in crate::rules) fn measure_literal(&self, e: ExprId) -> Result<Option<u128>, Stop> {
        let e = self.unparen(e)?;
        if matches!(self.body.expr(e)?, Expr::Lit(Lit::Int(_))) {
            return Ok(self.body.call_arg_int(e));
        }
        Ok(None)
    }

    // A trait can give a primitive a method with the same name and unrelated
    // behavior. Check both the selected impl and the actual receiver adjustment.
    fn monotone_method(&mut self, call: ExprId, receiver: ExprId, name: Name, measure: Measure) -> Result<bool, Stop> {
        let Some((callee, _)) = self.last_callee(call) else { return Ok(false) };
        let Some(parent) = self.reads.assoc_parent(callee)? else { return Ok(false) };
        if parent.name != name || !matches!(parent.kind, AssocKind::Fn { self_param: true }) {
            return Ok(false);
        }
        let Some(header) = self.reads.impl_header(parent.container)? else { return Ok(false) };
        if header.trait_.is_some() { return Ok(false) }
        let Some(sig) = self.reads.fn_sig(callee)? else { return Ok(false) };
        let Some(&input) = sig.inputs.first() else { return Ok(false) };
        if matches!(sig.types.node(input)?, PNode::Ref(Mutbl::Mut, _) | PNode::OutRef(_)) {
            return Ok(false);
        }
        for i in self.adjust.rows_rev(receiver) {
            let (_, kind, _) = self.adjust.get(i).ok_or(TABLE_LIMIT)?;
            if !matches!(kind, AdjustKind::Deref { overloaded: None }
                | AdjustKind::Borrow { mutbl: Mutbl::Not, raw: false, .. } | AdjustKind::Unsize)
            {
                return Ok(false);
            }
        }
        let ty = self.adjust.last_ty(receiver).unwrap_or(self.checked_expr_ty(receiver)?);
        let base = self.peel_refs_resolved(ty)?;
        let view = self.view(base);
        let view = if let TyView::Pat(t, _) = view { self.view(t) } else { view };
        let owner = header.types.node(header.self_ty)?;
        Ok(match measure {
            Measure::Length => matches!((view, owner),
                (TyView::Slice(_), PNode::Slice(_)) | (TyView::Str, PNode::Str)),
            Measure::Up { .. } | Measure::Down { .. } =>
                matches!((view, owner), (TyView::Uint(a), PNode::Uint(b)) if a == b),
        })
    }

    fn measured_sequence(&mut self, e: ExprId, method: Name) -> Result<Option<PatId>, Stop> {
        let call = self.unparen(e)?;
        let Expr::MethodCall { receiver, name, args, .. } = self.body.expr(call)?
            else { return Ok(None) };
        if name != method || args.len != 0 { return Ok(None) }
        let Some(p) = self.measure_local(receiver)? else { return Ok(None) };
        Ok(self.monotone_method(call, receiver, name, Measure::Length)?.then_some(p))
    }

    fn comparison_guard(
        &mut self, target: ExprId, candidate: ExprId, limit: ExprId, op: BinOp,
    ) -> Result<Option<Guard>, Stop> {
        let literal = self.measure_literal(limit)?;
        if matches!(op, BinOp::Gt | BinOp::Ne) && literal == Some(0)
            || op == BinOp::Ge && literal.is_some_and(|v| v > 0)
        {
            if let Some(local) = self.measured_sequence(candidate, Name::of("len"))? {
                return Ok(Some(Guard { local, bound: None, measure: Measure::Length, target }));
            }
        }
        let Some(local) = self.measure_local(candidate)? else { return Ok(None) };
        let ty = self.checked_local_ty(local)?;
        let view = self.view(ty);
        let base = if let TyView::Pat(t, _) = view { self.view(t) } else { view };
        if !matches!(base, TyView::Uint(_)) { return Ok(None) }
        let bound = if literal.is_some() {
            None
        } else if let Some(p) = self.measure_local(limit)? {
            let ty = self.checked_local_ty(p)?;
            let view = self.view(ty);
            let other = if let TyView::Pat(t, _) = view { self.view(t) } else { view };
            if base != other { return Ok(None) }
            Some(p)
        } else if let Some(p) = self.measured_sequence(limit, Name::of("len"))? {
            Some(p)
        } else {
            return Ok(None);
        };
        if bound == Some(local) { return Ok(None) }
        let measure = if matches!(op, BinOp::Lt | BinOp::Le) {
            Measure::Up { strict: op == BinOp::Lt }
        } else if matches!(op, BinOp::Gt | BinOp::Ge) || op == BinOp::Ne && literal == Some(0) {
            Measure::Down { strict: op != BinOp::Ge, to_zero: op != BinOp::Ge && literal == Some(0) }
        } else {
            return Ok(None);
        };
        Ok(Some(Guard { local, bound, measure, target }))
    }

    pub(in crate::rules) fn monotone_while(&mut self, loop_id: ExprId, body: ExprId) -> Result<bool, Stop> {
        let node = self.loop_inner(body)?;
        let (condition, iteration) = if let Expr::If { cond, then, else_: Some(exit) } = node
            && matches!(self.loop_inner(exit)?, Expr::Break { target, value: None } if target == loop_id)
        {
            (cond, then)
        } else if let Expr::Block { stmts, .. } = node
            && let Some(&first) = self.body.stmt_list(stmts)?.first()
            && let Stmt::Expr { expr, .. } = self.body.stmt(first)?
            && let Expr::If { cond, then, else_: None } = self.loop_inner(expr)?
            && matches!(self.loop_inner(then)?, Expr::Break { target, value: None } if target == loop_id)
            && let Expr::Unary { op: UnOp::Not, operand } = self.body.expr(self.unparen(cond)?)?
        {
            (operand, body)
        } else {
            return Ok(false);
        };
        let condition = self.body.expr(self.unparen(condition)?)?;
        if let Expr::Unary { op: UnOp::Not, operand } = condition
            && let Some(local) = self.measured_sequence(operand, Name::of("is_empty"))?
        {
            return self.back_edges(iteration, Guard { target: loop_id, local, bound: None, measure: Measure::Length });
        }
        let Expr::Binary { op, lhs, rhs } = condition else { return Ok(false) };
        if let Some(guard) = self.comparison_guard(loop_id, lhs, rhs, op)?
            && self.back_edges(iteration, guard)?
        {
            return Ok(true);
        }
        // Both operands may be locals. The left one may be the invariant.
        let reverse = match op {
            BinOp::Gt => BinOp::Lt,
            BinOp::Ge => BinOp::Le,
            BinOp::Lt => BinOp::Gt,
            BinOp::Le => BinOp::Ge,
            BinOp::Ne => BinOp::Ne,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Eq |
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::And | BinOp::Or |
            BinOp::Shl | BinOp::Shr => return Ok(false),
        };
        let Some(guard) = self.comparison_guard(loop_id, rhs, lhs, reverse)? else { return Ok(false) };
        self.back_edges(iteration, guard)
    }

    fn split_tail(&mut self, e: ExprId, local: PatId) -> Result<bool, Stop> {
        let call = self.unparen(e)?;
        let Expr::MethodCall { receiver, name, args, .. } = self.body.expr(call)?
            else { return Ok(false) };
        if self.measure_local(receiver)? != Some(local) { return Ok(false) }
        let &[k] = self.body.expr_list(args)? else { return Ok(false) };
        Ok(name == Name::of("split_at") && self.measure_literal(k)?.is_some_and(|n| n > 0)
            && self.monotone_method(call, receiver, name, Measure::Length)?)
    }

    pub(super) fn shrinking_suffix(&mut self, rhs: ExprId, local: PatId) -> Result<bool, Stop> {
        let plain = self.unparen(rhs)?;
        // Either suffix form may be reborrowed to the same slice type.
        // An overloaded deref could return an unrelated slice.
        for expr in [rhs, plain] {
            for i in self.adjust.rows_rev(expr) {
                let (_, kind, _) = self.adjust.get(i).ok_or(TABLE_LIMIT)?;
                if !matches!(kind, AdjustKind::Deref { overloaded: None }
                    | AdjustKind::Borrow { raw: false, .. })
                {
                    return Ok(false);
                }
            }
        }
        let rhs = self.body.expr(plain)?;
        if let Expr::TupleField { base, index: 1 } = rhs {
            return self.split_tail(base, local);
        }
        let Expr::Ref { operand, .. } = rhs else { return Ok(false) };
        let Expr::Index { base, index } = self.body.expr(self.unparen(operand)?)? else { return Ok(false) };
        let Expr::Struct { path, fields, base: StructBase::None } = self.body.expr(self.unparen(index)?)?
            else { return Ok(false) };
        let &[start] = self.body.field_init_list(fields)? else { return Ok(false) };
        Ok(self.measure_local(base)? == Some(local)
            && self.body.path(path)?.lang == Some(LangItem::RangeFrom)
            && start.name == Name::of("start")
            && self.measure_literal(start.expr)?.is_some_and(|k| k > 0))
    }

    fn monotone_step(&mut self, guard: Guard, flow: Flow, compound: Option<BinOp>, rhs: ExprId) -> Result<bool, Stop> {
        if matches!(guard.measure, Measure::Length) {
            return Ok(compound.is_none() && self.shrinking_suffix(rhs, guard.local)?);
        }
        let call = self.unparen(rhs)?;
        let value = self.body.expr(call)?;
        let (op, delta) = if let Some(op) = compound {
            (op, rhs)
        } else if let Expr::Binary { op, lhs, rhs } = value
            && self.measure_local(lhs)? == Some(guard.local)
        {
            (op, rhs)
        } else if let Expr::MethodCall { receiver, name, args, .. } = value
            && self.measure_local(receiver)? == Some(guard.local)
            && let &[arg] = self.body.expr_list(args)?
            && let Some(k) = self.measure_literal(arg)?
        {
            let (strict, saturating, wrapping) = match guard.measure {
                Measure::Up { strict } => (strict, Name::of("saturating_add"), Name::of("wrapping_add")),
                Measure::Down { strict, .. } => (strict, Name::of("saturating_sub"), Name::of("wrapping_sub")),
                Measure::Length => return Ok(false),
            };
            return Ok(strict && flow == Flow::Initial
                && (name == saturating && k > 0 || name == wrapping && k == 1)
                && self.monotone_method(call, receiver, name, guard.measure)?);
        } else {
            return Ok(false);
        };
        let Some(k) = self.measure_literal(delta)? else { return Ok(false) };
        Ok(match guard.measure {
            Measure::Up { .. } => op == BinOp::Add && k > 0,
            Measure::Down { to_zero, .. } => op == BinOp::Sub && k > 0
                || to_zero && (op == BinOp::Shr && k > 0 || op == BinOp::Div && k >= 2),
            Measure::Length => false,
        })
    }

    fn back_edges(&mut self, iteration: ExprId, guard: Guard) -> Result<bool, Stop> {
        let mut stack = crate::scratch_vec::<ExprId>(self.alloc);
        let mut walk = Walk {
            guard, stack: &mut stack,
            remaining: self.body.nodes().saturating_mul(4).saturating_add(64),
        };
        Ok(matches!(self.loop_flow(iteration, Flow::Initial, &mut walk, 64)?, Flow::Stepped | Flow::Exit))
    }

    // A ref mut pattern creates a writable alias without an Expr::Ref. Check the
    // complete pattern before trusting a step, even in nested expressions.
    fn borrows_in_pattern(&self, pat: PatId, walk: &mut Walk<'_>) -> Result<bool, Stop> {
        let mut pending = crate::scratch_vec(self.alloc);
        let mut next = Some(pat);
        while let Some(p) = next {
            walk.visit()?;
            if matches!(self.body.pat(p)?, Pat::Bind { ann, .. } if ann.by_ref == Some(Mutbl::Mut)) {
                return Ok(true);
            }
            self.pat_children(p, &mut pending)?;
            next = pending.pop();
        }
        Ok(false)
    }

    fn mentions_guard(&self, init: ExprId, walk: &mut Walk<'_>) -> Result<bool, Stop> {
        let mut pending = crate::scratch_vec(self.alloc);
        let mut next = Some(init);
        while let Some(e) = next {
            walk.visit()?;
            let node = self.body.expr(e)?;
            if let Expr::Local(p) = node && (p == walk.guard.local || Some(p) == walk.guard.bound) {
                return Ok(true);
            }
            self.body.children(node, &mut pending, self.alloc)?;
            next = pending.pop();
        }
        Ok(false)
    }

    fn aliases_guard(&self, node: Expr, walk: &mut Walk<'_>) -> Result<bool, Stop> {
        if let Expr::Match { scrutinee, arms } = node {
            for arm in self.body.arm_list(arms)? {
                if self.borrows_in_pattern(arm.pat, walk)? {
                    return self.mentions_guard(scrutinee, walk);
                }
            }
        } else if let Expr::Let { pat, init } = node {
            return Ok(self.borrows_in_pattern(pat, walk)? && self.mentions_guard(init, walk)?);
        } else if let Expr::Block { stmts, .. } | Expr::ConstBlock { stmts, .. } = node {
            for &s in self.body.stmt_list(stmts)? {
                if let Stmt::Let { pat, init: Some(init), .. } = self.body.stmt(s)?
                    && self.borrows_in_pattern(pat, walk)? && self.mentions_guard(init, walk)?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    // Expressions outside the statement grammar cannot justify progress. Still
    // inspect their children for hidden writes, escaping borrows and jumps.
    fn stable(&mut self, e: ExprId, walk: &mut Walk<'_>) -> Result<bool, Stop> {
        let guard = walk.guard;
        walk.stack.clear();
        let mut next = Some(e);
        while let Some(id) = next {
            walk.visit()?;
            let node = self.body.expr(id)?;
            if self.aliases_guard(node, walk)? { return Ok(false) }
            if matches!(node, Expr::Continue { .. } | Expr::Break { .. } | Expr::Asm { .. }
                | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::OutRef { .. })
            {
                return Ok(false);
            }
            // Even &raw const can be cast back to a writable pointer.
            if let Expr::Ref { operand, mutbl: Mutbl::Mut } | Expr::RawRef { operand, .. } = node {
                let local = self.measure_local(operand)?;
                if local.is_none() || local == Some(guard.local) || local == guard.bound {
                    return Ok(false);
                }
            }
            if let Expr::MethodCall { receiver, name, args, .. } = node
                && let Some(p) = self.measure_local(receiver)?
                && (p == guard.local || Some(p) == guard.bound)
                && (args.len != 0 || name != Name::of("len") && name != Name::of("is_empty")
                    || !self.monotone_method(id, receiver, name, Measure::Length)?)
            {
                return Ok(false);
            }
            self.body.children(node, walk.stack, self.alloc)?;
            next = walk.stack.pop();
        }
        Ok(true)
    }

    // A successful checked operation or split must feed the next assignment.
    // The failure arm must leave the loop without taking another back edge.
    fn progress_binding(&mut self, guard: Guard, pat: PatId, init: ExprId, exit: Option<ExprId>) -> Result<Option<PatId>, Stop> {
        let mut pattern = self.body.pat(pat)?;
        if let Some(exit) = exit {
            let call = self.unparen(init)?;
            let Expr::MethodCall { receiver, name, args, .. } = self.body.expr(call)?
                else { return Ok(None) };
            if self.measure_local(receiver)? != Some(guard.local) { return Ok(None) }
            if !matches!(self.loop_inner(exit)?, Expr::Break { target, value: None } if target == guard.target) {
                return Ok(None);
            }
            let Pat::TupleStruct { elems, rest: None, .. } = pattern else { return Ok(None) };
            if !self.option_pattern(pat, LangItem::OptionSome)?
                || !self.monotone_method(call, receiver, name, guard.measure)?
            {
                return Ok(None);
            }
            let &[value] = self.body.pat_list(elems)? else { return Ok(None) };
            pattern = self.body.pat(value)?;
            let checked = match guard.measure {
                Measure::Up { .. } => Some(Name::of("checked_add")),
                Measure::Down { .. } => Some(Name::of("checked_sub")),
                Measure::Length => None,
            };
            if let Some(method) = checked {
                let &[k] = self.body.expr_list(args)? else { return Ok(None) };
                return Ok((name == method && self.measure_literal(k)?.is_some_and(|n| n > 0)
                    && matches!(pattern, Pat::Bind { sub: None, .. })).then_some(value));
            }
            if name != Name::of("split_first") || args.len != 0 { return Ok(None) }
        } else if !matches!(guard.measure, Measure::Length) || !self.split_tail(init, guard.local)? {
            return Ok(None);
        }
        let Pat::Tuple { elems, rest: None } = pattern else { return Ok(None) };
        let &[_, tail] = self.body.pat_list(elems)? else { return Ok(None) };
        Ok(matches!(self.body.pat(tail)?, Pat::Bind { sub: None, .. }).then_some(tail))
    }

    fn loop_flow(&mut self, id: ExprId, mut flow: Flow, walk: &mut Walk<'_>, depth: u8) -> Result<Flow, Stop> {
        walk.visit()?;
        let depth = depth.checked_sub(1).ok_or(CheckError::Limit(Limit::Frames))?;
        let guard = walk.guard;
        let node = self.body.expr(self.unparen(id)?)?;
        if let Expr::Block { stmts, tail, .. } = node {
            if self.aliases_guard(node, walk)? { return Ok(Flow::Invalid) }
            let mut pending = None;
            for &s in self.body.stmt_list(stmts)? {
                if matches!(flow, Flow::Invalid | Flow::Exit) { return Ok(flow) }
                match self.body.stmt(s)? {
                    Stmt::Item => {}
                    Stmt::Let { pat, init, else_, .. } => {
                        pending = None;
                        if let Some(e) = init {
                            pending = self.progress_binding(guard, pat, e, else_)?;
                            if pending.is_none() && (else_.is_some() || !self.stable(e, walk)?) {
                                return Ok(Flow::Invalid);
                            }
                        }
                    }
                    Stmt::Expr { expr, .. } => {
                        if let Some(p) = pending.take()
                            && self.assigns_progress(expr, guard.local, p)?
                        {
                            flow = Flow::Stepped;
                        } else {
                            flow = self.loop_flow(expr, flow, walk, depth)?;
                        }
                    }
                }
            }
            if let Some(e) = tail && !matches!(flow, Flow::Invalid | Flow::Exit) {
                if let Some(p) = pending && self.assigns_progress(e, guard.local, p)? {
                    return Ok(Flow::Stepped);
                }
                return self.loop_flow(e, flow, walk, depth);
            }
            return Ok(flow);
        }
        if let Expr::If { cond, then, else_ } = node {
            if !self.stable(cond, walk)? { return Ok(Flow::Invalid) }
            let yes = self.loop_flow(then, flow, walk, depth)?;
            let no = if let Some(e) = else_ { self.loop_flow(e, flow, walk, depth)? } else { flow };
            return Ok(yes.join(no));
        }
        if let Expr::Match { scrutinee, arms } = node {
            if self.aliases_guard(node, walk)? || !self.stable(scrutinee, walk)? { return Ok(Flow::Invalid) }
            let mut joined = Flow::Exit;
            for arm in self.body.arm_list(arms)? {
                if let Some(g) = arm.guard && !self.stable(g, walk)? { return Ok(Flow::Invalid) }
                joined = joined.join(self.loop_flow(arm.body, flow, walk, depth)?);
            }
            return Ok(joined);
        }
        if let Expr::Continue { target } = node {
            return Ok(if target == guard.target && flow == Flow::Stepped { Flow::Exit } else { Flow::Invalid });
        }
        if matches!(node, Expr::Break { value: None, target } if target == guard.target) {
            return Ok(Flow::Exit);
        }
        if let Expr::Return { value } = node {
            if let Some(v) = value && !self.stable(v, walk)? { return Ok(Flow::Invalid) }
            return Ok(Flow::Exit);
        }
        if let Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } = node {
            let Some(p) = self.measure_local(lhs)? else { return Ok(Flow::Invalid) };
            if Some(p) == guard.bound { return Ok(Flow::Invalid) }
            if p == guard.local {
                let op = if let Expr::AssignOp { op, .. } = node { Some(op) } else { None };
                return Ok(if self.monotone_step(guard, flow, op, rhs)? { Flow::Stepped } else { Flow::Invalid });
            }
            return Ok(if self.stable(rhs, walk)? { flow } else { Flow::Invalid });
        }
        Ok(if self.stable(id, walk)? { flow } else { Flow::Invalid })
    }

    fn assigns_progress(&self, id: ExprId, local: PatId, pending: PatId) -> Result<bool, Stop> {
        let Expr::Assign { lhs, rhs } = self.body.expr(self.unparen(id)?)? else { return Ok(false) };
        Ok(self.measure_local(lhs)? == Some(local) && self.measure_local(rhs)? == Some(pending))
    }
}

struct Walk<'a> {
    guard: Guard,
    stack: &'a mut Vec<ExprId>,
    remaining: usize,
}

impl Walk<'_> {
    fn visit(&mut self) -> Result<(), Stop> {
        self.remaining = self.remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
        Ok(())
    }
}
