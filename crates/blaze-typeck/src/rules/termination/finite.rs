//! A finite input bounds the number of successful calls to `next` only if
//! the loop cannot replace or otherwise tamper with its iterator.

use crate::body::{Expr, Pat};
use crate::diag::At;
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ExprId, LangItem, Mutbl, Name, PatId};
use crate::machine::Machine;
use crate::ty::{TyList, TyView, TypeCtx};
use crate::world::{Def, Shape, World};

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    pub(super) fn option_pattern(&mut self, pat: PatId, item: LangItem) -> Result<bool, Stop> {
        let Some(ctor @ Def::Ctor { .. }) = self.reads.lang_path(item)? else { return Ok(false) };
        Ok(self.defs.iter().rev().find(|(at, _)| *at == At::Pat(pat))
            .is_some_and(|&(_, def)| def == ctor))
    }

    // This world registers the trait operations themselves as language items.
    // Use the chosen callee for both generated paths and written calls.
    fn iterator_call(&mut self, id: ExprId, item: LangItem) -> Result<Option<ExprId>, Stop> {
        let Expr::Call { callee, args } = self.body.expr(id)? else { return Ok(None) };
        let [arg] = self.body.expr_list(args)? else { return Ok(None) };
        let Some((key, _)) = self.last_callee(id) else { return Ok(None) };
        if !matches!(self.body.expr(callee)?, Expr::Path(_))
            || self.reads.lang_path(item)? != Some(Def::Fn(key))
        {
            return Ok(None);
        }
        Ok(Some(*arg))
    }

    // A user-defined Step implementation need not advance toward the endpoint.
    fn finite_range_step(&mut self, args: TyList) -> Result<bool, Stop> {
        if self.ty.list_len(args) != 1 {
            return Ok(false);
        }
        let mut step = self.ty.list_get(args, 0);
        for _ in 0..=crate::machine::RECURSION_LIMIT {
            let view = self.view(step);
            let TyView::Pat(base, _) = view else {
                return Ok(matches!(view, TyView::Int(_) | TyView::Uint(_) | TyView::Char));
            };
            step = base;
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    fn finite_input(&mut self, init: ExprId) -> Result<bool, Stop> {
        let init = self.unparen(init)?;
        let input = self.iterator_call(init, LangItem::IntoIterIntoIter)?;
        let head = self.unparen(input.unwrap_or(init))?;
        // Virtual Soa::indices has no method item. Its checked result is
        // the same finite Range that a literal or stored range produces.
        let head_ty = self.checked_expr_ty(head)?;
        if let TyView::Adt(key, args) = self.view(head_ty)
            && self.lang(LangItem::Range)? == Some(key)
        {
            return self.finite_range_step(args);
        }
        let method = if let Expr::MethodCall { receiver, name, args, .. } = self.body.expr(head)? {
            let Some((callee, _)) = self.last_callee(head) else { return Ok(false) };
            if args.len != 0 {
                return Ok(false);
            }
            Some((receiver, name, callee))
        } else {
            None
        };
        let ty = if let Some((receiver, ..)) = method {
            self.checked_expr_ty(receiver)?
        } else {
            head_ty
        };
        if let TyView::Adt(key, args) = self.view(ty) {
            if method.is_some() {
                return Ok(false);
            }
            // RangeInclusive has a constructor lang item, not a separate
            // type item. Its declared result identifies even a stored range.
            let Some(Def::Fn(new)) = self.reads.lang_path(LangItem::RangeInclusiveNew)? else {
                return Ok(false);
            };
            let Some(sig) = self.reads.fn_sig(new)? else { return Ok(false) };
            return Ok(matches!(sig.types.node(sig.output)?, crate::PNode::Adt(adt, _) if adt == key)
                && self.finite_range_step(args)?);
        }
        let base = self.peel_refs_resolved(ty)?;
        let view = self.view(base);
        let shape = if matches!(view, TyView::Slice(_)) {
            Shape::Slice
        } else if matches!(view, TyView::Array(..)) {
            Shape::Array
        } else if matches!(view, TyView::Str) {
            Shape::Str
        } else {
            return Ok(false);
        };
        let Some((_, name, callee)) = method else { return Ok(input.is_some()) };
        if self.reads.lang_path(LangItem::IntoIterIntoIter)? == Some(Def::Fn(callee)) {
            return Ok(true);
        }
        if ![Name::of("iter"), Name::of("iter_mut"), Name::of("bytes"),
            Name::of("chars"), Name::of("indices")].contains(&name)
        {
            return Ok(false);
        }
        // Array method lookup can unsize to a slice. An extension trait
        // with the same spelling never appears in either inherent bucket.
        Ok(self.reads.inherent(shape, name)?.iter().any(|item| item.item == callee)
            || shape == Shape::Array
                && self.reads.inherent(Shape::Slice, name)?.iter().any(|item| item.item == callee))
    }

    pub(in crate::rules) fn finite_for(
        &mut self,
        loop_id: ExprId,
        body: ExprId,
        binding: Option<(PatId, ExprId)>,
    ) -> Result<bool, Stop> {
        let tree = self.body;
        let Some((iter, init)) = binding else { return Ok(false) };
        let Expr::Match { scrutinee, arms } = self.loop_inner(body)? else { return Ok(false) };
        let Some(borrow) = self.iterator_call(scrutinee, LangItem::IteratorNext)? else {
            return Ok(false);
        };
        let Expr::Ref { mutbl: Mutbl::Mut, operand } = tree.expr(borrow)? else { return Ok(false) };
        if self.measure_local(operand)? != Some(iter)
            || !matches!(tree.pat(iter)?, Pat::Bind { sub: None, ann, .. } if ann.by_ref.is_none())
        {
            return Ok(false);
        }

        let [first, second] = tree.arm_list(arms)? else { return Ok(false) };
        let (none, some) = if self.option_pattern(first.pat, LangItem::OptionNone)? {
            (first, second)
        } else if self.option_pattern(second.pat, LangItem::OptionNone)? {
            (second, first)
        } else {
            return Ok(false);
        };
        if none.guard.is_some() || some.guard.is_some()
            || !matches!(self.loop_inner(none.body)?, Expr::Break { target, value: None } if target == loop_id)
        {
            return Ok(false);
        }
        let pattern = tree.pat(some.pat)?;
        if let Pat::TupleStruct { .. } = pattern {
            if !self.option_pattern(some.pat, LangItem::OptionSome)? {
                return Ok(false);
            }
        } else if !matches!(pattern, Pat::Wild) || first != none {
            return Ok(false);
        }
        if !self.finite_input(init)? {
            return Ok(false);
        }

        // A hygienic iterator is never mentioned in the user's arm. Reject
        // even indirect uses (captures, method receivers, aliases) there.
        let alloc = self.alloc;
        let mut stack = crate::scratch_vec::<ExprId>(alloc);
        with alloc = alloc { stack.try_push(some.body) }.map_err(|r| table_alloc(r.why))?;
        let mut remaining = tree.exprs.len().saturating_mul(4).saturating_add(64);
        while let Some(id) = stack.pop() {
            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            let node = tree.expr(id)?;
            if node == Expr::Local(iter) {
                return Ok(false);
            }
            tree.children(node, &mut stack, alloc)?;
            if stack.len() > remaining {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
        }
        Ok(true)
    }
}
