//! Trait-shape dependencies for the instance key, gathered before codegen.

use core::alloc::Allocator;

use blaze_typeck::{
    AdjustKind, AdtKind, BodyView, Checked, Expr, ExprId, ItemKey, List, PNode, PTy,
};

use crate::checked_lookup::adjustments;
use crate::layout::{LayoutCx, Layouts};
use crate::vtable::{ObjectRead, Shape, Upcast, VtableError, Word};
use crate::{Adts, BuildError, Subst, ground, ground_own};

pub(crate) fn read<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Vec<ObjectRead, A>, BuildError> {
    let callee_by_expr = index_callees(body.exprs.len(), checked.callees.column::<0>(), alloc)?;
    let mut reads = Reads {
        body,
        checked,
        callee_by_expr,
        subst,
        adts,
        layouts: Layouts::new_in(alloc),
        alloc,
    };
    let mut out = Vec::new_in(alloc);
    for (index, &expr) in body.exprs.iter().enumerate() {
        let expression = ExprId(u32::try_from(index).map_err(|_| malformed("an expression index beyond u32"))?);
        if let Some((method, self_ty)) = reads.call(expr, expression)? {
            if let Some(row) = reads.method_slot(expression, method, self_ty)? {
                out.push(row);
            }
        }
        let mut previous = None;
        for (kind, target) in adjustments(checked, expression).iter() {
            let before = previous.map_or_else(|| reads.expr_ty(expression), Ok)?;
            previous = Some(target);
            match kind {
                AdjustKind::Deref { overloaded: Some(m) } => {
                    let self_ty = reads.ground(before)?;
                    if let Some(method) = adts.deref_fn(m) {
                        if let Some(row) = reads.method_slot(expression, method, self_ty)? {
                            out.push(row);
                        }
                    }
                }
                AdjustKind::Unsize => {
                    let from = reads.ground(before)?;
                    let to = reads.ground(target)?;
                    if let Some(row) = reads.upcast(expression, from, to)? {
                        out.push(row);
                    }
                }
                AdjustKind::Deref { overloaded: None } | AdjustKind::NeverToAny
                | AdjustKind::Borrow { .. } | AdjustKind::ReifyFnPointer
                | AdjustKind::ClosureFnPointer | AdjustKind::UnsafeFnPointer
                | AdjustKind::MutToConstPointer | AdjustKind::UnionInject { .. }
                | AdjustKind::UnionWiden | AdjustKind::RecordProject | AdjustKind::UniformityWiden => {}
            }
        }
    }
    Ok(out)
}

struct Reads<'b, 'v, 'c, 'g, 's, 't, A: Allocator + Copy> {
    body: &'b BodyView<'v>,
    checked: &'b Checked<'c>,
    callee_by_expr: Vec<usize, A>,
    subst: &'g mut Subst<'s, 't>,
    adts: &'b dyn Adts,
    layouts: Layouts<A>,
    alloc: A,
}

fn malformed(what: &'static str) -> BuildError {
    BuildError::Malformed { what }
}

/// Keep the first row per expression and reject rows outside this body.
fn index_callees<A: Allocator>(count: usize, expressions: &[ExprId], alloc: A) -> Result<Vec<usize, A>, BuildError> {
    let mut rows = Vec::new_in(alloc);
    if !expressions.is_empty() {
        rows.resize(count, usize::MAX);
        for (at, &expr) in expressions.iter().enumerate() {
            let slot = rows.get_mut(expr.ix()).ok_or(malformed("a checked callee outside its body"))?;
            if *slot == usize::MAX {
                *slot = at;
            }
        }
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;

    #[test]
    fn only_in_body_callees_can_enter_the_index() {
        let ids = [ExprId(1), ExprId(1), ExprId(2)];
        let rows = index_callees(3, &ids, TestHeap).unwrap();
        assert_eq!(&rows[..], &[usize::MAX, 0, 2]);
        assert!(matches!(index_callees(2, &ids, TestHeap), Err(BuildError::Malformed { .. })));
        assert!(index_callees(0, &[ExprId(0)], TestHeap).is_err());
        assert!(index_callees(0, &[], TestHeap).unwrap().is_empty());
    }
}

impl<A: Allocator + Copy> Reads<'_, '_, '_, '_, '_, '_, A> {
    fn expr_ty(&self, expr: ExprId) -> Result<PTy, BuildError> {
        self.checked
            .expr_ty
            .get(expr.ix())
            .copied()
            .ok_or(malformed("an expression without a checked type"))
    }

    fn ground(&mut self, ty: PTy) -> Result<PTy, BuildError> {
        ground_own(
            self.checked.types.view(),
            ty,
            self.subst.args,
            self.body,
            self.subst.ground,
            self.subst.scratch,
            self.adts.facts(),
        )
    }

    fn call(&mut self, expr: Expr, id: ExprId) -> Result<Option<(ItemKey, PTy)>, BuildError> {
        if let Expr::Call { callee, .. } = expr {
            let ty = adjustments(self.checked, callee)
                .last()
                .map_or_else(|| self.expr_ty(callee), |(_, ty)| Ok(ty))?;
            if let PNode::FnDef(item, args) = self
                .checked
                .types
                .view()
                .node(ty)
                .map_err(|_| malformed("a callee outside the checked type table"))?
            {
                return self.first_arg(item, args);
            }
        } else if !matches!(expr, Expr::MethodCall { .. }) {
            return Ok(None);
        }
        let Some(at) = self
            .callee_by_expr
            .get(id.ix())
            .copied()
            .filter(|&row| row != usize::MAX)
        else {
            return if matches!(expr, Expr::MethodCall { .. }) {
                Err(malformed("a method call without a checked callee"))
            } else {
                Ok(None)
            };
        };
        let (&item, &args) = self.checked.callees.column::<1>().get(at)
            .zip(self.checked.callees.column::<2>().get(at))
            .ok_or(malformed("an incomplete checked callee row"))?;
        self.first_arg(item, args)
    }

    fn first_arg(
        &mut self,
        item: ItemKey,
        args: List,
    ) -> Result<Option<(ItemKey, PTy)>, BuildError> {
        let first = self
            .checked
            .types
            .view()
            .list(args)
            .map_err(|_| malformed("a callee argument list outside the checked type table"))?
            .first()
            .copied();
        first.map(|ty| self.ground(ty).map(|ground| (item, ground))).transpose()
    }

    fn node(&self, ty: PTy) -> Result<PNode, BuildError> {
        self.subst.ground.view().node(ty).map_err(|_| malformed("a type outside the ground table"))
    }

    fn principal(&self, ty: PTy) -> Result<Option<ItemKey>, BuildError> {
        let PNode::Dynamic(predicates) = self.node(ty)? else { return Ok(None) };
        let first = self
            .subst
            .ground
            .view()
            .list(predicates)
            .map_err(|_| malformed("a trait object's predicates outside the ground table"))?
            .first()
            .copied()
            .ok_or(malformed("a trait object without predicates"))?;
        let PNode::ExTrait(key, _) = self.node(first)? else { return Ok(None) };
        Ok(Some(key))
    }

    fn shape(&self, expr: ExprId, principal: ItemKey) -> Result<Shape<'_>, BuildError> {
        Shape::of(principal, |t| self.adts.object_trait(t), self.subst.scratch)
            .map_err(|error| BuildError::Vtable { at: Some(expr), error })
    }

    fn method_slot(
        &self,
        expr: ExprId,
        method: ItemKey,
        receiver: PTy,
    ) -> Result<Option<ObjectRead>, BuildError> {
        let Some(principal) = self.principal(receiver)? else { return Ok(None) };
        let shape = self.shape(expr, principal)?;
        if let Some(slot) = shape.slot(method) {
            return Ok(Some(ObjectRead::Call { principal, method, slot }));
        }
        let traits =
            shape.prefix.iter().copied().chain(shape.words.iter().filter_map(|word| match word {
                Word::Super { trait_, .. } => Some(*trait_),
                Word::Method { .. } => None,
            }));
        for trait_ in traits {
            let row = self.adts.object_trait(trait_).ok_or(BuildError::Vtable {
                at: Some(expr),
                error: VtableError::NoTrait(trait_),
            })?;
            if row.methods.iter().any(|row| row.item == method) {
                return Err(BuildError::Unsupported {
                    expr,
                    what: "a trait-object method without a vtable slot",
                });
            }
        }
        Ok(None)
    }

    fn upcast(
        &mut self,
        expr: ExprId,
        mut from: PTy,
        mut to: PTy,
    ) -> Result<Option<ObjectRead>, BuildError> {
        let mut pointee = false;
        for _ in 0..16 {
            if from == to {
                return Ok(None);
            }
            match (self.node(from)?, self.node(to)?) {
                (PNode::Dynamic(_), PNode::Dynamic(_)) if pointee => {
                    let (Some(a), Some(b)) = (self.principal(from)?, self.principal(to)?) else {
                        return Ok(None);
                    };
                    if a == b {
                        return Ok(None);
                    }
                    let slot = match self.shape(expr, a)?.upcast(b) {
                        Some(Upcast::Prefix) => None,
                        Some(Upcast::Load(slot)) => Some(slot),
                        None => {
                            return Err(malformed("an upcast to a trait that is not a supertrait"));
                        }
                    };
                    return Ok(Some(ObjectRead::Upcast { from: a, to: b, slot }));
                }
                (PNode::Ref(_, a) | PNode::Ptr(_, a), PNode::Ref(_, b) | PNode::Ptr(_, b))
                    if !pointee =>
                {
                    from = a;
                    to = b;
                    pointee = true;
                }
                (PNode::Pat(a, _), PNode::Pat(b, _)) if !pointee => {
                    from = a;
                    to = b;
                }
                (PNode::Adt(a, _), PNode::Adt(b, _)) if a == b => {
                    let adt = self.adts.adt(a).ok_or(BuildError::NoAdt { adt: a })?;
                    if adt.kind != AdtKind::Struct {
                        return Err(BuildError::Unsupported {
                            expr,
                            what: "an object upcast through a non-struct ADT",
                        });
                    }
                    let (a, b) = self.unsized_fields(expr, from, to, pointee)?;
                    from = a;
                    to = b;
                }
                (PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
                | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
                | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_), _) => {
                    if pointee {
                        return Ok(None);
                    }
                    return Err(BuildError::Unsupported {
                        expr,
                        what: "an unsize without a known pointee",
                    });
                }
            }
        }
        Err(BuildError::Unsupported {
            expr,
            what: "an object upcast beyond the nested struct limit",
        })
    }

    fn unsized_fields(
        &mut self,
        expr: ExprId,
        from: PTy,
        to: PTy,
        tail: bool,
    ) -> Result<(PTy, PTy), BuildError> {
        let mut a = Vec::new_in(self.alloc);
        let mut b = Vec::new_in(self.alloc);
        let mut cx = LayoutCx {
            ground: self.subst.ground,
            facts: self.adts.facts(),
            scratch: self.subst.scratch,
        };
        let layout_error = crate::shims::layout_error;
        self.layouts.field_types(from, &mut cx, &mut a).map_err(layout_error)?;
        self.layouts.field_types(to, &mut cx, &mut b).map_err(layout_error)?;
        if a.len() != b.len() {
            return Err(malformed("an unsized struct with different field counts"));
        }
        if tail {
            return a
                .last()
                .copied()
                .zip(b.last().copied())
                .ok_or(malformed("an unsized struct without a tail field"));
        }
        let mut field = None;
        for (&a, &b) in a.iter().zip(b.iter()) {
            if a == b {
                continue;
            }
            let a_id = self.layouts.of(a, &mut cx).map_err(layout_error)?;
            let b_id = self.layouts.of(b, &mut cx).map_err(layout_error)?;
            if self.layouts.get(a_id).is_zst() && self.layouts.get(b_id).is_zst() {
                continue;
            }
            if field.replace((a, b)).is_some() {
                return Err(BuildError::Unsupported {
                    expr,
                    what: "an unsizing through more than one field",
                });
            }
        }
        field.ok_or(BuildError::Unsupported { expr, what: "an unsizing through no nonzero field" })
    }
}
