//! A recursive argument must decrease relative to the caller's *entry* parameter.
//! Follow only single definitions rooted in an unchanged parameter, so a value
//! retained across a back edge still denotes the same expression.
#![blaze::sans_io]

use blaze_air::{
    AirBodyView, BinOp, Block, Local, LocalKind, Operand, PortableTy, Proj,
    StmtKind, UnOp, Unwind, Value, air_stmt_succs,
};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

use super::air::{LocalSummary, length_root, local, rows, scalar, shrink_amount, unsigned_width};
use super::{EffectFacts, Exit, Reachable, Step};
use crate::guard;

const MAX_CHAIN: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Metric {
    Integer(Local),
    Length(Local),
}

#[derive(Clone, Copy)]
enum Incoming {
    Unseen,
    Unique { source: usize, switch: Option<(Block, Block)> },
    Ambiguous,
}

#[blaze::linear]
pub(super) struct RecursionCtx<'a> {
    body: AirBodyView<'a>,
    ssa: &'a [Option<Option<Value>>],
    summary: &'a [LocalSummary],
    incoming: Vec<Incoming>,
}

impl DropWith<Alloc<'_>> for RecursionCtx<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.incoming.drop_with(alloc);
    }
}

impl<'a> RecursionCtx<'a> {
    pub(super) fn new<F: EffectFacts>(
        body: AirBodyView<'a>, ssa: &'a [Option<Option<Value>>], cfg: &Reachable,
        summary: &'a [LocalSummary],
    ) -> Step<Self, F> using alloc: Alloc<'_> {
        let Ok(incoming) = Vec::try_from_elem(Incoming::Unseen, body.blocks.len()) else {
            return Err(Exit::LIMIT);
        };
        let mut incoming = guard(incoming, alloc);
        for (source, &reachable) in cfg.reachable.iter().enumerate() {
            if !reachable {
                continue;
            }
            let statements = rows(body, source).ok_or(Exit::LIMIT)?;
            let term = statements.last().ok_or(Exit::LIMIT)?.kind;
            let switch = if let StmtKind::SwitchInt { cases, otherwise, .. } = term {
                let cases = body.cases.get(cases.range()).ok_or(Exit::LIMIT)?;
                let target = |bits| cases.iter().find(|c| c.value == bits).map_or(otherwise, |c| c.target);
                Some((target(0), target(1)))
            } else {
                None
            };
            let mut valid = true;
            let mut visit = |to: Block, deferred: bool| {
                let Some(slot) = incoming.get_mut(to.index()) else {
                    valid = false;
                    return;
                };
                // A defer can execute before the terminator established its guard.
                *slot = if !deferred && matches!(*slot, Incoming::Unseen) {
                    Incoming::Unique { source, switch }
                } else {
                    Incoming::Ambiguous
                };
            };
            for row in statements {
                if let StmtKind::Defer(to) = row.kind {
                    visit(to, true);
                }
            }
            if let Some(chosen) = *cfg.selected.get(source).ok_or(Exit::LIMIT)? {
                visit(chosen, false);
            } else {
                air_stmt_succs(body.cases, term, |id, _| visit(Block(id), false));
            }
            if !valid {
                return Err(Exit::LIMIT);
            }
        }
        Ok(Self {
            body,
            ssa,
            summary,
            incoming: LinearGuard::dismiss(incoming),
        })
    }

    fn definition(&self, root: Local) -> Option<Value> {
        self.ssa.get(root.index()).copied().flatten().flatten()
    }

    fn source(&self, mut op: Operand) -> Option<Operand> {
        for _ in 0..MAX_CHAIN {
            let Some(root) = local(self.body, op) else { return Some(op) };
            let Some(Value::Use(inner)) = self.definition(root) else { return Some(op) };
            op = inner;
        }
        None
    }

    fn metric(&self, op: Operand) -> Option<Metric> {
        let root = local(self.body, self.source(op)?)?;
        if matches!(self.body.locals.get(root.index())?.kind, LocalKind::Param(_)) {
            return Some(Metric::Integer(root));
        }
        let value = self.definition(root)?;
        if let Value::Len(p) = value {
            return length_root(self.body, p).map(Metric::Length);
        }
        let Value::Unary { op: UnOp::PtrMetadata, operand } = value else { return None };
        local(self.body, self.source(operand)?).map(Metric::Length)
    }

    fn unchanged(&self, root: Local) -> bool {
        self.summary.get(root.index()).is_some_and(|info| !info.written && !info.escaped)
    }

    fn structural(&self, mut op: Operand, target: u32, block: usize) -> Option<bool> {
        let mut owned = false;
        let mut indirect = false;
        for _ in 0..MAX_CHAIN {
            let (Operand::Copy(p) | Operand::Move(p)) = op else { return None };
            let place = self.body.places.get(p.index())?;
            if let Some(parent) = place.parent {
                match place.projection? {
                    // Selecting a variant keeps the same value.
                    Proj::Downcast(_) => {}
                    Proj::Field(_) | Proj::DerefBox => owned = true,
                    Proj::Deref => indirect = true,
                    Proj::Subslice { .. } => {
                        let root = place.local;
                        let decl = self.body.locals.get(root.index())?;
                        if owned || decl.kind != LocalKind::Param(target) || !self.unchanged(root) {
                            return None;
                        }
                        let amount = shrink_amount(self.body, p, root)?;
                        let ty = self.body.tys.get(self.body.places.get(parent.index())?.ty)?;
                        if let PortableTy::Array(_, len) = ty {
                            return Some(amount <= len);
                        }
                        return Some(matches!(ty, PortableTy::Slice(_) | PortableTy::ArrayGeneric(..))
                            && self.guarded(block, Metric::Length(root), u128::from(amount)));
                    }
                    Proj::Index(_) | Proj::ConstIndex { .. } | Proj::Fields(_) => return None,
                }
                op = Operand::Copy(parent);
                continue;
            }
            let root = place.local;
            let decl = self.body.locals.get(root.index())?;
            if let LocalKind::Param(index) = decl.kind {
                if index != target || !self.unchanged(root) {
                    return Some(false);
                }
                let ty = self.body.tys.get(decl.ty)?;
                return Some(owned && !indirect && !matches!(ty, PortableTy::SharedRef(_)
                    | PortableTy::MutRef(_) | PortableTy::RawConst(_) | PortableTy::RawMut(_)
                    | PortableTy::OutRef(_)));
            }
            if let Some(p) = self.summary.get(root.index())?.borrow {
                indirect = true;
                op = Operand::Copy(p);
            } else {
                let Value::Use(inner) = self.definition(root)? else { return None };
                op = inner;
            }
        }
        None
    }

    fn arithmetic(&self, op: Operand, field: u32) -> Option<(BinOp, Metric, u128)> {
        let (Operand::Copy(p) | Operand::Move(p)) = self.source(op)? else { return None };
        let place = self.body.places.get(p.index())?;
        let (op, lhs, rhs) = match self.definition(place.local)? {
            Value::Binary { op, lhs, rhs } if field == 0 && place.parent.is_none() => (op, lhs, rhs),
            Value::CheckedBinary { op, lhs, rhs }
                if place.projection == Some(Proj::Field(field))
                    && self.body.places.get(place.parent?.index())?.parent.is_none() => (op, lhs, rhs),
            Value::Binary { .. } | Value::CheckedBinary { .. } | Value::Use(_)
            | Value::RawAddress { .. } | Value::Unary { .. } | Value::Cast { .. }
            | Value::Aggregate { .. } | Value::Repeat { .. } | Value::Len(_)
            | Value::Discriminant(_) | Value::SizeOf(_) | Value::AlignOf(_)
            | Value::ThreadLocalAddr(_) | Value::OffsetOf { .. } | Value::FormatArgs { .. } => return None,
        };
        Some((op, self.metric(lhs)?, scalar(self.body, self.source(rhs)?)?))
    }

    /// The lower bound implied by taking one arm of a comparison.
    fn minimum(&self, mut on: Operand, mut truth: bool, param: Metric) -> Option<u128> {
        for _ in 0..MAX_CHAIN {
            let value = self.definition(local(self.body, on)?)?;
            if let Value::Use(inner) = value {
                on = inner;
            } else if let Value::Unary { op: UnOp::Not, operand } = value {
                on = operand;
                truth = !truth;
            } else {
                let Value::Binary { op, lhs, rhs } = value else { return None };
                let reversed = self.metric(rhs) == Some(param);
                if !reversed && self.metric(lhs) != Some(param) {
                    return None;
                }
                let k = scalar(self.body, self.source(if reversed { lhs } else { rhs })?)?;
                let comparison = (op, reversed, truth);
                if matches!(comparison,
                    (BinOp::Gt, false, true) | (BinOp::Lt, true, true)
                    | (BinOp::Le, false, false) | (BinOp::Ge, true, false)
                ) {
                    return k.checked_add(1);
                }
                if matches!(comparison,
                    (BinOp::Ge, false, true) | (BinOp::Le, true, true)
                    | (BinOp::Lt, false, false) | (BinOp::Gt, true, false)
                ) {
                    return Some(k);
                }
                if k == 0 && (truth && op == BinOp::Ne || !truth && op == BinOp::Eq) {
                    return Some(1);
                }
                return None;
            }
        }
        None
    }

    fn proven_edge(
        &self, term: StmtKind, switch: Option<(Block, Block)>, param: Metric, need: u128,
    ) -> Option<Block> {
        if let StmtKind::Assert { cond, expected, next, unwind, .. } = term {
            if unwind == Unwind::Cleanup(next) {
                return None;
            }
            if self.minimum(cond, expected, param).is_some_and(|bound| bound >= need) {
                return Some(next);
            }
            let (BinOp::Sub, root, k) = self.arithmetic(cond, 1)? else { return None };
            return (!expected && root == param && k >= need).then_some(next);
        }
        let StmtKind::SwitchInt { on, otherwise, .. } = term else { return None };
        let (zero, one) = switch?;
        if self.metric(on) == Some(param) {
            // Direct switch on the integer. Only skip an edge reached exclusively on nonzero.
            return (need == 1 && zero != otherwise).then_some(otherwise);
        }
        if zero == one {
            return None;
        }
        [true, false].into_iter().find_map(|truth| {
            (self.minimum(on, truth, param)? >= need).then_some(if truth { one } else { zero })
        })
    }

    // Only a unique incoming path can propagate a guard. Stop at joins,
    // entry, or the depth bound instead of searching the CFG at each call.
    fn guarded(&self, mut block: usize, param: Metric, need: u128) -> bool {
        for _ in 0..MAX_CHAIN {
            if block == 0 {
                return false;
            }
            let Some(&Incoming::Unique { source, switch }) = self.incoming.get(block) else {
                return false;
            };
            let Some(term) = rows(self.body, source).and_then(|s| s.last()) else {
                return false;
            };
            if self.proven_edge(term.kind, switch, param, need).is_some_and(|b| b.index() == block) {
                return true;
            }
            block = source;
        }
        false
    }
}

pub(super) fn smaller<F: EffectFacts>(
    expr: &RecursionCtx<'_>, facts: &F, block: usize, op: Operand, param: u32,
) -> Step<bool, F> {
    let body = expr.body;
    let Some((operation, Metric::Integer(root), k)) = expr.arithmetic(op, 0) else {
        return Ok(expr.structural(op, param, block) == Some(true));
    };
    let Some(width) = unsigned_width(body, facts, root) else { return Ok(false) };
    let decl = body.locals.get(root.index()).ok_or(Exit::LIMIT)?;
    if decl.kind != LocalKind::Param(param) || !expr.unchanged(root) {
        return Ok(false);
    }
    let need = match operation {
        BinOp::Sub if k > 0 => k,
        BinOp::Div if k >= 2 => 1,
        BinOp::Shr if k > 0 && k < u128::from(width) => 1,
        BinOp::Sub | BinOp::Div | BinOp::Shr | BinOp::Add | BinOp::Mul | BinOp::Rem
        | BinOp::BitXor | BinOp::BitAnd | BinOp::BitOr | BinOp::Shl | BinOp::Eq | BinOp::Lt
        | BinOp::Le | BinOp::Ne | BinOp::Ge | BinOp::Gt | BinOp::Cmp | BinOp::Offset => return Ok(false),
    };
    Ok(expr.guarded(block, Metric::Integer(root), need))
}

pub(super) fn safe_sub_assert<F: EffectFacts>(
    expr: &RecursionCtx<'_>, facts: &F, block: usize,
) -> bool {
    let body = expr.body;
    let Some(term) = rows(body, block).and_then(|s| s.last()) else { return false };
    let StmtKind::Assert { cond, expected: false, .. } = term.kind else { return false };
    let Some((BinOp::Sub, Metric::Integer(root), k)) = expr.arithmetic(cond, 1) else {
        return false;
    };
    if unsigned_width(body, facts, root).is_none() || !expr.unchanged(root) {
        return false;
    }
    expr.guarded(block, Metric::Integer(root), k)
}
