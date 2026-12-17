//! Effect rows on intrinsic operations and settled calls. A signature's single tail ranges over the
//! union of its callbacks, including any variables they forward.

use blaze_air::const_eval_seam::ConstUsingCaps;
use blaze_own::{Alloc, blaze_int::idx, cap::Vec};
use blaze_ty::effect_ty::{EffectPolyError, EffectRow, EffectRowSet, EffectSet, EffectVar};
use blaze_zir::body::{BadRow, EffectEntryKind, EffectRowRef, NameIdx, TextAt};

use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::machine::Machine;
use crate::ty::{TyView, TypeCtx};
use crate::world::World;

/// Preserve legacy packed authority alongside explicit `using` inputs when
/// CTFE projects the effect row onto its intrinsic bits.
pub fn const_using_caps(row: EffectSet, mut caps: ConstUsingCaps) -> ConstUsingCaps {
    for (bit, cap) in [
        (EffectSet::ALLOC, ConstUsingCaps::ALLOC),
        (EffectSet::FS, ConstUsingCaps::FS),
        (EffectSet::NET, ConstUsingCaps::NET),
    ] {
        if row.contains(bit) {
            caps = caps.union(cap);
        }
    }
    caps
}

#[derive(Clone, Copy)]
pub(crate) struct IndirectCall {
    pub call: crate::ExprId,
    pub enclosing_closure: Option<crate::ExprId>,
    /// Callable expression and selected autoderef step. Operators use only their method.
    pub receiver: Option<(crate::ExprId, crate::Ty)>,
    pub method: Option<crate::ItemKey>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectRowViolation {
    pub required: EffectRowSet,
    pub allowed: EffectRowSet,
}

fn subset(required: EffectRowSet, allowed: EffectRowSet) -> Result<(), EffectRowViolation> {
    if required.base().is_subset_of(allowed.base())
        && (allowed.base() == EffectSet::ALL_HOST_AND_DEVICE
            || required.vars().iter().all(|v| allowed.vars().contains(v)))
    {
        Ok(())
    } else {
        Err(EffectRowViolation { required, allowed })
    }
}

/// An unbound variable requires the same variable or a base covering every effect.
pub fn check_effect_subset(required: EffectRow, allowed: EffectRow) -> Result<(), EffectRowViolation> {
    subset(required.into(), allowed.into())
}

/// The least binding satisfying every callback. No callback leaves the tail free,
/// whereas a known pure callback binds it to the empty set.
pub fn unify_callback_row_vars(
    callee_row: EffectRow,
    callback_arg_rows: &[EffectRow],
) -> Result<Option<(EffectVar, EffectRowSet)>, EffectPolyError> {
    let EffectRow::Poly { var, .. } = callee_row else { return Ok(None) };
    if callback_arg_rows.is_empty() {
        return Ok(None);
    }
    let mut binding = EffectRowSet::PURE;
    for &row in callback_arg_rows {
        binding = binding.union(row.into())?;
    }
    Ok(Some((var, binding)))
}

/// Substitute only the bound variable. The callee's fixed effects are unconditional.
pub fn instantiate_effect_row(
    callee_row: EffectRow,
    subst: Option<(EffectVar, EffectRowSet)>,
) -> Result<EffectRowSet, EffectPolyError> {
    if let (EffectRow::Poly { base, var }, Some((key, binding))) = (callee_row, subst)
        && var == key
    {
        return binding.union(base.into());
    }
    Ok(callee_row.into())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EffectRowDecodeError {
    InvalidZir(TextAt),
    UnknownEffect(NameIdx),
    RepeatedEffect(NameIdx),
    InvalidVariable(NameIdx),
    VariableIndex { name: NameIdx, cause: blaze_own::blaze_int::Narrowed },
    MissingVariable,
    Row(EffectPolyError),
}

impl From<BadRow> for EffectRowDecodeError {
    fn from(row: BadRow) -> Self {
        Self::InvalidZir(TextAt::Row(row))
    }
}

/// Decode every tail, using the first occurrence of each name as a binder-local
/// identity. This avoids truncating a name hash or merging all tails into one.
pub fn decode_zir_effect_row(
    view: &blaze_zir::ZirBodyView<'_>,
    row: EffectRowRef,
) -> Result<EffectRowSet, EffectRowDecodeError> {
    use EffectRowDecodeError as Error;
    let mut result = EffectRowSet::PURE;
    for &node in view.rows(row.entries)? {
        let entry = view.effect_entry(node)?;
        let part = match entry.kind {
            EffectEntryKind::Concrete => {
                let word = view.name_text(entry.name).map_err(Error::InvalidZir)?.trim();
                let bit = EffectSet::from_intrinsic_word(word).ok_or(Error::UnknownEffect(entry.name))?;
                if result.base().contains(bit) {
                    return Err(Error::RepeatedEffect(entry.name));
                }
                EffectRowSet::concrete(bit)
            }
            EffectEntryKind::RowVar => {
                let name = view.name(entry.name)?;
                let first = view.names.iter().position(|&n| n == name)
                    .ok_or(Error::InvalidVariable(entry.name))?;
                let id = blaze_own::blaze_int::len32(first)
                    .map_err(|cause| Error::VariableIndex { name: entry.name, cause })?;
                EffectRowSet::poly(EffectSet::PURE, EffectVar(id))
            }
        };
        result = result.union(part).map_err(Error::Row)?;
    }
    if row.is_var && result.vars().is_empty() {
        return Err(Error::MissingVariable);
    }
    Ok(result)
}

// Each call contributes to the closure containing it. A closure contributes to
// each polymorphic call receiving it, even through a local binding. The two
// edges avoid assuming that expression IDs or walk order reflect nesting.
#[derive(Clone, Copy)]
struct Node {
    row: EffectRowSet,
    first: Option<usize>,
    charge_at: Option<(crate::ExprId, bool)>,
}

const TABLE_LIMIT: CheckError = CheckError::Limit(Limit::Table);

fn row_limit(error: EffectPolyError) -> CheckError {
    CheckError::Limit(Limit::EffectRow(error))
}

fn connect(
    nodes: &mut [Node],
    edges: &mut Vec<(usize, Option<usize>)>,
    source: usize,
    target: usize,
) -> Result<(), CheckError> using alloc: Alloc<'_> {
    let node = nodes.get_mut(source).ok_or(TABLE_LIMIT)?;
    let index = edges.len();
    edges.try_push((target, node.first)).map_err(|e| table_alloc(e.why))?;
    node.first = Some(index);
    Ok(())
}

// Every successful update adds at least one new bit or variable. Thus each
// outgoing edge is visited at most 1 + EFFECT_BITS + MAX_ROW_VARS times.
fn propagate(
    nodes: &mut [Node],
    edges: &[(usize, Option<usize>)],
) -> Result<(), CheckError> using alloc: Alloc<'_> {
    let mut pending = crate::scratch_vec(alloc);
    for (i, node) in nodes.iter().enumerate() {
        if node.first.is_some() && node.row != EffectRowSet::PURE {
            pending.try_push(i).map_err(|e| table_alloc(e.why))?;
        }
    }
    while let Some(index) = pending.pop() {
        let &Node { row, mut first, charge_at: _ } = nodes.get(index).ok_or(TABLE_LIMIT)?;
        while let Some(edge) = first {
            let &(target, next) = edges.get(edge).ok_or(TABLE_LIMIT)?;
            first = next;
            let dst = nodes.get_mut(target).ok_or(TABLE_LIMIT)?;
            let combined = dst.row.union(row).map_err(row_limit)?;
            if combined != dst.row {
                dst.row = combined;
                pending.try_push(target).map_err(|e| table_alloc(e.why))?;
            }
        }
    }
    Ok(())
}

// Every foreign invocation introduces a new binder, even if two signatures
// both number their first tail zero. Keep recursive uses of our own binder.
#[derive(Default)]
struct FreshVars {
    next: u32,
}

impl FreshVars {
    fn freshen_callee_row(
        &mut self, row: EffectRow, caller: EffectRowSet,
    ) -> Result<EffectRow, CheckError> {
        let EffectRow::Poly { base, .. } = row else { return Ok(row) };
        loop {
            let var = EffectVar(self.next);
            self.next = self.next.checked_add(1).ok_or(TABLE_LIMIT)?;
            if !caller.vars().contains(&var) {
                return Ok(EffectRow::poly(base, var));
            }
        }
    }
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    fn invocation_row(
        &mut self, item: crate::ItemKey, fresh: &mut FreshVars, allowed: EffectRowSet,
        ranked: bool, default: EffectRow,
    ) -> Result<EffectRow, Stop> {
        let row = self.reads.fn_effect_row(item)?.unwrap_or(default);
        if item != self.body.owner {
            return Ok(fresh.freshen_callee_row(row, allowed)?);
        }
        // Only direct calls outside closures participate in the descent proof.
        // Keep the owner's tail when charging an unranked recursive invocation.
        if ranked {
            return Ok(row);
        }
        let base = row.base().union(EffectSet::DIVERGE);
        Ok(match row {
            EffectRow::Concrete(_) => EffectRow::concrete(base),
            EffectRow::Poly { var, .. } => EffectRow::poly(base, var),
        })
    }

    fn callable_bounds(&mut self, owner: crate::ItemKey, param: u32) -> Result<bool, Stop> {
        let mut traits = crate::scratch_vec(self.alloc);
        self.item_param_bound_traits(owner, param, &mut traits)?;
        self.callable_traits(&traits)
    }

    fn callable_traits(&mut self, traits: &[crate::ItemKey]) -> Result<bool, Stop> {
        for method in &super::closure::CALL_METHODS {
            if self.lang(method.trait_)?.is_some_and(|key| traits.contains(&key)) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // Instantiation can hide a declared Fn bound behind an opaque receiver.
    fn declared_callback(&mut self, item: crate::ItemKey, index: usize) -> Result<bool, Stop> {
        use crate::portable::PNode;
        let Some(sig) = self.reads.fn_sig(item)? else { return Ok(false) };
        let Some(&input) = sig.inputs.get(index) else { return Ok(false) };
        let mut ty = input;
        for _ in 0..=crate::machine::RECURSION_LIMIT {
            let node = sig.types.node(ty)?;
            if let PNode::Ref(_, inner) = node {
                ty = inner;
            } else if let PNode::Param(i) = node {
                return self.callable_bounds(item, i);
            } else {
                return Ok(false);
            }
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    fn callback_input(&mut self, ty: crate::Ty) -> Result<bool, Stop> {
        let view = self.view(ty);
        if let TyView::Param(i) = view {
            return self.callable_bounds(self.body.owner, i);
        }
        if let TyView::Dynamic(bounds) = view {
            let Some((principal, _)) = self.principal_args(bounds) else { return Ok(false) };
            let mut traits = crate::scratch_vec(self.alloc);
            with alloc = self.alloc { traits.try_push(principal) }.map_err(|e| table_alloc(e.why))?;
            self.elaborate_bound_traits(&mut traits, 0)?;
            return self.callable_traits(&traits);
        }
        Ok(matches!(view, TyView::FnPtr(..) | TyView::FnDef(..) | TyView::Closure(..)
            | TyView::ClosureOf { .. }))
    }

    fn closure_effect_node(&self, expr: crate::ExprId, count: usize) -> Result<usize, CheckError> {
        let ret = self.pending_closure(expr).and_then(|c| c.return_site)
            .ok_or(CheckError::Malformed(crate::Malformed::Expr(expr)))?;
        count.checked_add(idx(ret)).ok_or(TABLE_LIMIT)
    }

    // An indirect call and a higher-order argument have the same effect source.
    // Local closures bind a tail immediately, then supply their row via the graph.
    fn indirect_row(
        &mut self, ty: crate::Ty, count: usize, target: usize,
        nodes: &mut [Node], edges: &mut Vec<(usize, Option<usize>)>,
    ) -> Result<Option<EffectRow>, Stop> {
        let view = self.view(ty);
        if let TyView::Closure(expr, _) = view {
            let source = self.closure_effect_node(expr, count)?;
            with alloc = self.alloc { connect(nodes, edges, source, target) }?;
            return Ok(Some(EffectRow::PURE));
        }
        let ptr = if let TyView::ClosureOf { sig, .. } = view {
            sig
        } else if let TyView::FnPtr(..) = view {
            ty
        } else {
            return Ok(None);
        };
        let ptr = self.ty.shallow_resolve(ptr);
        // Unmarked pointers use FnHeader::effective_effects, unlike fn items.
        let effects = self.ty.declared_fn_effects(ptr).unwrap_or(EffectSet::HOST_ALL);
        Ok(Some(EffectRow::concrete(effects)))
    }

    fn require_effects(
        &mut self, call: crate::ExprId, required: EffectRowSet, allowed: EffectRowSet, arithmetic: bool,
    ) {
        if let Err(violation) = subset(required, allowed) {
            let missing = violation.required.base().difference(violation.allowed.base());
            let about = if arithmetic && missing.contains(EffectSet::PANIC) {
                About::Rule {
                    rule: "checked-arith-panic",
                    says: blaze_air::checked_arith::UNPROVED_ARITH_PANIC_WITNESS,
                }
            } else if let Some(&(word, _bit)) = missing.first().and_then(|i| EffectSet::WORDS.get(i)) {
                About::name(crate::Name::of(word))
            } else {
                About::Rule {
                    rule: "effect-row",
                    says: "the caller must allow the required effect variable",
                }
            };
            self.diag(DiagCode::EffectRowViolation, At::Expr(call), about);
        }
    }

    // Seed latent effects before propagating calls and checking pointer coercions.
    fn intrinsic_effect(
        &mut self, expr: crate::ExprId, effect: EffectSet, allowed: EffectRowSet,
        count: usize, nodes: &mut [Node],
    ) -> Result<(), Stop> {
        let required = EffectRowSet::concrete(effect);
        if let Some(closure) = *self.expr_closures.get(expr.ix()).ok_or(TABLE_LIMIT)? {
            let index = self.closure_effect_node(closure, count)?;
            let node = nodes.get_mut(index).ok_or(TABLE_LIMIT)?;
            node.row = node.row.union(required).map_err(row_limit)?;
        } else {
            self.require_effects(expr, required, allowed, effect == EffectSet::PANIC);
        }
        Ok(())
    }

    pub(super) fn check_effect_rows(&mut self, descent: &[super::checked_arith::StrictDecrease]) -> Result<(), Stop> {
        use crate::columns::AdjustKind;
        use crate::expr_buckets::ExprArchetype;
        let direct = self.call_sites.len();
        let count = direct.checked_add(self.indirect_calls.len()).ok_or(TABLE_LIMIT)?;
        // Only implicit operators have witnesses before the direct-call pass.
        let trapping = self.arith_policy != crate::CheckedArithPolicy::DenyUnproved
            && !self.arith_report.witnesses.is_empty();
        let loops = self.expr_buckets.has(ExprArchetype::Loop);
        if count == 0 && !trapping && !loops && !self.adjust.column::<1>().contains(&AdjustKind::ReifyFnPointer) {
            return Ok(());
        }
        let owner_row = self.reads.fn_effect_row(self.body.owner)?;
        let allowed = match owner_row {
            Some(row) => EffectRowSet::from_row(row),
            None if self.reads.tracks_effect_rows() => EffectRowSet::PURE,
            None => {
                // Arithmetic reports still include explicit traps without effect tracking.
                for i in 0..direct {
                    let site = *self.call_sites.get(i).ok_or(TABLE_LIMIT)?;
                    self.is_trapping_integer_call(site)?;
                }
                return Ok(());
            }
        };
        let mut fresh = FreshVars::default();
        let alloc = self.alloc;
        let mut nodes = crate::scratch_vec(alloc);
        let mut edges = crate::scratch_vec(alloc);
        let mut callbacks = crate::scratch_vec(alloc);
        // Plain calls need no graph allocation. Return-site IDs address the
        // coerce_many column. Calls occupy the prefix of the same scratch array.
        if !self.closures.is_empty() {
            let len = count.checked_add(self.coerce_many.len()).ok_or(TABLE_LIMIT)?;
            with alloc = alloc { nodes.try_resize(len, Node { row: EffectRowSet::PURE, first: None, charge_at: None }) }
                .map_err(table_alloc)?;
        }
        if trapping {
            for i in 0..self.arith_report.witnesses.len() {
                let expr = self.arith_report.witnesses.get(i).ok_or(TABLE_LIMIT)?.0;
                self.intrinsic_effect(expr, EffectSet::PANIC, allowed, count, &mut nodes)?;
            }
        }
        if loops {
            let mut unbounded = crate::scratch_vec(alloc);
            self.collect_unbounded_loops(&mut unbounded)?;
            for &expr in unbounded.iter() {
                self.intrinsic_effect(expr, EffectSet::DIVERGE, allowed, count, &mut nodes)?;
            }
        }
        let ranked = self.recursion_decreases(descent)?;
        for i in 0..count {
            let (call, enclosing, row, arithmetic) = if let Some(&site) = self.call_sites.get(i) {
                let callee = self.invocation_row(
                    site.callee, &mut fresh, allowed, ranked && site.enclosing_closure.is_none(), EffectRow::PURE,
                )?;
                callbacks.clear();
                if let EffectRow::Poly { .. } = callee {
                    // The receiver occupies signature slot zero but has no
                    // entry in the explicit input list or named-argument plan.
                    let receiver = if site.has_self {
                        let crate::body::Expr::MethodCall { receiver, .. } = self.body.expr(site.call)? else {
                            return Err(CheckError::Malformed(crate::Malformed::Expr(site.call)).into());
                        };
                        Some((None, receiver))
                    } else {
                        None
                    };
                    let args = self.body.expr_list(site.args)?.iter().enumerate().map(|(i, &arg)| (Some(i), arg));
                    for (source, arg) in receiver.into_iter().chain(args) {
                        let (param, callable_formal) = if let Some(source) = source {
                            let param = self.source_to_param(site.call, source);
                            let index = crate::table_index(param)?;
                            // An arity error may have left extra actual arguments.
                            if index >= self.ty.list_len(site.inputs) {
                                continue;
                            }
                            let input = self.ty.list_get(site.inputs, index);
                            let formal = self.peel_refs_resolved(input)?;
                            (param + usize::from(site.has_self), self.callback_input(formal)?)
                        } else {
                            (0, false)
                        };
                        let actual = self.checked_expr_ty(arg)?;
                        let raw = self.peel_refs_resolved(actual)?;
                        let mut raw_callback = callable_formal || self.callback_input(raw)?;
                        // check_logical_operations records each overloaded Deref
                        // as its own indirect call. Only its final target can
                        // add a receiver callback here, even after autoref.
                        let mut adjusted = None;
                        if source.is_none() && let Some(target) = self.adjust.last_ty(arg) {
                            let target = self.peel_refs_resolved(target)?;
                            if target != raw && self.callback_input(target)? {
                                adjusted = Some(target);
                            }
                        }
                        if !raw_callback && adjusted.is_none() {
                            raw_callback = self.declared_callback(site.callee, param)?;
                        }
                        for ty in raw_callback.then_some(raw).into_iter().chain(adjusted) {
                            let row = if let TyView::FnDef(item, _) = self.view(ty) {
                                self.invocation_row(item, &mut fresh, allowed, false, EffectRow::PURE)?
                            } else if let Some(row) = self.indirect_row(ty, count, i, &mut nodes, &mut edges)? {
                                row
                            } else {
                                EffectRow::concrete(EffectSet::HOST_ALL)
                            };
                            with alloc = alloc { callbacks.try_push(row) }.map_err(|e| table_alloc(e.why))?;
                        }
                    }
                }
                let subst = unify_callback_row_vars(callee, &callbacks).map_err(row_limit)?;
                let mut row = instantiate_effect_row(callee, subst).map_err(row_limit)?;
                let arithmetic = self.is_trapping_integer_call(site)?;
                if arithmetic {
                    row = row.union(EffectSet::PANIC.into()).map_err(row_limit)?;
                }
                (site.call, site.enclosing_closure, row, arithmetic)
            } else {
                let &IndirectCall { call, enclosing_closure, receiver, method } =
                    self.indirect_calls.get(i - direct).ok_or(TABLE_LIMIT)?;
                let inferred = if let Some((expr, ty)) = receiver {
                    let ty = if self.is_err(ty) { self.checked_expr_ty(expr)? } else { ty };
                    let ty = self.peel_refs_resolved(ty)?;
                    if let TyView::FnDef(item, _) = self.view(ty) {
                        Some(self.invocation_row(item, &mut fresh, allowed, false, EffectRow::PURE)?)
                    } else {
                        self.indirect_row(ty, count, i, &mut nodes, &mut edges)?
                    }
                } else {
                    None
                };
                let row = if let Some(row) = inferred {
                    row
                } else if let Some(item) = method {
                    self.invocation_row(item, &mut fresh, allowed, false, EffectRow::concrete(EffectSet::HOST_ALL))?
                } else {
                    EffectRow::concrete(EffectSet::HOST_ALL)
                };
                (call, enclosing_closure, EffectRowSet::from_row(row), false)
            };
            if nodes.is_empty() {
                self.require_effects(call, row, allowed, arithmetic);
            } else {
                nodes.get_mut(i).ok_or(TABLE_LIMIT)?.row = row;
                if let Some(closure) = enclosing {
                    let target = self.closure_effect_node(closure, count)?;
                    with alloc = alloc { connect(&mut nodes, &mut edges, i, target) }?;
                } else {
                    nodes.get_mut(i).ok_or(TABLE_LIMIT)?.charge_at = Some((call, arithmetic));
                }
            }
        }
        if !edges.is_empty() {
            with alloc = alloc { propagate(&mut nodes, &edges) }?;
        }
        // A pointer contract applies even when the pointer is never called.
        // Only committed adjustments survive inference and branch joins.
        for i in 0..self.adjust.len() {
            let (&expr, &kind, &target) = self.adjust.get(i).ok_or(TABLE_LIMIT)?;
            if kind == AdjustKind::ReifyFnPointer {
                // Reification erases the identity needed to prove recursive descent.
                let source = self.checked_expr_ty(expr)?;
                if let TyView::FnDef(item, _) = self.view(source)
                    && item == self.body.owner
                {
                    let ptr = self.ty.shallow_resolve(target);
                    let allowed = self.ty.declared_fn_effects(ptr).unwrap_or(EffectSet::HOST_ALL);
                    self.require_effects(expr, EffectSet::DIVERGE.into(), allowed.into(), false);
                }
            } else if kind == AdjustKind::ClosureFnPointer {
                let (source, owner) = self.closure_pointer_source(i, expr)?;
                if self.is_err(source) {
                    continue;
                }
                let Some(owner) = owner else {
                    self.diag(DiagCode::Mismatch, At::Expr(expr), About::types(target, source));
                    continue;
                };
                let index = self.closure_effect_node(owner, count)?;
                let row = nodes.get(index).ok_or(TABLE_LIMIT)?.row;
                let ptr = self.ty.shallow_resolve(target);
                let dst = self.ty.fn_ptr_header(ptr).ok_or(TABLE_LIMIT)?;
                let effects = row.as_concrete().unwrap_or(EffectSet::ALL_HOST_AND_DEVICE);
                // The committed coercion already checked the signature and binder.
                // Only the closure's inferred effects have changed since then.
                let src = dst.with_effects(effects);
                if blaze_ty::effect_ty::fn_ptr_coerces(src, dst).is_err() {
                    self.diag(DiagCode::Mismatch, At::Expr(expr), About::types(target, source));
                }
            }
        }
        // A closure body is latent. Only an invocation or a propagating
        // higher-order call transfers its effects into the enclosing function.
        for node in nodes.iter().take(count) {
            if let Some((call, arithmetic)) = node.charge_at {
                self.require_effects(call, node.row, allowed, arithmetic);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CheckError, DiagCode, EffectPolyError, EffectRow, EffectRowDecodeError, EffectRowSet,
        EffectSet, EffectVar, Machine, Stop, TyView, TypeCtx, World, check_effect_subset,
        decode_zir_effect_row, instantiate_effect_row, subset, unify_callback_row_vars,
    };
    use crate::fixture::{Bb, Fx};
    use crate::ids::{ItemKey, LangItem, Name, PathIdx, ScopeId};
    use crate::portable::{PTy, PTys};
    use crate::world::{
        Adt, AssocItem, AssocParent, ClosureFacts, ConstHolds, ConstParams, Def, Fetch, FnSig,
        Hidden, ImplHeader, Predicates, Seal, Shape, TraitDef, TypeAttrs,
    };
    use crate::{Edition, InferCtx, Malformed, Needs, Outcome, check};

    /// Forward only required queries so both effect queries retain their production defaults.
    struct Legacy<'a>(&'a Fx);

    impl World for Legacy<'_> {
        fn fn_sig(&self, seal: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
            self.0.fn_sig(seal, item)
        }
        fn predicates(&self, seal: Seal, item: ItemKey) -> Fetch<Predicates<'_>> {
            self.0.predicates(seal, item)
        }
        fn adt(&self, seal: Seal, item: ItemKey) -> Fetch<Option<Adt<'_>>> {
            self.0.adt(seal, item)
        }
        fn impls_of(&self, seal: Seal, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
            self.0.impls_of(seal, trait_, shape)
        }
        fn impl_header(&self, seal: Seal, item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
            self.0.impl_header(seal, item)
        }
        fn inherent(&self, seal: Seal, shape: Shape, name: Name) -> Fetch<&[AssocItem]> {
            self.0.inherent(seal, shape, name)
        }
        fn assoc_item(&self, seal: Seal, container: ItemKey, name: Name) -> Fetch<Option<AssocItem>> {
            self.0.assoc_item(seal, container, name)
        }
        fn traits_in_scope(&self, seal: Seal, scope: ScopeId) -> Fetch<&[ItemKey]> {
            self.0.traits_in_scope(seal, scope)
        }
        fn resolve_path(&self, seal: Seal, scope: ScopeId, path: PathIdx, segments: &[Name]) -> Fetch<crate::path_miss::PathAnswer> {
            self.0.resolve_path(seal, scope, path, segments)
        }
        fn lang_item(&self, seal: Seal, item: LangItem) -> Fetch<Option<ItemKey>> {
            self.0.lang_item(seal, item)
        }
        fn lang_path(&self, seal: Seal, item: LangItem) -> Fetch<Option<Def>> {
            self.0.lang_path(seal, item)
        }
        fn const_value(&self, seal: Seal, item: ItemKey) -> Fetch<Option<u64>> {
            self.0.const_value(seal, item)
        }
        fn opaque_hidden(&self, seal: Seal, item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
            self.0.opaque_hidden(seal, item)
        }
        fn closure(&self, seal: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<ClosureFacts<'_>>> {
            self.0.closure(seal, owner, ordinal)
        }
        fn attrs(&self, seal: Seal, item: ItemKey) -> Fetch<TypeAttrs> {
            self.0.attrs(seal, item)
        }
        fn trait_def(&self, seal: Seal, trait_: ItemKey) -> Fetch<Option<TraitDef<'_>>> {
            self.0.trait_def(seal, trait_)
        }
        fn assoc_parent(&self, seal: Seal, item: ItemKey) -> Fetch<Option<AssocParent>> {
            self.0.assoc_parent(seal, item)
        }
        fn const_holds(&self, seal: Seal, cond: ItemKey, args: &[PTy], types: PTys<'_>) -> Fetch<ConstHolds> {
            self.0.const_holds(seal, cond, args, types)
        }
        fn const_params(&self, seal: Seal, item: ItemKey) -> Fetch<ConstParams<'_>> {
            self.0.const_params(seal, item)
        }
    }

    #[test]
    fn subset_preserves_fixed_effects_and_free_variables() -> Result<(), EffectPolyError> {
        let state = EffectSet::STATE;
        let block = EffectSet::BLOCK;
        let both = EffectRow::concrete(state.union(block));
        assert_eq!(check_effect_subset(EffectRow::concrete(state), both), Ok(()));
        assert!(check_effect_subset(EffectRow::concrete(state.union(EffectSet::SUSPEND)), both).is_err());
        let e = EffectVar(1);
        let other = EffectVar(2);
        let open = EffectRow::poly(state, e);
        for base in [EffectSet::HOST_ALL, EffectSet::ALL_HOST_AND_DEVICE] {
            for allowed in [EffectRow::concrete(base), EffectRow::poly(base, other)] {
                assert_eq!(check_effect_subset(open, allowed).is_ok(), open.is_subrow_of(allowed));
            }
        }
        assert!(check_effect_subset(EffectRow::poly(state, other), open).is_err());
        assert!(check_effect_subset(open, both).is_err());
        assert!(check_effect_subset(EffectRow::poly(EffectSet::SUSPEND, e), open).is_err());
        assert_eq!(check_effect_subset(EffectRow::poly(EffectSet::PURE, e), open), Ok(()));
        for base in [EffectSet::PURE, state] {
            let row = EffectRow::poly(base, e);
            assert_eq!(unify_callback_row_vars(row, &[])?, None);
            let subst = unify_callback_row_vars(row, &[EffectRow::concrete(block)])?;
            let required = instantiate_effect_row(row, subst)?;
            assert_eq!(required.as_concrete(), Some(base.union(block)));
            assert_eq!(subset(required, both.into()), Ok(()));
            assert!(subset(required, state.into()).is_err());
            let subst = unify_callback_row_vars(row, &[EffectRow::poly(block, other), EffectRow::PURE])?;
            assert_eq!(instantiate_effect_row(row, subst)?, EffectRowSet::poly(base.union(block), other));
            let callbacks = [EffectRow::poly(block, other), EffectRow::poly(state, EffectVar(3))];
            let subst = unify_callback_row_vars(row, &callbacks)?;
            let combined = instantiate_effect_row(row, subst)?;
            assert_eq!(combined.base(), state.union(block));
            assert_eq!(combined.vars(), &[other, EffectVar(3)]);
        }
        Ok(())
    }

    #[test]
    fn decode_retains_intrinsics_and_tail_and_rejects_capabilities() -> Result<(), EffectRowDecodeError> {
        struct Cfg;
        impl blaze_zir::body::Cfg for Cfg {
            fn atom(&mut self, _: &str, _: Option<&str>) -> blaze_zir::body::CfgAnswer {
                blaze_zir::body::CfgAnswer::Yes
            }
        }
        let decode = |source: &str| {
            let lowered = match blaze_zir::body::lower_signature_with_extensions(
                source,
                blaze_surface::Edition::E2024,
                blaze_zir::Extensions::ALL_BLAZE,
                &mut Cfg,
                blaze_own::testing::heap().alloc(),
            ) {
                Ok(lowered) => lowered,
                Err(need) => panic!("cannot lower fixture {source}: {need:?}"),
            };
            let view = lowered.view();
            let row = view.fn_effect_row()?.ok_or(EffectRowDecodeError::MissingVariable)?;
            decode_zir_effect_row(&view, row)
        };
        let decoded = decode("fn open<E>() / {state, block | E} {}")?;
        assert_eq!(decoded.base(), EffectSet::STATE.union(EffectSet::BLOCK));
        assert_eq!(decoded.var_count(), 1);
        for source in ["fn f() / {alloc} {}", "fn f() / {fs} {}", "fn f() / {net} {}"] {
            assert!(matches!(decode(source), Err(EffectRowDecodeError::UnknownEffect(_))));
        }
        Ok(())
    }

    #[test]
    fn omitted_row_is_pure_for_direct_and_method_calls_in_blaze() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let item = fx.strukt("File", 0, &[]);
        let file = fx.adt(item, &[]);
        let imp = fx.imp("impl File", 0, file, None, &[], [].into());
        let read = fx.impl_fn(imp, "read", true, &[file], unit);
        let new = fx.func("new_file", 0, &[], file, [].into());
        let caller = fx.func("caller", 0, &[], unit, [].into());
        fx.set_effect_row(read, EffectRow::concrete(EffectSet::BLOCK));
        fx.set_effect_row(new, EffectRow::concrete(EffectSet::STATE));
        fx.finish();
        for blaze in [true, false] {
            let mut body = Bb::new();
            body.body_edition(Edition::E2024);
            body.blaze_edition(blaze.then_some(edition::BlazeEdition::Blaze2026_11));
            let path = body.path(&["new_file"]);
            let receiver = body.call(path, &[]);
            let root = body.method(receiver, "read", &[]);
            let mut types = InferCtx::analysis_in(alloc);
            let result = check(&body.view(caller, root), &fx, &mut types, &Needs::new_in(alloc), alloc)?;
            let Outcome::Done(checked) = result else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            assert_eq!(checked.diags.len(), if blaze { 2 } else { 0 }, "{:?}", checked.diags);
            assert!(checked.diags.iter().all(|d| d.code == DiagCode::EffectRowViolation));
            if blaze {
                for word in ["block", "state"] {
                    assert!(checked.diags.iter().any(|d| d.name == Some(crate::Name::of(word))));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn unrelated_tail_binders_do_not_alias() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let f = fx.func("f", 0, &[], unit, [].into());
        let g = fx.func("g", 0, &[], unit, [].into());
        let row = EffectRow::poly(EffectSet::PURE, EffectVar(0));
        fx.set_effect_row(f, row);
        fx.set_effect_row(g, EffectRow::poly(EffectSet::DIVERGE, EffectVar(0)));
        fx.finish();
        for (name, violations) in [("f", 1), ("g", 0)] {
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let callee = body.path(&[name]);
            let root = body.call(callee, &[]);
            let mut types = InferCtx::analysis_in(alloc);
            let result = check(&body.view(g, root), &fx, &mut types, &Needs::new_in(alloc), alloc)?;
            let Outcome::Done(checked) = result else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            assert_eq!(checked.diags.len(), violations, "{:?}", checked.diags);
            assert!(checked.diags.iter().all(|d| d.code == DiagCode::EffectRowViolation));
        }
        Ok(())
    }

    #[test]
    fn replay_invalidates_omitted_owner_row_when_tracking_starts() -> Result<(), CheckError> {
        use crate::{Question, Replay, replay};

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let owner = fx.func("owner", 0, &[], unit, [].into());
        fx.finish();

        let mut body = Bb::new();
        body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let root = body.block(&[], None);
        let view = body.view(owner, root);
        let legacy = Legacy(&fx);
        let result = check(&view, &legacy, &mut InferCtx::analysis_in(alloc), &Needs::new_in(alloc), alloc)?;
        let Outcome::Done(checked) = result else {
            return Err(CheckError::Malformed(Malformed::HoleInAnswer));
        };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert_eq!(replay(&legacy, &view, &checked.reads, alloc)?, Replay::Holds);
        assert_eq!(replay(&fx, &view, &checked.reads, alloc)?, Replay::Moved(Question::FnSig(owner)));
        Ok(())
    }

    #[test]
    fn omitted_owner_row_requires_metadata_for_pointer_and_operator_checks() -> Result<(), CheckError> {
        use crate::body::{Expr, UnOp};

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        let value = fx.strukt("Value", 0, &[]);
        let ty = Fx::adt(&mut fx, value, &[]);
        let neg = fx.tr("Neg", 1, [].into(), &["Output"]);
        fx.lang(LangItem::Neg, neg);
        let param = fx.param(0);
        let out = fx.alias(neg, "Output", &[param]);
        fx.trait_fn(neg, "neg", true, &[param], out);
        fx.imp("neg for Value", 0, ty, Some((neg, &[])), &[("Output", ty)], [].into());
        let io = fx.list(&[ty]);
        let ptr = fx.ty(crate::PNode::FnPtr(io, crate::FnPtrHeader::RUST));
        let owner = fx.func("owner", 0, &[ptr], ty, [].into());
        fx.finish();

        let mut body = Bb::new();
        body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let cb = body.param("cb");
        let callee = body.local(cb);
        let operand = body.call(callee, &[]);
        let root = body.e(Expr::Unary { op: UnOp::Neg, operand });
        let view = body.view(owner, root);
        let hints = Needs::new_in(alloc);
        let legacy = check(&view, &Legacy(&fx), &mut InferCtx::analysis_in(alloc), &hints, alloc)?;
        let tracked = check(&view, &fx, &mut InferCtx::analysis_in(alloc), &hints, alloc)?;
        let (Outcome::Done(legacy), Outcome::Done(tracked)) = (legacy, tracked) else {
            return Err(CheckError::Malformed(Malformed::HoleInAnswer));
        };
        assert!(legacy.diags.is_empty(), "{:?}", legacy.diags);
        assert_eq!(tracked.diags.len(), 2, "{:?}", tracked.diags);
        for site in [operand, root] {
            assert!(tracked.diags.iter().any(|d| {
                d.code == DiagCode::EffectRowViolation && d.node == Some(crate::Node::Expr(site))
            }));
        }
        Ok(())
    }

    #[test]
    fn unmarked_pointer_calls_require_all_host_effects() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        for allowed in [EffectSet::PURE, EffectSet::BLOCK, EffectSet::HOST_ALL] {
            let mut fx = Fx::new();
            let unit = fx.unit();
            let io = fx.list(&[unit]);
            let ptr = fx.ty(crate::PNode::FnPtr(io, crate::FnPtrHeader::RUST));
            let owner = fx.func("owner", 0, &[ptr], unit, [].into());
            fx.set_effect_row(owner, EffectRow::concrete(allowed));
            fx.finish();
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let param = body.param("cb");
            let callee = body.local(param);
            let root = body.call(callee, &[]);
            let mut types = InferCtx::analysis_in(alloc);
            let result = check(&body.view(owner, root), &fx, &mut types, &Needs::new_in(alloc), alloc)?;
            let Outcome::Done(checked) = result else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            assert_eq!(checked.diags.len(), usize::from(allowed != EffectSet::HOST_ALL), "{:?}", checked.diags);
            assert!(checked.diags.iter().all(|d| d.code == DiagCode::EffectRowViolation));
        }
        Ok(())
    }

    #[test]
    fn polymorphic_method_inherits_callable_receiver_effects() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        for allowed in [EffectSet::PURE, EffectSet::HOST_ALL] {
            let mut fx = Fx::new();
            let unit = fx.unit();
            let io = fx.list(&[unit]);
            let ptr = fx.ty(crate::PNode::FnPtr(io, crate::FnPtrHeader::RUST));
            let imp = fx.imp("impl fn()", 0, ptr, None, &[], [].into());
            let twice = fx.impl_fn(imp, "call_twice", true, &[ptr], unit);
            let owner = fx.func("owner", 0, &[ptr], unit, [].into());
            fx.set_effect_row(twice, EffectRow::poly(EffectSet::PURE, EffectVar(0)));
            fx.set_effect_row(owner, EffectRow::concrete(allowed));
            fx.finish();
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let param = body.param("cb");
            let receiver = body.local(param);
            let root = body.method(receiver, "call_twice", &[]);
            let mut types = InferCtx::analysis_in(alloc);
            let result = check(&body.view(owner, root), &fx, &mut types, &Needs::new_in(alloc), alloc)?;
            let Outcome::Done(checked) = result else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            assert_eq!(checked.diags.len(), usize::from(allowed == EffectSet::PURE), "{:?}", checked.diags);
            for diag in checked.diags.iter() {
                assert_eq!(diag.code, DiagCode::EffectRowViolation);
                assert_eq!(diag.node, Some(crate::Node::Expr(root)));
                assert!(diag.name.is_some());
            }
        }
        Ok(())
    }

    #[test]
    fn closure_charges_its_invocation_only() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let read = fx.func("read", 0, &[], unit, [].into());
        let owner = fx.func("owner", 0, &[], unit, [].into());
        fx.set_effect_row(read, EffectRow::concrete(EffectSet::BLOCK));
        fx.finish();
        for (invoked, async_body) in [(false, false), (true, false), (false, true), (true, true)] {
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let read_path = body.path(&["read"]);
            let call = body.call(read_path, &[]);
            let value = if async_body { body.async_block(call, crate::body::Capture::Ref) } else { call };
            let closure = body.closure(&[], value);
            let binding = body.bind("cb");
            let stmt = body.let_(binding, None, closure);
            let tail = invoked.then(|| {
                let local = body.local(binding);
                body.call(local, &[])
            });
            let root = if let Some(call) = tail {
                let invoke = body.semi(call);
                body.block(&[stmt, invoke], None)
            } else {
                body.block(&[stmt], None)
            };
            let mut types = InferCtx::analysis_in(alloc);
            let result = check(&body.view(owner, root), &fx, &mut types, &Needs::new_in(alloc), alloc)?;
            let Outcome::Done(checked) = result else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            assert_eq!(checked.diags.len(), usize::from(invoked) + usize::from(async_body), "{:?}", checked.diags);
            if async_body {
                assert!(checked.diags.iter().any(|diag| {
                    diag.code == DiagCode::BlazeEditionAsyncDenied && diag.node == Some(crate::Node::Expr(value))
                }), "{:?}", checked.diags);
            }
            if let Some(call) = tail {
                assert!(checked.diags.iter().any(|diag| {
                    diag.code == DiagCode::EffectRowViolation && diag.node == Some(crate::Node::Expr(call))
                }), "{:?}", checked.diags);
            }
        }
        Ok(())
    }

    #[test]
    fn generic_data_does_not_supply_a_callback_row() -> Result<(), Stop> {
        use crate::machine::Plant;
        use crate::world::Reads;

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let once = fx.tr("FnOnce", 2, Default::default(), &["Output"]);
        fx.lang(crate::LangItem::FnOnce, once);
        let data = fx.param(0);
        let callback = fx.param(1);
        let borrowed = fx.r(crate::Mutbl::Mut, callback);
        let self_bound = fx.bound(once, &[data, unit]);
        let task = fx.tr("Task", 1, [self_bound].into(), &[]);
        let bound = fx.bound(once, &[callback, unit]);
        let owner = fx.func("invoke", 2, &[data, borrowed], unit, [bound].into());
        fx.finish();
        let mut body = Bb::new();
        let root = body.bool();
        let mut types = InferCtx::analysis_in(alloc);
        let reads = Reads::new_in(&fx, alloc);
        let mut m = Machine::new_in(body.view(owner, root), reads, &mut types, Plant::None, alloc)?;
        let data = m.mk(TyView::Param(0))?;
        let callback = m.mk(TyView::Param(1))?;
        assert!(!m.callback_input(data)?);
        assert!(m.callback_input(callback)?);
        assert!(!m.declared_callback(owner, 0)?);
        assert!(m.declared_callback(owner, 1)?);
        let args = m.mk_list(&[])?;
        let principal = m.mk(TyView::ExTrait(task, args))?;
        let bounds = m.mk_list(&[principal])?;
        let object = m.mk(TyView::Dynamic(bounds))?;
        assert!(m.callback_input(object)?);
        Ok(())
    }

    #[test]
    fn closure_pointer_contract_is_checked_even_without_invocation() -> Result<(), Stop> {
        use crate::machine::Plant;
        use crate::world::Reads;

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let read = fx.func("read", 0, &[], unit, [].into());
        let owner = fx.func("owner", 0, &[], unit, [].into());
        fx.set_effect_row(read, EffectRow::concrete(EffectSet::BLOCK));
        fx.finish();
        for (required, budget) in [
            (EffectSet::BLOCK, EffectSet::PURE), (EffectSet::BLOCK, EffectSet::BLOCK),
            (EffectSet::PANIC, EffectSet::PURE), (EffectSet::PANIC, EffectSet::PANIC),
        ] {
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let value = if required == EffectSet::PANIC {
                // No calls or captures. The arithmetic site alone seeds the closure.
                let max = body.int_valued(Some(crate::IntSuffix::Uint(crate::UintTy::U32)), u128::from(u32::MAX));
                let one = body.int_valued(None, 1);
                let sum = body.bin(crate::BinOp::Add, max, one);
                let discard = body.semi(sum);
                body.block(&[discard], None)
            } else {
                let path = body.path(&["read"]);
                body.call(path, &[])
            };
            let closure = body.closure(&[], value);
            let binding = body.bind("pointer");
            let stmt = body.let_(binding, None, closure);
            let root = body.block(&[stmt], None);
            let mut types = InferCtx::analysis_in(alloc);
            let reads = Reads::new_in(&fx, alloc);
            let mut m = Machine::new_in(body.view(owner, root), reads, &mut types, Plant::None, alloc)?;
            let output = m.start_body()?;
            m.run()?;
            m.finish_body(output)?;
            let source = m.checked_expr_ty(closure)?;
            let TyView::Closure(_, sig) = m.view(source) else {
                return Err(CheckError::Malformed(Malformed::Expr(closure)).into());
            };
            let ptr = m.ty.with_fn_effects(sig, budget)?;
            assert!(m.coerce(Some(closure), source, ptr, false)?);
            m.end_sequence()?;
            assert_eq!(m.diags.len(), usize::from(budget == EffectSet::PURE));
            assert!(m.diags.iter().all(|diag| diag.code == DiagCode::Mismatch));
        }
        Ok(())
    }

    #[test]
    fn delayed_closure_effect_check_retains_late_bound_input() -> Result<(), Stop> {
        use crate::machine::Plant;
        use crate::world::Reads;

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        fx.func("noop", 0, &[], unit, [].into());
        let owner = fx.func("owner", 0, &[], unit, [].into());
        fx.finish();
        let mut body = Bb::new();
        body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let arg = body.bind("arg");
        let path = body.path(&["noop"]);
        let call = body.call(path, &[]);
        let closure = body.closure(&[arg], call);
        let mut types = InferCtx::analysis_in(alloc);
        let tys = &mut types.terms.cx.tys;
        let bound = tys.re_bound(0, 0);
        let input = tys.reference(bound, blaze_ty::Ty::BOOL, blaze_ty::Mutability::Not);
        let io = tys.mk_ty_list(&[input, blaze_ty::Ty::UNIT]);
        let header = blaze_ty::FnHeader::new(0, false, false, 1).with_effects(EffectSet::BLOCK);
        let ptr = crate::Ty(tys.fn_ptr(io, header).node().bits());
        let reads = Reads::new_in(&fx, alloc);
        let mut m = Machine::new_in(body.view(owner, closure), reads, &mut types, Plant::None, alloc)?;
        m.push_coercible(closure, ptr)?;
        m.run()?;
        assert!(!m.call_sites.is_empty());
        assert!(m.adjust.column::<1>().contains(&crate::columns::AdjustKind::ClosureFnPointer));
        m.check_effect_rows(&[])?;
        assert!(m.diags.is_empty());
        Ok(())
    }

    #[test]
    fn owner_pointer_cannot_erase_recursive_divergence() -> Result<(), Stop> {
        use crate::columns::AdjustKind;
        use crate::diag::At;
        use crate::machine::Plant;
        use crate::world::Reads;

        let alloc = blaze_own::testing::heap().alloc();
        for (effects, violations) in [(EffectSet::PURE, 1), (EffectSet::DIVERGE, 0)] {
            let mut fx = Fx::new();
            let unit = fx.unit();
            let owner = fx.func("f", 0, &[], unit, [].into());
            fx.set_effect_row(owner, EffectRow::concrete(effects));
            fx.finish();
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let init = body.path(&["f"]);
            let binding = body.bind("p");
            let callee = body.local(binding);
            let call = body.call(callee, &[]);
            let mut types = InferCtx::analysis_in(alloc);
            let tys = &mut types.terms.cx.tys;
            let io = tys.mk_ty_list(&[blaze_ty::Ty::UNIT]);
            let header = blaze_ty::FnHeader::RUST.with_effects(effects);
            let ptr = crate::Ty(tys.fn_ptr(io, header).node().bits());
            let reads = Reads::new_in(&fx, alloc);
            let mut m = Machine::new_in(body.view(owner, call), reads, &mut types, Plant::None, alloc)?;
            // The portable fixture header has no effect bits. Drive the typed
            // let steps directly with the marked type for `let p: fn() / e = f; p()`.
            m.push_coercible(init, ptr)?;
            m.run()?;
            m.push_pat(binding, ptr, 0)?;
            m.run()?;
            m.push_has_type(call, m.common.unit)?;
            m.run()?;
            assert!(m.adjust.column::<1>().contains(&AdjustKind::ReifyFnPointer));
            assert_eq!(m.indirect_calls.len(), 1);
            m.check_effect_rows(&[])?;
            assert_eq!(m.diags.len(), violations);
            for diag in m.diags.iter() {
                assert_eq!(diag.code, DiagCode::EffectRowViolation);
                assert_eq!(diag.at, At::Expr(init));
                assert_eq!(diag.name, Some(Name::of("diverge")));
            }
        }
        Ok(())
    }

    #[test]
    fn polymorphic_self_callback_requires_diverge() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let callback = fx.param(0);
        let once = fx.tr("FnOnce", 2, [].into(), &["Output"]);
        fx.lang(LangItem::FnOnce, once);
        let args = fx.param(1);
        let sup = fx.bound(once, &[callback, args]);
        let mutable = fx.tr("FnMut", 2, [sup].into(), &[]);
        fx.lang(LangItem::FnMut, mutable);
        let sup = fx.bound(mutable, &[callback, args]);
        let shared = fx.tr("Fn", 2, [sup].into(), &[]);
        fx.lang(LangItem::Fn, shared);
        let bound = fx.bound(shared, &[callback, unit]);
        let output = fx.proj(once, &[callback, unit], "Output", unit);
        let invoke = fx.func("invoke", 1, &[callback], unit, [bound, output].into());
        fx.set_effect_row(invoke, EffectRow::poly(EffectSet::PURE, EffectVar(0)));
        let owner = fx.func("f", 0, &[], unit, [].into());
        let other = fx.func("other", 0, &[], unit, [].into());
        fx.set_effect_row(owner, EffectRow::PURE);
        fx.set_effect_row(other, EffectRow::PURE);
        fx.finish();
        for (name, violations) in [("f", 1), ("other", 0)] {
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let callee = body.path(&["invoke"]);
            let arg = body.path(&[name]);
            let root = body.call(callee, &[arg]);
            let mut types = InferCtx::analysis_in(alloc);
            let result = check(&body.view(owner, root), &fx, &mut types, &Needs::new_in(alloc), alloc)?;
            let Outcome::Done(checked) = result else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            assert_eq!(checked.diags.len(), violations, "{:?}", checked.diags);
            for diag in checked.diags.iter() {
                assert_eq!(diag.code, DiagCode::EffectRowViolation);
                assert_eq!(diag.node, Some(crate::Node::Expr(root)));
                assert_eq!(diag.name, Some(Name::of("diverge")));
            }
        }
        Ok(())
    }

    #[test]
    fn map_inherits_effects_from_items_and_closure_bodies() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        for (closure, borrow) in [
            (true, None), (false, None), (false, Some(crate::Mutbl::Not)), (false, Some(crate::Mutbl::Mut)),
        ] {
            for permitted in [true, false] {
                let mut fx = Fx::new();
                let unit = fx.unit();
                let callback = fx.param(0);
                let callback = borrow.map_or(callback, |m| fx.r(m, callback));
                let map = fx.func("map", 1, &[callback], unit, [].into());
                let read = fx.func("read", 0, &[], unit, [].into());
                let owner = fx.func("owner", 0, &[], unit, [].into());
                fx.set_effect_row(read, EffectRow::concrete(EffectSet::BLOCK));
                fx.set_effect_row(map, EffectRow::poly(EffectSet::STATE, EffectVar(0)));
                let allowed = if permitted { EffectSet::STATE.union(EffectSet::BLOCK) } else { EffectSet::STATE };
                fx.set_effect_row(owner, EffectRow::concrete(allowed));
                fx.finish();
                let mut body = Bb::new();
                body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
                let callee = body.path(&["map"]);
                let read_path = body.path(&["read"]);
                let arg = if closure {
                    let call = body.call(read_path, &[]);
                    body.closure(&[], call)
                } else {
                    read_path
                };
                let arg = borrow.map_or(arg, |m| body.borrow(m, arg));
                let root = body.call(callee, &[arg]);
                let mut types = InferCtx::analysis_in(alloc);
                let result = check(&body.view(owner, root), &fx, &mut types, &Needs::new_in(alloc), alloc)?;
                let Outcome::Done(checked) = result else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
                let count = usize::from(!permitted);
                assert_eq!(checked.diags.len(), count, "{:?}", checked.diags);
                for diag in checked.diags.iter() {
                    assert_eq!(diag.code, DiagCode::EffectRowViolation);
                    assert_eq!(diag.node, Some(crate::Node::Expr(root)));
                    assert_eq!(diag.name, Some(crate::Name::of("block")));
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn fn_pointer_effect_coercion_is_directional() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};
    use crate::ids::ItemKey;
    use crate::machine::Plant;
    use crate::ty::Ty;
    use crate::world::Reads;
    use blaze_ty::FnHeader;

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = Fx::new();
    let unit = world.unit();
    let read = world.func("read", 0, &[], unit, [].into());
    let noop = world.func("noop", 0, &[], unit, [].into());
    let poly = world.func("poly", 0, &[], unit, [].into());
    world.set_effect_row(poly, EffectRow::poly(EffectSet::PURE, EffectVar(0)));
    world.set_effect_row(read, EffectRow::concrete(EffectSet::BLOCK));
    world.set_effect_row(noop, EffectRow::PURE);
    world.finish();
    let mut body = Bb::new();
    body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let tys = &mut cx.terms.cx.tys;
    let io = tys.mk_ty_list(&[blaze_ty::Ty::UNIT]);
    let pure = Ty(tys.fn_ptr(io, FnHeader::RUST.with_effects(EffectSet::PURE)).node().bits());
    let block = Ty(tys.fn_ptr(io, FnHeader::RUST.with_effects(EffectSet::BLOCK)).node().bits());
    let unmarked = Ty(tys.fn_ptr(io, FnHeader::RUST).node().bits());
    let all = Ty(tys.fn_ptr(io, FnHeader::RUST.with_effects(EffectSet::ALL_HOST_AND_DEVICE)).node().bits());
    let other_io = tys.mk_ty_list(&[blaze_ty::Ty::BOOL]);
    let other = Ty(tys.fn_ptr(other_io, FnHeader::RUST.with_effects(EffectSet::BLOCK)).node().bits());
    let reads = Reads::new_in(&world, alloc);
    let mut m = Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc)?;
    let args = m.mk_list(&[])?;
    let read_item = m.mk(TyView::FnDef(read, args))?;
    let noop_item = m.mk(TyView::FnDef(noop, args))?;
    let poly_item = m.mk(TyView::FnDef(poly, args))?;
    assert!(!m.coerce(None, poly_item, unmarked, false)?);
    assert!(m.coerce(None, poly_item, all, false)?);
    assert!(!m.coerce(None, read_item, pure, false)?);
    assert!(m.coerce(None, noop_item, block, false)?);
    assert!(m.coerce(None, pure, block, false)?);
    assert!(!m.coerce(None, block, pure, false)?);
    assert!(m.coerce(None, block, unmarked, false)?);
    assert!(!m.coerce(None, unmarked, block, false)?);
    assert!(!m.coerce(None, pure, other, false)?);
    Ok(())
}
