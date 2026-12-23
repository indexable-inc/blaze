//! AIR evaluates the original argument IDs, including their adjustments, in
//! source order. Permute only the completed operands at the call instruction.
//! CTFE uses register bindings instead. Its C::Block emits Mark/StmtEnd only
//! for expression statements, never for these plain let initializers.

use blaze_build::{Adts, BuildError, Built, CalleeTarget, FnTrait, LoweredAir, Subst};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_typeck::{
    BindAnn, BodyView, CheckExtrasReport, Checked, Expr, ExprId, FnSig, ItemKey, List, Name, PTy, Pat,
    PatId, Range, ScopeId, Stmt, StmtId,
};

use crate::consteval::CheckedBodyEntry;
use crate::guarded::Buffer;

struct Order<'a> {
    call: ExprId,
    item: ItemKey,
    receiver: usize,
    sources: Buffer<'a, usize>,
}

/// Only allocated for bodies containing a nonidentity binding plan.
pub(crate) struct Overlay<'a> {
    orders: Buffer<'a, Order<'a>>,
    exprs: Buffer<'a, Expr>,
    expr_ranges: Buffer<'a, Range>,
    expr_lists: Buffer<'a, ExprId>,
    pats: Buffer<'a, Pat>,
    pat_ranges: Buffer<'a, Range>,
    stmts: Buffer<'a, Stmt>,
    stmt_lists: Buffer<'a, StmtId>,
    super_lets: Buffer<'a, StmtId>,
}

fn ordinal(len: usize) -> Result<u32, &'static str> {
    u32::try_from(len).map_err(|_| "named argument columns exceed u32")
}

pub(super) fn adjusted_type(checked: &Checked<'_>, id: ExprId) -> Result<PTy, &'static str> {
    let ids = checked.adjusts.column::<0>();
    let end = ids.partition_point(|&e| e <= id);
    if let Some(last) = end.checked_sub(1).filter(|&i| ids.get(i) == Some(&id)) {
        return checked.adjusts.column::<2>().get(last).copied().ok_or("missing argument adjustment");
    }
    checked.expr_ty.get(id.ix()).copied().ok_or("missing argument type")
}

impl<'a> Overlay<'a> {
    fn new(body: &BodyView<'_>, alloc: Alloc<'a>) -> Self {
        Self {
            orders: Buffer::new_in(alloc),
            exprs: Buffer::from_slice_in(body.exprs, alloc),
            expr_ranges: Buffer::from_slice_in(body.expr_ranges, alloc),
            expr_lists: Buffer::from_slice_in(body.expr_lists, alloc),
            pats: Buffer::from_slice_in(body.pats, alloc),
            pat_ranges: Buffer::from_slice_in(body.pat_ranges, alloc),
            stmts: Buffer::from_slice_in(body.stmts, alloc),
            stmt_lists: Buffer::from_slice_in(body.stmt_lists, alloc),
            super_lets: Buffer::from_slice_in(body.super_lets, alloc),
        }
    }

    // Keep the type and expression columns equally long in every view. Only
    // apply_ctfe redirects the call edges to the additional register bindings.
    pub(crate) fn apply<'b>(&'b self, body: &mut BodyView<'b>) {
        body.exprs = &self.exprs;
        body.expr_ranges = &self.expr_ranges;
        body.pats = &self.pats;
        body.pat_ranges = &self.pat_ranges;
        body.stmts = &self.stmts;
        body.stmt_lists = &self.stmt_lists;
        body.super_lets = &self.super_lets;
    }

    pub(crate) fn apply_ctfe<'b>(&'b self, body: &mut BodyView<'b>) {
        body.expr_lists = &self.expr_lists;
    }

    fn bind(&mut self, checked: &mut Checked<'_>, init: ExprId) -> Result<(), &'static str> {
        let range = *self.expr_ranges.get(init.ix()).ok_or("missing named argument span")?;
        let ty = adjusted_type(checked, init)?;
        let pat = PatId(ordinal(self.pats.len())?);
        let stmt = StmtId(ordinal(self.stmts.len())?);
        self.pats.push(Pat::Bind {
            ann: BindAnn { by_ref: None, mutable: false },
            name: Name::of_index(pat.0), sub: None, ty: None,
        });
        self.pat_ranges.push(range);
        checked.pat_ty.push(ty);
        checked.local_ty.push(ty);
        self.stmts.push(Stmt::Let { pat, ty: None, init: Some(init), else_: None });
        self.stmt_lists.push(stmt);
        self.super_lets.push(stmt);
        self.exprs.push(Expr::Local(pat));
        self.expr_ranges.push(range);
        checked.expr_ty.push(ty);
        Ok(())
    }
}

pub(super) fn lower<'a>(
    world: &super::BootstrapWorld<'_, '_>,
    body: &BodyView<'_>,
    checked: &mut Checked<'_>,
    report: &CheckExtrasReport,
    alloc: Alloc<'a>,
) -> Result<Option<Overlay<'a>>, &'static str> {
    let mut overlay = None;
    for binding in report.bindings.iter() {
        let order = binding.plan.param_to_source.as_slice();
        let mut changed = order.iter().enumerate().filter(|&(param, &source)| param != source);
        let Some((first, _)) = changed.next() else { continue };
        let (last, _) = changed.next_back().ok_or("invalid named argument permutation")?;
        if !body.source_exprs.is_empty() || !body.source_pats.is_empty() {
            return Err("named argument binding requires the original checked body");
        }
        let Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) = body.exprs.get(binding.call.ix())
        else { return Err("named argument plan without a call") };
        let args = args.range();
        let bad = "invalid named argument interval";
        let inputs = body.expr_lists.get(args.clone()).filter(|ids| ids.len() == order.len()).ok_or(bad)?;
        let calls = checked.callees.column::<0>();
        let row = calls.partition_point(|&id| id < binding.call);
        if calls.get(row) != Some(&binding.call) {
            return Err("named argument plan without a resolved callee");
        }
        let item = *checked.callees.column::<1>().get(row).ok_or(bad)?;
        // Match BodyBuildAdts::abi. AIR spreads the last written argument
        // before projection, so its operands no longer match the binding plan.
        let target = world.runtime_definition(item).unwrap_or(item);
        let sig = world.fn_sigs.get(&target).ok_or("missing named callee signature")?;
        if sig.header.abi == blaze_typeck::Abi::RustCall {
            return Err("cannot reorder named arguments for the rust-call ABI; write them in parameter order");
        }
        // AIR chooses the runtime function from the third expression before operand projection.
        if matches!(world.intrinsic(item), Some(super::BuildIntrinsic::Table(super::BuiltinIntrinsic::ConstEvalSelect))) {
            return Err("cannot reorder named arguments for const_eval_select; write them in parameter order");
        }
        let out = overlay.get_or_insert_with(|| Overlay::new(body, alloc));
        out.orders.push(Order {
            call: binding.call,
            item,
            receiver: usize::from(matches!(body.exprs.get(binding.call.ix()), Some(Expr::MethodCall { .. }))),
            sources: Buffer::from_slice_in(order, alloc),
        });
        let locals = out.exprs.len();
        let start = ordinal(out.stmt_lists.len())?;
        let initializers = inputs.get(first..=last).ok_or(bad)?;
        for &init in initializers {
            out.bind(checked, init)?;
        }
        let stmts = List { start, len: ordinal(initializers.len())? };
        let slots = out.expr_lists.get_mut(args).and_then(|ids| ids.get_mut(first..=last)).ok_or(bad)?;
        for (slot, &source) in slots.iter_mut().zip(order.get(first..=last).ok_or(bad)?) {
            let offset = source.checked_sub(first).filter(|&i| i < initializers.len()).ok_or(bad)?;
            *slot = ExprId(ordinal(locals.checked_add(offset).ok_or(bad)?)?);
        }
        let slot = slots.first_mut().ok_or(bad)?;
        let ty = *checked.expr_ty.get(slot.ix()).ok_or(bad)?;
        let block = ExprId(ordinal(out.exprs.len())?);
        out.exprs.push(Expr::Block { stmts, tail: Some(*slot), scope: ScopeId(0) });
        out.expr_ranges.push(*body.expr_ranges.get(binding.call.ix()).ok_or(bad)?);
        checked.expr_ty.push(ty);
        *slot = block;
    }
    Ok(overlay)
}

fn invalid() -> BuildError {
    BuildError::Malformed { what: "a named call outside its checked operand plan" }
}

/// Carry an unambiguous call identity even through macro expansions whose
/// generated calls share both the source range and the target. As in ladder's
/// effect projection, restore the source ranges before publishing the AIR.
fn project<'a>(
    entry: &CheckedBodyEntry<'_>,
    alloc: Alloc<'a>,
    lower_air: impl FnOnce(&BodyView<'_>) -> Result<LoweredAir<Alloc<'a>>, BuildError>,
) -> Result<LoweredAir<Alloc<'a>>, BuildError> {
    use blaze_typeck::typed_body::{AirBodyBuilder, AirTy, PortableTy, PortableTys, StmtKind};

    let body = entry.body_view();
    let Some(overlay) = entry.arguments else { return lower_air(&body) };
    if body.expr_ranges.iter().chain(body.pat_ranges).any(|r| r.end == u32::MAX) {
        return Err(invalid());
    }
    let mut ranges = Buffer::from_slice_in(body.expr_ranges, alloc);
    for (index, order) in overlay.orders.iter().enumerate() {
        let start = u32::try_from(index).map_err(|_| invalid())?;
        *ranges.get_mut(order.call.ix()).ok_or_else(invalid)? = Range { start, end: u32::MAX };
    }
    let mut air = lower_air(&BodyView { expr_ranges: &ranges, ..body })
        .map(|value| LinearGuard::new(value, |value| value.drop_with(alloc)))?;
    let view = air.body.verify().map_err(BuildError::AirBody)?.view();

    // AirBody is immutable once verified. Copy the verified columns into a
    // builder without changing any type, loan, block or instruction index.
    let mut builder = LinearGuard::new(AirBodyBuilder::new(PortableTys::new()), |b| b.drop_with(alloc));
    let b = &mut *builder;
    b.metadata = view.metadata;
    b.flags = view.flags;
    b.origins = view.origins;
    b.lir.head = view.lir.head;
    with alloc = alloc {
        for &id in view.tys.list_words() {
            b.tys.push_list(&[AirTy(id)]);
        }
        for (index, _) in (0u32..).zip(view.tys.words()) {
            let ty = view.tys.get(AirTy(index)).ok_or_else(invalid)?;
            let copy = if let PortableTy::ConstValue { ty, bits } = ty {
                b.tys.push_const(ty, view.tys.const_bits(bits).ok_or_else(invalid)?)
            } else {
                b.tys.push(ty)
            };
            if copy.0 != index { return Err(invalid()); }
        }
        b.refs.extend_from_slice(view.refs);
        b.local_items.extend_from_slice(view.local_items);
        b.data.extend_from_slice(view.data);
        b.locals.extend_from_slice(view.locals);
        b.places.extend_from_slice(view.places);
        b.consts.extend_from_slice(view.consts);
        b.callees.extend_from_slice(view.callees);
        b.blocks.extend_from_slice(view.blocks);
        b.statements.extend_from_slice(view.statements);
        b.operands.extend_from_slice(view.operands);
        b.asm_outputs.extend_from_slice(view.asm_outputs);
        b.cases.extend_from_slice(view.cases);
        b.loans.extend_from_slice(view.loans);
        b.subsets.extend_from_slice(view.subsets);
        b.lir.refs.extend_from_slice(view.lir.refs);
        b.lir.asms.extend_from_slice(view.lir.asms);
        b.lir.asm_pieces.extend_from_slice(view.lir.asm_pieces);
        b.lir.asm_operands.extend_from_slice(view.lir.asm_operands);
        b.lir.asm_text.extend_from_slice(view.lir.asm_text);
    }
    for stmt in b.statements.as_mut_slice() {
        if stmt.span.hi != u32::MAX { continue; }
        let order = overlay.orders.get(crate::index(stmt.span.lo)).ok_or_else(invalid)?;
        let range = body.expr_ranges.get(order.call.ix()).ok_or_else(invalid)?;
        stmt.span.lo = range.start;
        stmt.span.hi = range.end;
        let (StmtKind::CallPoly { callee, args, .. } | StmtKind::TailCall { callee, args }
            | StmtKind::Intrinsic { callee, args, .. }) = stmt.kind else { continue };
        // Implicit capability conversions can inherit the same span.
        let target = air.callees.get(callee.index()).ok_or_else(invalid)?;
        let CalleeTarget::Direct(instance) = target else { continue };
        if instance.item != order.item { continue; }
        // A method's receiver precedes the written arguments. A tail call
        // can also carry hidden operands after the explicit interval.
        let end = order.receiver.checked_add(order.sources.len()).ok_or_else(invalid)?;
        let explicit = order.receiver..end;
        let source = view.operands.get(args.range()).and_then(|args| args.get(explicit.clone()))
            .ok_or_else(invalid)?;
        let formal = b.operands.as_mut_slice().get_mut(args.range()).and_then(|args| args.get_mut(explicit))
            .ok_or_else(invalid)?;
        for (dest, &index) in formal.iter_mut().zip(order.sources.iter()) {
            *dest = *source.get(index).ok_or_else(invalid)?;
        }
    }
    let projected = LinearGuard::dismiss(builder).finish();
    blaze_own::replace_linear(&mut air.body, projected).drop_with(alloc);
    air.body.check().map_err(BuildError::AirBody)?;
    Ok(LinearGuard::dismiss(air))
}

pub(super) fn lower_checked_to_air<'a>(
    entry: &CheckedBodyEntry<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: Alloc<'a>,
) -> Result<LoweredAir<Alloc<'a>>, BuildError> {
    project(entry, alloc, |body| {
        blaze_build::lower_checked_to_air(body, &entry.checked, sig, subst, adts, alloc)
    })
}

fn finish<'a>(
    entry: &CheckedBodyEntry<'_>,
    #[blaze::consumes] air: LoweredAir<Alloc<'a>>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: Alloc<'a>,
) -> Result<Built<Alloc<'a>>, BuildError> {
    use blaze_typeck::typed_body::{StmtKind, SuspendKind};

    let air = LinearGuard::new(air, |value| value.drop_with(alloc));
    // Match DirectStage::verify before Stage B loses the suspension's source.
    // Verified statements are in block order and project restored their spans.
    if entry.checked.suspends {
        let view = air.body.verify().map_err(BuildError::AirBody)?.view();
        if let Some(stmt) = view.statements.iter().find(|stmt| {
            matches!(stmt.kind, StmtKind::Suspend { kind: SuspendKind::Do { .. }, .. })
        }) {
            let body = entry.body_view();
            let index = body.exprs.iter().zip(body.expr_ranges).position(|(expr, range)| {
                matches!(expr, Expr::Do(_)) && range.start == stmt.span.lo && range.end == stmt.span.hi
            }).ok_or(BuildError::Malformed { what: "a .do suspension without its source expression" })?;
            let index = u32::try_from(index)
                .map_err(|_| BuildError::Malformed { what: "a .do expression index beyond u32" })?;
            return Err(BuildError::Unsupported {
                expr: ExprId(index), what: "a .do suspension outside the machine ABI",
            });
        }
    }
    let stage = blaze_build::build_air_stage_b(&air, subst, adts, None, alloc, alloc)?;
    let (func, _) = stage.lir.into_parts();
    let statics: &[ItemKey] = &stage.statics;
    let traps: &[blaze_code::record::TrapSource] = &[];
    Ok(Built {
        func,
        refs: stage.refs,
        statics: statics.to_vec_in(alloc),
        thread_locals: stage.statics.thread_locals().to_vec_in(alloc),
        vtables: stage.vtables,
        traps: traps.to_vec_in(alloc),
        copy_insts: 0,
    })
}

pub(super) fn build<'a>(
    entry: &CheckedBodyEntry<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: Alloc<'a>,
) -> Result<Built<Alloc<'a>>, BuildError> {
    if entry.arguments.is_none() {
        return blaze_build::build(&entry.body_view(), &entry.checked, sig, subst, adts, alloc);
    }
    lower_checked_to_air(entry, sig, subst, adts, alloc)
        .and_then(|air| finish(entry, air, subst, adts, alloc))
}

// The overlay's super lets disable plan_mono_outlines. Refuse even a stale
// helper request because independent region lowering bypasses project.
pub(super) fn build_mono_outline<'a>(
    entry: &CheckedBodyEntry<'_>,
    sig: &FnSig<'_>,
    target: blaze_build::MonoOutlineTarget,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: Alloc<'a>,
) -> Result<Built<Alloc<'a>>, BuildError> {
    if entry.arguments.is_some() {
        return Err(BuildError::Malformed { what: "an outline of a body with reordered named arguments" });
    }
    blaze_build::build_mono_outline(&entry.body_view(), &entry.checked, sig, target, subst, adts, alloc)
}

pub(super) fn build_closure<'a>(
    entry: &CheckedBodyEntry<'_>,
    ordinal: u32,
    which: FnTrait,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: Alloc<'a>,
) -> Result<Built<Alloc<'a>>, BuildError> {
    // Keep the builder's normal trait-strength checks and shim generation.
    let index = crate::index(ordinal);
    if entry.arguments.is_none() || entry.build_closures.get(index).map(|facts| facts.0) != Some(which) {
        return blaze_build::build_closure(
            &entry.body_view(), &entry.checked, ordinal, which, sig, subst, adts, alloc,
        );
    }
    let closure = *entry.checked.closures.column::<0>().get(index).ok_or_else(invalid)?;
    project(entry, alloc, |body| {
        blaze_build::lower_closure_to_air(body, &entry.checked, closure, which, subst, adts, alloc)
    }).and_then(|air| finish(entry, air, subst, adts, alloc))
}
