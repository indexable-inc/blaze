//! Structural Stage A ownership AIR for a checked body.

use blaze_flow::flow::{
    Block, BorrowKind, Flow, FlowBuilder, FlowError, Local, Operand, Place, PlaceMark,
    Proj, Span, StmtKind,
};
use blaze_own::cap::{BrandedVec, Vec};
use blaze_own::{Alloc, AllocFailure, BrandedAlloc, DropWith, LinearGuard};
use crate::zir::Guarded;
use core::alloc::Allocator;

use crate::body::RhsEvaluation;
use crate::{
    AdjustKind, BodyView, CaptureKind, CaptureProj, CheckError, Checked, Def, Expr, ExprId,
    List, Mutbl, Needs, Outcome, PNode, PTy, Pat, PatId, Places, Range, Stmt, TypeCtx, UnOp,
    UsingPassMode, World,
};

use super::{AdtCopyArgs, ClosureCopy, CopyWalk, Facts, Identity, Role, pty_is_copy};

/// The structural accesses and control flow from a checked body.
///
/// The production region lowering supplies the lifetime relations separately.
#[blaze::linear]
pub struct EmittedBorrowAir<'m> {
    pub air: Flow<Alloc<'m>>,
    pub locals_by_pat: Vec<(PatId, Local)>,
    pub identities: Vec<Identity>,
}

impl DropWith<Alloc<'_>> for EmittedBorrowAir<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.locals_by_pat.drop_with(alloc);
        self.identities.drop_with(alloc);
        drop(self.air);
    }
}

/// Keep allocation failures distinct from malformed input and flow builder errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BorrowAirError {
    Allocation(AllocFailure),
    Column(CheckError),
    Flow(FlowError),
    Regions(crate::region_facts::RegionsUnread),
    MissingField { expr: ExprId, insertion_point: usize },
    MissingPatDef { pat: PatId, insertion_point: usize },
}

/// A checked body, its diagnostics, or the questions needed to finish checking.
pub enum BorrowAirOutcome<'a, 'm> {
    Done { checked: Checked<'a>, air: Result<Guarded<'m, EmittedBorrowAir<'m>>, BorrowAirError> },
    Diagnosed(Checked<'a>),
    Need(Needs<'a>),
}

/// Emits structural AIR for a clean check and retains the checked record if emission fails.
pub fn check_with_borrow_air<'a, 'm, W: World, C: TypeCtx, F: Facts>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    alloc: Alloc<'a>,
    facts: &F,
    air_alloc: Alloc<'m>,
) -> Result<BorrowAirOutcome<'a, 'm>, CheckError> {
    Ok(match crate::check(body, world, ty, hints, alloc)? {
        Outcome::Done(checked) if checked.diags.is_empty() => {
            let air = checked.emit_borrow_air(body, facts, air_alloc);
            BorrowAirOutcome::Done { checked, air }
        }
        Outcome::Done(checked) => BorrowAirOutcome::Diagnosed(checked),
        Outcome::Need(needs) => BorrowAirOutcome::Need(needs),
    })
}

const INVALID: BorrowAirError = BorrowAirError::Flow(FlowError::InvalidStageA);
type Emit<T> = Result<T, BorrowAirError>;

fn flow_index(n: usize) -> Emit<u32> {
    crate::table_index(n).map_err(BorrowAirError::Column)
}

// Each recursive operand list has its own guard. A failed input or a closed
// control-flow path releases exactly the list built by this expression.
fn with_operands<A: Allocator>(
    alloc: A,
    f: impl for<'id> FnOnce(&BrandedAlloc<'id, A>, &mut BrandedVec<'id, Operand>) -> Emit<()>,
) -> Emit<()> {
    BrandedAlloc::scope(alloc, |cx| {
        let mut ops = LinearGuard::new(BrandedVec::<Operand>::new(), |v| v.free(cx));
        f(cx, &mut ops)
    })
}

pub fn emit_structural_air<'m, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
) -> Result<Guarded<'m, EmittedBorrowAir<'m>>, BorrowAirError> using alloc: Alloc<'m> {
    let args = flow_index(body.params.len())?;
    // Bound both the call stack and expansion of shared or cyclic input graphs.
    let nodes = body.exprs.len().saturating_add(body.pats.len()).saturating_add(body.stmts.len());
    if nodes > crate::machine::MAX_BODY_NODES || body.params.len() > body.pats.len() {
        return Err(INVALID);
    }
    let steps = nodes.saturating_mul(16).saturating_add(1024);
    let mut locals_by_pat = crate::scratch_vec(alloc);
    let mut identities = crate::scratch_vec(alloc);
    let mut bindings = crate::scratch_vec(alloc);
    let mut cleanup = crate::scratch_vec(alloc);
    let mut loops = crate::scratch_vec(alloc);
    let mut lower = Lower {
        depth: 0,
        steps,
        // Allow repeated returns even in small bodies, but bound the total
        // work of copying cleanups across every control-flow exit.
        exit_budget: Some(1 << 20),
        body,
        ck,
        facts,
        builder: FlowBuilder::new_in(args.checked_add(1).ok_or(INVALID)?, args, alloc),
        locals_by_pat: &mut locals_by_pat,
        identities: &mut identities,
        bindings: &mut bindings,
        cleanup: &mut cleanup,
        loops: &mut loops,
        open: false,
    };
    lower.bindings.try_resize(body.pats.len(), None).map_err(BorrowAirError::Allocation)?;
    lower.identities.try_push(Identity::Return).map_err(|r| BorrowAirError::Allocation(r.why))?;
    for arg in 1..=args {
        lower.identities.try_push(Identity::Arg(arg)).map_err(|r| BorrowAirError::Allocation(r.why))?;
    }
    let entry = lower.builder.block();
    lower.start(entry);
    for (index, &pat) in body.params.iter().enumerate() {
        let local = Local(flow_index(index)?.checked_add(1).ok_or(INVALID)?);
        let ty = lower.pat_ty(pat)?;
        if matches!(lower.node(ty)?, PNode::OutRef(_)) {
            lower.builder.mark_out_param(local);
        }
        let mut place = lower.builder.local(local.0);
        if matches!(body.pats.get(pat.ix()), Some(Pat::Tuple { .. } | Pat::TupleStruct { .. }
            | Pat::Struct { .. } | Pat::Record { .. } | Pat::Slice { .. }))
        {
            // Parameter patterns have no initializer expression. Only the head
            // records the references removed before type checking the product.
            let sig = facts.sig(body.owner).map_err(BorrowAirError::Regions)?;
            let heads = facts.region_tys().unwrap_or_else(|| ck.types.view());
            let PNode::FnPtr(list, _) = heads.node(sig.regions().col.ty()).map_err(BorrowAirError::Column)? else {
                return Err(INVALID);
            };
            let inputs = heads.list(list).map_err(BorrowAirError::Column)?;
            if !sig.well_formed() || sig.inputs() != args || inputs.len().checked_sub(1) != Some(body.params.len()) {
                return Err(INVALID);
            }
            let mut input = *inputs.get(index).ok_or(INVALID)?;
            while let PNode::Ref(mutbl, inner) = heads.node(input).map_err(BorrowAirError::Column)? {
                if inner.0 >= input.0 {
                    return Err(INVALID);
                }
                let mark = if mutbl == Mutbl::Not { PlaceMark::SharedDeref } else { PlaceMark::None };
                place = lower.builder.project_in(place, Proj::Deref, mark);
                input = inner;
            }
        }
        let span = lower.pat_span(pat);
        lower.cleanup.try_push(Cleanup::Local(local, span, false)).map_err(|r| BorrowAirError::Allocation(r.why))?;
        lower.bind(pat, Some((place, ty)), false)?;
    }
    let ret = lower.builder.local(0);
    lower.expr(body.root, ret)?;
    if lower.open {
        lower.return_(lower.expr_span(body.root))?;
    }
    let air = lower.builder.finish().map_err(BorrowAirError::Flow)?;
    Ok(Guarded::new(EmittedBorrowAir {
        air,
        locals_by_pat: LinearGuard::dismiss(locals_by_pat),
        identities: LinearGuard::dismiss(identities),
    }, alloc))
}

#[derive(Clone, Copy)]
enum Cleanup {
    Local(Local, Span, bool),
    Defer(ExprId),
    RunningDefer,
}

#[derive(Clone, Copy)]
struct LoopTarget {
    expr: ExprId,
    head: Block,
    exit: Block,
    dest: Place,
    scope: usize,
    has_break: bool,
}

struct Lower<'a, 'b, 'c, 'm, F: Facts> {
    body: &'a BodyView<'b>,
    ck: &'a Checked<'c>,
    facts: &'a F,
    builder: FlowBuilder<Alloc<'m>>,
    locals_by_pat: &'a mut Vec<(PatId, Local)>,
    identities: &'a mut Vec<Identity>,
    bindings: &'a mut Vec<Option<Local>>,
    cleanup: &'a mut Vec<Cleanup>,
    loops: &'a mut Vec<LoopTarget>,
    open: bool,
    depth: u32,
    steps: usize,
    exit_budget: Option<usize>,
}

impl<'m, F: Facts> Lower<'_, '_, '_, 'm, F> {
    fn expr_span(&self, e: ExprId) -> Span {
        span(self.body.expr_ranges.get(e.ix()))
    }

    fn pat_span(&self, p: PatId) -> Span {
        span(self.body.pat_ranges.get(p.ix()))
    }

    fn expr_ty(&self, e: ExprId) -> Emit<PTy> {
        self.ck.expr_ty.get(e.ix()).copied().ok_or(INVALID)
    }

    fn pat_ty(&self, p: PatId) -> Emit<PTy> {
        self.ck.pat_ty.get(p.ix()).copied().ok_or(INVALID)
    }

    fn node(&self, ty: PTy) -> Emit<PNode> {
        self.ck.types.view().node(ty).map_err(BorrowAirError::Column)
    }

    fn operand(&self, place: Place, ty: PTy) -> Emit<Operand> using alloc: Alloc<'m> {
        let types = self.ck.types.view();
        let copy = pty_is_copy(
            CopyWalk {
                facts: self.facts,
                copy_memo: &[],
                adt_args: AdtCopyArgs::Facts,
                closures: ClosureCopy::ByValueCaptures {
                    owner: self.body.owner,
                    ck: self.ck,
                    cap_offsets: &[],
                    cap_rows: &[],
                },
                alloc,
            },
            ty,
            |ty| types.node(ty).ok(),
            |list| types.list(list).ok(),
            |_| INVALID,
        )?;
        Ok(if copy { Operand::Copy(place) } else { Operand::Move(place) })
    }

    fn local(&mut self, identity: Identity, span: Span) -> Emit<Local> using alloc: Alloc<'m> {
        let local = self.builder.add_local();
        self.identities.try_push(identity).map_err(|r| BorrowAirError::Allocation(r.why))?;
        self.builder.stmt(StmtKind::StorageLive(local), span);
        self.cleanup.try_push(Cleanup::Local(local, span, true)).map_err(|r| BorrowAirError::Allocation(r.why))?;
        Ok(local)
    }

    fn temp(&mut self, e: ExprId, role: Role) -> Emit<Place> using alloc: Alloc<'m> {
        let local = self.local(Identity::Temp(e, role), self.expr_span(e))?;
        Ok(self.builder.local(local.0))
    }

    fn binding(&self, p: PatId) -> Emit<Place> {
        let local = self.bindings.get(p.ix()).copied().flatten().ok_or(INVALID)?;
        Ok(self.builder.local(local.0))
    }

    fn start(&mut self, block: Block) {
        self.builder.start(block);
        self.open = true;
    }

    fn goto(&mut self, target: Block, span: Span) -> bool {
        if self.open {
            self.builder.goto(target, span);
            self.open = false;
            return true;
        }
        false
    }

    fn switch(&mut self, on: Place, targets: &[Block], span: Span) {
        self.builder.switch(on, targets, span);
        self.open = false;
    }

    fn abort(&mut self, span: Span) {
        self.builder.stmt(StmtKind::Unreachable, span);
        self.open = false;
    }

    fn clean(&mut self, mark: usize) -> Emit<()> using alloc: Alloc<'m> {
        for index in (mark..self.cleanup.len()).rev() {
            if !self.open {
                break;
            }
            // Local drops and already-running defers never call enter().
            if self.exit_budget.is_none() {
                self.steps = self.steps.checked_sub(1).ok_or(INVALID)?;
            }
            match *self.cleanup.get(index).ok_or(INVALID)? {
                Cleanup::Local(local, span, storage) => {
                    self.builder.stmt(StmtKind::Drop(self.builder.local(local.0)), span);
                    if storage {
                        self.builder.stmt(StmtKind::StorageDead(local), span);
                    }
                }
                Cleanup::Defer(e) => {
                    let mark = self.cleanup.len();
                    *self.cleanup.get_mut(index).ok_or(INVALID)? = Cleanup::RunningDefer;
                    // A defer can register another defer whose cleanup runs
                    // after expr returns. Keep this frame charged through leave.
                    self.enter()?;
                    let result = self.discard(e);
                    self.depth -= 1;
                    result?;
                    self.cleanup.truncate(mark);
                    *self.cleanup.get_mut(index).ok_or(INVALID)? = Cleanup::Defer(e);
                }
                Cleanup::RunningDefer => {}
            }
        }
        Ok(())
    }

    fn leave(&mut self, mark: usize) -> Emit<()> using alloc: Alloc<'m> {
        self.clean(mark)?;
        self.cleanup.truncate(mark);
        Ok(())
    }

    // While exit_budget is None, steps holds the shared cleanup balance.
    // Nested exits spend it directly. Only the outer exit restores the body walk.
    fn clean_exit(&mut self, mark: usize) -> Emit<()> using alloc: Alloc<'m> {
        let Some(budget) = self.exit_budget.take() else {
            return self.clean(mark);
        };
        let remaining = core::mem::replace(&mut self.steps, budget);
        let result = self.clean(mark);
        self.exit_budget = Some(core::mem::replace(&mut self.steps, remaining));
        result
    }

    fn return_(&mut self, span: Span) -> Emit<()> using alloc: Alloc<'m> {
        self.clean_exit(0)?;
        if self.open {
            self.builder.ret(span);
            self.open = false;
        }
        Ok(())
    }

    fn borrow(&mut self, dest: Place, place: Place, kind: BorrowKind, span: Span) {
        let origin = self.builder.origin(false);
        self.builder.borrow(dest, kind, place, origin, span);
    }

    fn deref(&mut self, place: Place, ty: PTy) -> Emit<Place> {
        let node = self.node(ty)?;
        let (proj, mark) = if let PNode::Adt(key, _) = node {
            if !self.facts.adt(key).ok_or(INVALID)?.is_box {
                return Err(INVALID);
            }
            (Proj::DerefBox, PlaceMark::None)
        } else if matches!(node, PNode::Ref(Mutbl::Not, _) | PNode::Ptr(..)) {
            (Proj::Deref, PlaceMark::SharedDeref)
        } else if matches!(node, PNode::Ref(Mutbl::Mut, _) | PNode::OutRef(_)) {
            (Proj::Deref, PlaceMark::None)
        } else {
            return Err(INVALID);
        };
        Ok(self.builder.project_in(place, proj, mark))
    }

    fn field(&mut self, place: Place, ty: PTy, field: u32) -> Emit<Place> {
        let mut proj = Proj::Field(field);
        let mut mark = PlaceMark::None;
        if let PNode::Adt(key, _) = self.node(ty)? {
            let adt = self.facts.adt(key).ok_or(INVALID)?;
            if adt.drop_impl {
                mark = PlaceMark::DropField;
            }
            if adt.union {
                // Same overlapping projection as blaze-borrow::lower::field.
                proj = Proj::Subslice { from: field, to: field, from_end: false };
            }
        }
        Ok(self.builder.project_in(place, proj, mark))
    }

    fn path_place(&self, e: ExprId) -> bool {
        let ids = self.ck.expr_defs.column::<0>();
        ids.binary_search(&e)
            .ok()
            .and_then(|row| self.ck.expr_defs.column::<1>().get(row))
            .is_some_and(|def| matches!(def, Def::Static(..)))
    }

    fn base_place(&mut self, e: ExprId) -> Emit<Option<(Place, PTy)>> using alloc: Alloc<'m> {
        let ty = self.expr_ty(e)?;
        let expr = *self.body.exprs.get(e.ix()).ok_or(INVALID)?;
        let place = match expr {
            Expr::Local(p) => self.binding(p)?,
            Expr::Paren(inner) => return self.place(inner),
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                let Some((place, base_ty)) = self.place(base)? else { return Ok(None) };
                let field = if let Expr::TupleField { index, .. } = expr {
                    index
                } else {
                    let row = self.ck.fields.column::<0>().binary_search(&e)
                        .map_err(|insertion_point| BorrowAirError::MissingField { expr: e, insertion_point })?;
                    *self.ck.fields.column::<2>().get(row).ok_or(INVALID)?
                };
                self.field(place, base_ty, field)?
            }
            Expr::Index { base, index } => {
                let Some((place, base_ty)) = self.place(base)? else { return Ok(None) };
                self.discard(index)?;
                if !self.open {
                    return Ok(None);
                }
                let mark = if matches!(self.node(base_ty)?, PNode::Slice(_)) {
                    PlaceMark::SliceElement
                } else {
                    PlaceMark::None
                };
                self.builder.project_in(place, Proj::Index, mark)
            }
            Expr::Unary { op: UnOp::Deref, operand } => {
                let Some((place, ptr)) = self.place(operand)? else { return Ok(None) };
                self.deref(place, ptr)?
            }
            Expr::Missing | Expr::Lit(_) | Expr::Path(_) | Expr::Block { .. }
            | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
            | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
            | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. }
            | Expr::Unary { op: UnOp::Not | UnOp::Neg, .. } | Expr::Binary { .. }
            | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
            | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
            | Expr::Struct { .. } | Expr::Record { .. } | Expr::Closure { .. }
            | Expr::FormatArgs { .. } | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_)
            | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. }
            | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
            | Expr::Asm { .. } => {
                let place = self.temp(e, Role::Value)?;
                self.raw_expr(e, place)?;
                place
            }
        };
        Ok(self.open.then_some((place, ty)))
    }

    fn adjust_rows(&self, e: ExprId) -> core::ops::Range<usize> {
        let ids = self.ck.adjusts.column::<0>();
        ids.partition_point(|id| *id < e)..ids.partition_point(|id| *id <= e)
    }

    fn enter(&mut self) -> Emit<()> {
        if self.depth >= crate::machine::RECURSION_LIMIT {
            return Err(INVALID);
        }
        self.steps = self.steps.checked_sub(1).ok_or(INVALID)?;
        self.depth += 1;
        Ok(())
    }

    fn place(&mut self, e: ExprId) -> Emit<Option<(Place, PTy)>> using alloc: Alloc<'m> {
        self.enter()?;
        let base = self.base_place(e);
        self.depth -= 1;
        let Some((mut place, mut ty)) = base? else { return Ok(None) };
        let span = self.expr_span(e);
        for row in self.adjust_rows(e) {
            let out = *self.ck.adjusts.column::<2>().get(row).ok_or(INVALID)?;
            place = match *self.ck.adjusts.column::<1>().get(row).ok_or(INVALID)? {
                AdjustKind::Deref { .. } => self.deref(place, ty)?,
                AdjustKind::Borrow { mutbl, raw, .. } => {
                    let dest = self.temp(e, Role::Borrow)?;
                    if raw {
                        self.builder.mention(place, span);
                        self.builder.assign(dest, Operand::Const, span);
                    } else {
                        self.borrow(dest, place, borrow_kind(mutbl), span);
                    }
                    dest
                }
                AdjustKind::NeverToAny | AdjustKind::ReifyFnPointer
                | AdjustKind::ClosureFnPointer | AdjustKind::UnsafeFnPointer
                | AdjustKind::MutToConstPointer | AdjustKind::Unsize
                | AdjustKind::UnionInject { .. } | AdjustKind::UnionWiden
                | AdjustKind::RecordProject | AdjustKind::UniformityWiden => {
                    let dest = self.temp(e, Role::Value)?;
                    self.builder.assign(dest, self.operand(place, ty)?, span);
                    dest
                }
            };
            ty = out;
        }
        Ok(Some((place, ty)))
    }

    fn expr(&mut self, e: ExprId, dest: Place) -> Emit<()> using alloc: Alloc<'m> {
        if !self.open {
            return Ok(());
        }
        if !self.adjust_rows(e).is_empty()
            || self.path_place(e)
            || matches!(
                self.body.exprs.get(e.ix()).ok_or(INVALID)?,
                Expr::Local(_)
                    | Expr::Field { .. }
                    | Expr::TupleField { .. }
                    | Expr::Index { .. }
                    | Expr::Unary { op: UnOp::Deref, .. }
            )
        {
            if let Some((place, ty)) = self.place(e)? {
                self.builder.assign(dest, self.operand(place, ty)?, self.expr_span(e));
            }
            return Ok(());
        }
        self.enter()?;
        let result = self.raw_expr(e, dest);
        self.depth -= 1;
        result
    }

    fn discard(&mut self, e: ExprId) -> Emit<()> using alloc: Alloc<'m> {
        let mark = self.cleanup.len();
        let dest = self.temp(e, Role::Value)?;
        self.expr(e, dest)?;
        self.leave(mark)
    }

    fn inputs<'id>(
        &mut self, cx: &BrandedAlloc<'id, Alloc<'m>>, exprs: &[ExprId], ops: &mut BrandedVec<'id, Operand>,
    ) -> Emit<()> using alloc: Alloc<'m> {
        for &e in exprs {
            if !self.open {
                break;
            }
            let dest = self.temp(e, Role::Value)?;
            self.expr(e, dest)?;
            ops.try_push(cx, Operand::Move(dest)).map_err(|r| BorrowAirError::Allocation(r.why))?;
        }
        Ok(())
    }

    fn using_inputs<'id>(
        &mut self, cx: &BrandedAlloc<'id, Alloc<'m>>, call: ExprId, ops: &mut BrandedVec<'id, Operand>, span: Span,
    ) -> Emit<()> using alloc: Alloc<'m> {
        let ck = self.ck;
        for arg in ck.call_using_args_of(call) {
            if let UsingPassMode::CanonicalDefault { by_ref, .. } = arg.pass {
                if by_ref {
                    let witness = self.temp(call, Role::Value)?;
                    self.builder.assign(witness, Operand::Const, span);
                    let dest = self.temp(call, Role::Borrow)?;
                    self.borrow(dest, witness, BorrowKind::Shared, span);
                    ops.try_push(cx, Operand::Move(dest)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                } else {
                    ops.try_push(cx, Operand::Const).map_err(|r| BorrowAirError::Allocation(r.why))?;
                }
                continue;
            }
            let mut place = self.binding(arg.binding)?;
            let ty = *ck.local_ty.get(arg.binding.ix()).ok_or(INVALID)?;
            let (reborrow, mutbl) = match arg.pass {
                UsingPassMode::CopyLocal => {
                    ops.try_push(cx, self.operand(place, ty)?).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    continue;
                }
                UsingPassMode::Borrow { mutbl } => (false, mutbl),
                UsingPassMode::Reborrow { mutbl } => (true, mutbl),
                UsingPassMode::Convert { reborrow, .. } | UsingPassMode::Unsize { reborrow } => {
                    (reborrow, Mutbl::Not)
                }
                UsingPassMode::CanonicalDefault { .. } => return Err(INVALID),
            };
            if reborrow {
                place = self.deref(place, ty)?;
            }
            let mut dest = self.temp(call, Role::Borrow)?;
            self.borrow(dest, place, borrow_kind(mutbl), span);
            if matches!(arg.pass, UsingPassMode::Convert { .. }) {
                let result = self.temp(call, Role::Result)?;
                self.builder.call(&[Operand::Copy(dest)], result, span);
                dest = result;
            }
            ops.try_push(cx, Operand::Move(dest)).map_err(|r| BorrowAirError::Allocation(r.why))?;
        }
        Ok(())
    }

    fn bind(&mut self, root: PatId, root_source: Option<(Place, PTy)>, guarded: bool) -> Emit<()> using alloc: Alloc<'m> {
        BrandedAlloc::scope(alloc, |cx| self.bind_in(cx, root, root_source, guarded))
    }

    fn bind_in(
        &mut self, cx: &BrandedAlloc<'_, Alloc<'m>>, root: PatId, root_source: Option<(Place, PTy)>, guarded: bool,
    ) -> Emit<()> using alloc: Alloc<'m> {
        enum Task {
            Bind(PatId, Option<Place>, PTy),
            Start(Block),
            Finish(Block, Span),
        }
        // The pattern checker unifies same-name bindings in or-patterns.
        // Each alternative initializes that local on its own CFG predecessor.
        let mut named = Guarded::new(blaze_hash::cap::Map::<crate::Name, Local>::new(), alloc);
        let mut alternatives = false;
        let mut work = LinearGuard::new(BrandedVec::<Task>::new(), |v| v.free(cx));
        let incoming = root_source.map_or(self.pat_ty(root)?, |s| s.1);
        work.try_push(cx, Task::Bind(root, root_source.map(|s| s.0), incoming)).map_err(|r| BorrowAirError::Allocation(r.why))?;
        while let Some(task) = work.pop() {
            self.steps = self.steps.checked_sub(1).ok_or(INVALID)?;
            if work.len() > self.steps {
                return Err(INVALID);
            }
            let (p, source, incoming) = match task {
                Task::Bind(p, source, incoming) => (p, source, incoming),
                Task::Start(block) => {
                    self.start(block);
                    continue;
                }
                Task::Finish(join, span) => {
                    self.goto(join, span);
                    continue;
                }
            };
            let span = self.pat_span(p);
            let ty = self.pat_ty(p)?;
            match *self.body.pats.get(p.ix()).ok_or(INVALID)? {
                Pat::Bind { ann, sub, name, .. } => {
                    let local = match named.get(&name).copied() {
                        Some(local) => {
                            self.builder.stmt(StmtKind::StorageLive(local), span);
                            local
                        }
                        None => {
                            let local = if let Some(local) = *self.bindings.get(p.ix()).ok_or(INVALID)? {
                                self.builder.stmt(StmtKind::StorageLive(local), span);
                                self.cleanup.try_push(Cleanup::Local(local, span, true)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                                local
                            } else {
                                self.local(Identity::Binding(p), span)?
                            };
                            if alternatives {
                                let _ = named.value_mut().try_insert(name, local).map_err(|r| BorrowAirError::Allocation(r.why))?;
                            }
                            local
                        }
                    };
                    let slot = self.bindings.get_mut(p.ix()).ok_or(INVALID)?;
                    if slot.is_none() {
                        *slot = Some(local);
                        self.locals_by_pat.try_push((p, local)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    }
                    let dest = self.builder.local(local.0);
                    let binding_ty = *self.ck.local_ty.get(p.ix()).ok_or(INVALID)?;
                    if let Some(place) = source {
                        let mode = if let PNode::Ref(mutbl, inner) = self.node(binding_ty)? {
                            ann.by_ref.or((inner == ty && ty != binding_ty).then_some(mutbl))
                        } else {
                            ann.by_ref
                        };
                        if let Some(mutbl) = mode {
                            self.borrow(dest, place, borrow_kind(mutbl), span);
                        } else {
                            let operand = self.operand(place, binding_ty)?;
                            // A guard can reject the arm. Until Stage A has guard
                            // aliases, never move from the scrutinee before it passes.
                            if guarded && matches!(operand, Operand::Move(_)) {
                                return Err(INVALID);
                            }
                            self.builder.assign(dest, operand, span);
                        }
                    }
                    if let Some(sub) = sub {
                        work.try_push(cx, Task::Bind(sub, source, incoming)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    }
                }
                Pat::Ref { inner, .. } => {
                    let source = source.map(|place| self.deref(place, ty)).transpose()?;
                    let PNode::Ref(_, referent) = self.node(ty)? else { return Err(INVALID) };
                    work.try_push(cx, Task::Bind(inner, source, referent)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                }
                Pat::Tuple { elems, rest } | Pat::TupleStruct { elems, rest, .. } => {
                    let (source, ty) = self.pattern_base(source, incoming)?;
                    let (source, variant) = self.variant(p, source, ty)?;
                    let count = if let PNode::Tuple(list) = self.node(ty)? {
                        list.len
                    } else if let PNode::Adt(key, _) = self.node(ty)? {
                        if rest.is_some_and(|r| r < elems.len) {
                            self.facts.field_count(key, variant).ok_or(INVALID)?
                        } else {
                            elems.len
                        }
                    } else {
                        return Err(INVALID);
                    };
                    let elems = self.body.pat_list(elems).map_err(BorrowAirError::Column)?;
                    let base = work.len();
                    if elems.len() > self.steps.saturating_sub(base) {
                        return Err(INVALID);
                    }
                    for (i, &child) in elems.iter().enumerate() {
                        let mut field = flow_index(i)?;
                        if rest.is_some_and(|rest| field >= rest) {
                            let len = flow_index(elems.len())?;
                            field = field.checked_add(count.checked_sub(len).ok_or(INVALID)?).ok_or(INVALID)?;
                        }
                        let place =
                            source.map(|place| self.field(place, ty, field)).transpose()?;
                        let field_ty = self.field_pat_ty(ty, variant, field, child)?;
                        work.try_push(cx, Task::Bind(child, place, field_ty)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    }
                    work.get_mut(base..).ok_or(INVALID)?.reverse();
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let (source, ty) = self.pattern_base(source, incoming)?;
                    let (source, variant) = self.variant(p, source, ty)?;
                    let fields = self.body.field_pat_list(fields).map_err(BorrowAirError::Column)?;
                    let base = work.len();
                    if fields.len() > self.steps.saturating_sub(base) {
                        return Err(INVALID);
                    }
                    for field in fields {
                        let index = if let PNode::Adt(key, _) = self.node(ty)? {
                            self.facts.field(key, variant, field.name)
                        } else if let PNode::Record(schema, _) = self.node(ty)? {
                            self.ck.types.view().record_field_index(schema, field.name)
                        } else {
                            return Err(INVALID);
                        };
                        let index = index.ok_or(INVALID)?;
                        let place = source.map(|place| self.field(place, ty, index)).transpose()?;
                        let field_ty = self.field_pat_ty(ty, variant, index, field.pat)?;
                        work.try_push(cx, Task::Bind(field.pat, place, field_ty)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    }
                    work.get_mut(base..).ok_or(INVALID)?.reverse();
                }
                Pat::Slice { elems, rest } => {
                    let (source, ty) = self.pattern_base(source, incoming)?;
                    let slice = matches!(self.node(ty)?, PNode::Slice(_));
                    let (PNode::Array(element, _) | PNode::Slice(element)) = self.node(ty)? else {
                        return Err(INVALID);
                    };
                    let elems = self.body.pat_list(elems).map_err(BorrowAirError::Column)?;
                    let len = flow_index(elems.len())?;
                    if rest.is_some_and(|r| r >= len) {
                        return Err(INVALID);
                    }
                    let min_length =
                        len.checked_sub(u32::from(rest.is_some())).ok_or(INVALID)?;
                    let mark = if slice { PlaceMark::SliceElement } else { PlaceMark::None };
                    let base = work.len();
                    if elems.len() > self.steps.saturating_sub(base) {
                        return Err(INVALID);
                    }
                    for (i, &child) in elems.iter().enumerate() {
                        let i = flow_index(i)?;
                        let proj = match rest {
                            Some(rest) if i == rest => {
                                Proj::Subslice { from: i, to: len - i - 1, from_end: true }
                            }
                            Some(rest) if i > rest => {
                                Proj::ConstantIndex { offset: len - i, min_length, from_end: true }
                            }
                            Some(_) | None => Proj::ConstantIndex { offset: i, min_length, from_end: false },
                        };
                        let place =
                            source.map(|place| self.builder.project_in(place, proj, mark));
                        let ty = if rest == Some(i) { self.pat_ty(child)? } else { element };
                        work.try_push(cx, Task::Bind(child, place, ty)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    }
                    work.get_mut(base..).ok_or(INVALID)?.reverse();
                }
                Pat::Or { alts } => {
                    alternatives = true;
                    let alts = self.body.pat_list(alts).map_err(BorrowAirError::Column)?;
                    let on = source.ok_or(INVALID)?;
                    if alts.is_empty() || alts.len() > self.steps.saturating_sub(work.len()).saturating_sub(1) / 3 {
                        return Err(INVALID);
                    }
                    let join = self.builder.block();
                    let mut targets = LinearGuard::new(BrandedVec::<Block>::new(), |v| v.free(cx));
                    for _ in alts {
                        targets.try_push(cx, self.builder.block()).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    }
                    self.switch(on, &targets, span);
                    work.try_push(cx, Task::Start(join)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    for (&alt, &block) in alts.iter().zip(targets.iter()).rev() {
                        work.try_push(cx, Task::Finish(join, span)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                        work.try_push(cx, Task::Bind(alt, source, incoming)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                        work.try_push(cx, Task::Start(block)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    }
                }
                Pat::Lit(_)
                | Pat::NegLit(_)
                | Pat::Path(_)
                | Pat::Range { .. }
                | Pat::Regex { .. }
                | Pat::Wild => {
                    if let Some(place) = source {
                        self.builder.mention(place, span);
                    }
                }
                Pat::Missing => return Err(INVALID),
            }
        }
        Ok(())
    }

    // pat_ty is already peeled. Recover the incoming type before projecting
    // through a nested product, where an implicit dereference changes the place.
    fn field_pat_ty(&self, ty: PTy, variant: u32, field: u32, child: PatId) -> Emit<PTy> {
        let tys = self.ck.types.view();
        let node = self.node(ty)?;
        if let PNode::Tuple(l) | PNode::Record(_, l) = node {
            return tys.list(l).map_err(BorrowAirError::Column)?.get(crate::u32_to_usize(field)).copied().ok_or(INVALID);
        }
        let PNode::Adt(k, args) = node else { return Err(INVALID) };
        if matches!(self.body.pats.get(child.ix()), Some(Pat::Bind { sub: None, .. } | Pat::Wild)) {
            return self.pat_ty(child);
        }
        match self.facts.field_lead(k, variant, field) {
            Some(super::FieldLead::Plain) => self.pat_ty(child),
            Some(super::FieldLead::Param(i)) => {
                tys.list(args).map_err(BorrowAirError::Column)?.get(crate::u32_to_usize(i)).copied().ok_or(INVALID)
            }
            Some(super::FieldLead::Ref { .. } | super::FieldLead::Unread) | None => Err(INVALID),
        }
    }

    fn pattern_base(
        &mut self,
        mut source: Option<Place>,
        mut ty: PTy,
    ) -> Emit<(Option<Place>, PTy)> {
        while let PNode::Ref(_, inner) = self.node(ty)? {
            if inner.0 >= ty.0 {
                return Err(INVALID);
            }
            source = source.map(|place| self.deref(place, ty)).transpose()?;
            ty = inner;
        }
        Ok((source, ty))
    }

    fn variant(
        &mut self,
        pat: PatId,
        source: Option<Place>,
        ty: PTy,
    ) -> Emit<(Option<Place>, u32)> {
        if let PNode::Adt(key, _) = self.node(ty)? {
            if self.facts.adt(key).ok_or(INVALID)?.is_enum {
                let row = self.ck.pat_defs.column::<0>().binary_search(&pat)
                    .map_err(|insertion_point| BorrowAirError::MissingPatDef { pat, insertion_point })?;
                let Def::Ctor { adt, variant, .. } = *self.ck.pat_defs.column::<1>().get(row).ok_or(INVALID)? else {
                    return Err(INVALID);
                };
                if adt != key {
                    return Err(INVALID);
                }
                return Ok((source.map(|p| self.builder.project(p, Proj::Downcast(variant))), variant));
            }
        }
        Ok((source, 0))
    }

    fn init_pattern(&mut self, p: PatId, init: Option<ExprId>, else_: Option<ExprId>) -> Emit<()> using alloc: Alloc<'m> {
        let source = match init {
            Some(e) => self.place(e)?,
            None => None,
        };
        if !self.open {
            return Ok(());
        }
        if let (Some((place, _)), Some(other)) = (source, else_) {
            let success = self.builder.block();
            let failure = self.builder.block();
            let span = self.pat_span(p);
            self.switch(place, &[success, failure], span);
            self.start(failure);
            self.discard(other)?;
            if self.open {
                self.abort(span);
            }
            self.start(success);
        }
        self.bind(p, source, false)
    }

    fn block(&mut self, stmts: List, tail: Option<ExprId>, dest: Place, span: Span) -> Emit<()> using alloc: Alloc<'m> {
        let mark = self.cleanup.len();
        for &id in self.body.stmt_list(stmts).map_err(BorrowAirError::Column)? {
            if !self.open {
                break;
            }
            match *self.body.stmts.get(id.ix()).ok_or(INVALID)? {
                Stmt::Let { pat, init, else_, .. } => self.init_pattern(pat, init, else_)?,
                Stmt::Expr { expr, .. } => {
                    if let Some(Expr::Defer(body)) = self.body.exprs.get(expr.ix()) {
                        self.cleanup.try_push(Cleanup::Defer(*body)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    } else {
                        self.discard(expr)?;
                    }
                }
                Stmt::Item => {}
            }
        }
        if self.open {
            match tail {
                Some(e) => self.expr(e, dest)?,
                None => {
                    self.builder.assign(dest, Operand::Const, span);
                }
            }
        }
        self.leave(mark)
    }

    fn if_expr(
        &mut self,
        cond: ExprId,
        then: ExprId,
        other: Option<ExprId>,
        dest: Place,
        span: Span,
    ) -> Emit<()> using alloc: Alloc<'m> {
        let mark = self.cleanup.len();
        let (on, binding) = if let Expr::Let { pat, init } = *self.body.exprs.get(cond.ix()).ok_or(INVALID)? {
            let Some((on, ty)) = self.place(init)? else { return self.leave(mark) };
            (on, Some((pat, ty)))
        } else {
            let Some((on, _)) = self.place(cond)? else { return self.leave(mark) };
            (on, None)
        };
        let yes = self.builder.block();
        let no = self.builder.block();
        let join = self.builder.block();
        let branch = self.cleanup.len();
        self.switch(on, &[yes, no], span);
        self.start(yes);
        if let Some((pat, ty)) = binding {
            self.bind(pat, Some((on, ty)), false)?;
        }
        self.expr(then, dest)?;
        self.leave(branch)?;
        let yes_live = self.goto(join, span);
        self.start(no);
        match other {
            Some(other) => self.expr(other, dest)?,
            None => {
                self.builder.assign(dest, Operand::Const, span);
            }
        }
        self.leave(branch)?;
        let no_live = self.goto(join, span);
        self.start(join);
        if !yes_live && !no_live {
            self.abort(span);
        }
        self.leave(mark)
    }

    fn match_expr(&mut self, scrutinee: ExprId, arms: List, dest: Place, span: Span) -> Emit<()> using alloc: Alloc<'m> {
        let mark = self.cleanup.len();
        let Some((on, ty)) = self.place(scrutinee)? else { return self.leave(mark) };
        let arms = self.body.arm_list(arms).map_err(BorrowAirError::Column)?;
        let join = self.builder.block();
        let mut live = false;
        for arm in arms {
            let matched = self.builder.block();
            let next = self.builder.block();
            let branch = self.cleanup.len();
            self.switch(on, &[matched, next], self.pat_span(arm.pat));
            self.start(matched);
            self.bind(arm.pat, Some((on, ty)), arm.guard.is_some())?;
            if let Some(guard) = arm.guard {
                if let Some((guard, _)) = self.place(guard)? {
                    let accepted = self.builder.block();
                    let rejected = self.builder.block();
                    self.switch(guard, &[accepted, rejected], span);
                    self.start(rejected);
                    self.clean(branch)?;
                    self.goto(next, span);
                    self.start(accepted);
                }
            }
            self.expr(arm.body, dest)?;
            self.leave(branch)?;
            live |= self.goto(join, span);
            self.start(next);
        }
        self.abort(span);
        self.start(join);
        if !live {
            self.abort(span);
        }
        self.leave(mark)
    }

    fn loop_expr(&mut self, e: ExprId, body: ExprId, dest: Place, span: Span) -> Emit<()> using alloc: Alloc<'m> {
        let head = self.builder.block();
        let exit = self.builder.block();
        let scope = self.cleanup.len();
        self.loops.try_push(LoopTarget { expr: e, head, exit, dest, scope, has_break: false }).map_err(|r| BorrowAirError::Allocation(r.why))?;
        self.goto(head, span);
        self.start(head);
        self.discard(body)?;
        self.goto(head, span);
        let target = self.loops.pop().ok_or(INVALID)?;
        self.start(exit);
        if !target.has_break {
            self.abort(span);
        }
        Ok(())
    }

    fn captures(&mut self, e: ExprId, dest: Place, span: Span) -> Emit<()> using alloc: Alloc<'m> {
        let ck = self.ck;
        with_operands(alloc, |cx, ops| {
            for capture in ck.env_fields_by::<Places>(e) {
                let mut place = self.binding(capture.base)?;
                for i in 0..capture.len {
                    let ty = capture.ty_before(ck, i).ok_or(INVALID)?;
                    place = match capture.proj(ck, i).ok_or(INVALID)?.0 {
                        CaptureProj::Deref => self.deref(place, ty)?,
                        CaptureProj::Field { variant, field } => {
                            if matches!(self.node(ty)?, PNode::Adt(key, _) if self.facts.adt(key).ok_or(INVALID)?.is_enum)
                            {
                                place = self.builder.project(place, Proj::Downcast(variant));
                            }
                            self.field(place, ty, field)?
                        }
                        CaptureProj::Index => self.builder.project(place, Proj::Index),
                    };
                }
                match capture.how {
                    CaptureKind::ByValue => {
                        ops.try_push(cx, self.operand(place, capture.place_ty(ck).ok_or(INVALID)?)?).map_err(|r| BorrowAirError::Allocation(r.why))?
                    }
                    how @ (CaptureKind::ByRef | CaptureKind::ByMutRef) => {
                        let temp = self.temp(e, Role::Borrow)?;
                        let kind = if how == CaptureKind::ByRef {
                            BorrowKind::Shared
                        } else {
                            BorrowKind::Mut
                        };
                        self.borrow(temp, place, kind, span);
                        ops.try_push(cx, Operand::Move(temp)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                    }
                }
            }
            self.builder.aggregate(dest, ops, span);
            Ok(())
        })
    }

    fn raw_expr(&mut self, e: ExprId, dest: Place) -> Emit<()> using alloc: Alloc<'m> {
        let span = self.expr_span(e);
        let expr = *self.body.exprs.get(e.ix()).ok_or(INVALID)?;
        match expr {
            Expr::Block { stmts, tail, .. } => self.block(stmts, tail, dest, span)?,
            Expr::Paren(inner) => self.expr(inner, dest)?,
            Expr::If { cond, then, else_ } => self.if_expr(cond, then, else_, dest, span)?,
            Expr::Match { scrutinee, arms } => self.match_expr(scrutinee, arms, dest, span)?,
            Expr::Loop { body } => self.loop_expr(e, body, dest, span)?,
            Expr::Break { value, target } => {
                let index = self.loops.iter().rposition(|t| t.expr == target).ok_or(INVALID)?;
                let target = *self.loops.get(index).ok_or(INVALID)?;
                match value {
                    Some(value) => self.expr(value, target.dest)?,
                    None => {
                        self.builder.assign(target.dest, Operand::Const, span);
                    }
                }
                self.clean_exit(target.scope)?;
                let reached_exit = self.goto(target.exit, span);
                self.loops.get_mut(index).ok_or(INVALID)?.has_break |= reached_exit;
            }
            Expr::Continue { target } => {
                let target =
                    self.loops.iter().rfind(|t| t.expr == target).copied().ok_or(INVALID)?;
                self.clean_exit(target.scope)?;
                self.goto(target.head, span);
            }
            Expr::Return { value } => {
                let ret = self.builder.local(0);
                match value {
                    Some(value) => self.expr(value, ret)?,
                    None => {
                        self.builder.assign(ret, Operand::Const, span);
                    }
                }
                if self.open {
                    self.return_(span)?;
                }
            }
            Expr::Become { value } => {
                self.expr(value, self.builder.local(0))?;
                if self.open {
                    self.return_(span)?;
                }
            }
            Expr::Ref { operand, .. } | Expr::OutRef { operand } | Expr::RawRef { operand, .. } => {
                let Some((place, _)) = self.place(operand)? else { return Ok(()) };
                if let Expr::Ref { mutbl, .. } = expr {
                    self.borrow(dest, place, borrow_kind(mutbl), span);
                } else if matches!(expr, Expr::OutRef { .. }) {
                    self.borrow(dest, place, BorrowKind::Out, span);
                } else {
                    self.builder.mention(place, span);
                    self.builder.assign(dest, Operand::Const, span);
                }
            }
            Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                if matches!(self.body.exprs.get(lhs.ix()), Some(Expr::Underscore)) {
                    if let Some((place, _)) = self.place(rhs)? {
                        self.builder.mention(place, span);
                        self.builder.assign(dest, Operand::Const, span);
                    }
                    return Ok(());
                }
                let rhs_place = self.temp(rhs, Role::Value)?;
                self.expr(rhs, rhs_place)?;
                if !self.open {
                    return Ok(());
                }
                let Some((lhs, _)) = self.place(lhs)? else { return Ok(()) };
                if matches!(expr, Expr::AssignOp { .. }) {
                    self.builder.aggregate(
                        lhs,
                        &[Operand::Copy(lhs), Operand::Move(rhs_place)],
                        span,
                    );
                } else {
                    self.builder.assign(lhs, Operand::Move(rhs_place), span);
                }
                self.builder.assign(dest, Operand::Const, span);
            }
            Expr::Call { callee, args } | Expr::MethodCall { receiver: callee, args, .. } => {
                let args = self.body.expr_list(args).map_err(BorrowAirError::Column)?;
                with_operands(alloc, |cx, ops| {
                    self.inputs(cx, &[callee], ops)?;
                    self.inputs(cx, args, ops)?;
                    if self.open {
                        self.using_inputs(cx, e, ops, span)?;
                        self.builder.call(ops, dest, span);
                        if matches!(self.node(self.expr_ty(e)?)?, PNode::Never) {
                            self.abort(span);
                        }
                    }
                    Ok(())
                })?;
            }
            Expr::Tuple { elems }
            | Expr::Array { elems }
            | Expr::FormatArgs { args: elems, .. } => {
                let elems = self.body.expr_list(elems).map_err(BorrowAirError::Column)?;
                self.aggregate(elems, dest, span)?;
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                with_operands(alloc, |cx, ops| {
                    for field in self.body.field_init_list(fields).map_err(BorrowAirError::Column)? {
                        self.inputs(cx, &[field.expr], ops)?;
                    }
                    if let Some(base) = base.expr() {
                        if self.open {
                            let Some((place, ty)) = self.place(base)? else { return Ok(()) };
                            let (fields, types) = self.ck.fru_fields_of(e);
                            for (&field, &field_ty) in fields.iter().zip(types) {
                                let field = self.field(place, ty, field)?;
                                ops.try_push(cx, self.operand(field, field_ty)?).map_err(|r| BorrowAirError::Allocation(r.why))?;
                            }
                        }
                    }
                    if self.open {
                        self.builder.aggregate(dest, ops, span);
                    }
                    Ok(())
                })?;
            }
            Expr::Binary { op, lhs, rhs } => match crate::body::rhs_evaluation(op) {
                RhsEvaluation::Always => self.aggregate(&[lhs, rhs], dest, span)?,
                when @ (RhsEvaluation::WhenTrue | RhsEvaluation::WhenFalse) => {
                    let Some((on, _)) = self.place(lhs)? else { return Ok(()) };
                    let eval = self.builder.block();
                    let skip = self.builder.block();
                    let join = self.builder.block();
                    let mark = self.cleanup.len();
                    let targets = if when == RhsEvaluation::WhenTrue {
                        [eval, skip]
                    } else {
                        [skip, eval]
                    };
                    self.switch(on, &targets, span);
                    self.start(eval);
                    self.expr(rhs, dest)?;
                    self.leave(mark)?;
                    self.goto(join, span);
                    self.start(skip);
                    self.builder.assign(dest, Operand::Const, span);
                    self.goto(join, span);
                    self.start(join);
                }
            },
            Expr::Unary { operand, .. }
            | Expr::Cast { operand, .. }
            | Expr::Repeat { elem: operand, .. } => self.aggregate(&[operand], dest, span)?,
            Expr::Await(operand) | Expr::Do(operand) => {
                with_operands(alloc, |cx, ops| {
                    self.inputs(cx, &[operand], ops)?;
                    if self.open {
                        self.builder.call(ops, dest, span);
                    }
                    Ok(())
                })?;
            }
            Expr::Closure { .. } | Expr::AsyncBlock { .. } => self.captures(e, dest, span)?,
            Expr::Defer(body) => {
                self.cleanup.try_push(Cleanup::Defer(body)).map_err(|r| BorrowAirError::Allocation(r.why))?;
                self.builder.assign(dest, Operand::Const, span);
            }
            Expr::Let { init, .. } => {
                if let Some((place, _)) = self.place(init)? {
                    self.builder.mention(place, span);
                    self.builder.assign(dest, Operand::Const, span);
                }
            }
            Expr::Lit(_)
            | Expr::Path(_)
            | Expr::ConstBlock { .. }
            | Expr::OffsetOf { .. }
            | Expr::Underscore => {
                self.builder.assign(dest, Operand::Const, span);
            }
            Expr::Asm { .. }
            | Expr::Missing
            | Expr::Local(_)
            | Expr::Field { .. }
            | Expr::TupleField { .. }
            | Expr::Index { .. } => return Err(INVALID),
        }
        Ok(())
    }

    fn aggregate(&mut self, exprs: &[ExprId], dest: Place, span: Span) -> Emit<()> using alloc: Alloc<'m> {
        with_operands(alloc, |cx, ops| {
            self.inputs(cx, exprs, ops)?;
            if self.open {
                self.builder.aggregate(dest, ops, span);
            }
            Ok(())
        })
    }
}

fn span(range: Option<&Range>) -> Span {
    range.map_or_else(Span::default, |range| Span { lo: range.start, hi: range.end })
}

fn borrow_kind(mutbl: Mutbl) -> BorrowKind {
    match mutbl {
        Mutbl::Not => BorrowKind::Shared,
        Mutbl::Mut => BorrowKind::Mut,
    }
}

#[cfg(test)]
mod tests {
    use crate::tests::{present, success};
    use std::vec;

    use blaze_flow::flow::{BorrowKind, Local, Operand, Proj, StmtKind, Value};

    use super::{BorrowAirOutcome, EmittedBorrowAir, Facts, check_with_borrow_air};
    use crate::borrow_air::{
        AdtFacts, CallBounds, CalleeFacts, FieldLead, FieldRegion, NoRegions, Region, RegionFacts,
        Requirement, Shape, Ties, Variance,
    };
    use crate::fixture::{Bb, Fx};
    use crate::{
        BodyView, ExprId, InferCtx, ItemKey, Mutbl, Name, Needs, PNode, PTy, PTys, PatId,
    };

    #[derive(Default)]
    struct StructuralFacts {
        union: Option<ItemKey>,
    }

    impl Facts for StructuralFacts {
        fn adt(&self, key: ItemKey) -> Option<AdtFacts> {
            Some(AdtFacts {
                copy: false,
                drop_impl: false,
                needs_drop: true,
                lifetimes: 0,
                union: self.union == Some(key),
                is_enum: false,
                is_box: false,
            })
        }

        fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
            None
        }
        fn regions(&self) -> &dyn RegionFacts {
            &NoRegions
        }
        fn region_tys(&self) -> Option<PTys<'_>> {
            None
        }
        fn adt_variances(&self, _: ItemKey) -> Option<&[Variance]> {
            None
        }
        fn implied_bounds(&self) -> Option<(&[(u32, Region)], &[(Region, Region)])> {
            None
        }
        fn constant_initializer(&self) -> bool {
            false
        }
        fn fn_binders(&self) -> bool {
            true
        }
        fn closure_bodies_checked(&self) -> bool {
            false
        }
        fn closure_requirements(&self, _: ExprId) -> &[Requirement] {
            &[]
        }
        fn async_bodies_checked(&self) -> bool {
            false
        }
        fn is_future(&self, _: PTy) -> Option<bool> {
            None
        }
        fn shape(&self, _: ItemKey) -> Option<Shape<'_>> {
            None
        }
        fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> {
            None
        }
        fn call_bounds(&self, _: ItemKey) -> Option<CallBounds<'_>> {
            None
        }
        fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> {
            None
        }
        fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Option<u32> {
            None
        }
        fn ties(&self, _: ItemKey) -> Option<Ties<'_>> {
            None
        }
        fn field(&self, _: ItemKey, _: u32, _: Name) -> Option<u32> {
            None
        }
        fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> {
            None
        }
        fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<FieldLead> {
            None
        }
        fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[FieldRegion]> {
            None
        }
        fn copy_args(&self, _: ItemKey) -> Option<&[bool]> {
            None
        }
        fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> {
            None
        }
        fn param_copy(&self, _: u32) -> bool {
            false
        }
    }

    fn emit(fx: &Fx, body: &BodyView<'_>) -> crate::zir::Guarded<'static, EmittedBorrowAir<'static>> {
        emit_with(fx, body, &StructuralFacts::default())
    }

    fn emit_with(fx: &Fx, body: &BodyView<'_>, facts: &StructuralFacts) -> crate::zir::Guarded<'static, EmittedBorrowAir<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::new_in(alloc);
        let result = success(check_with_borrow_air(
            body,
            fx,
            &mut cx,
            &Needs::new_in(alloc),
            alloc,
            facts,
            alloc,
        ));
        let (checked, air) = match result {
            BorrowAirOutcome::Done { checked, air } => (checked, air),
            BorrowAirOutcome::Diagnosed(checked) => {
                panic!("fixture diagnostics: {:?}", checked.diags)
            }
            BorrowAirOutcome::Need(_) => panic!("fixture needs more facts"),
        };
        let integrated = success(air);
        let direct = success(checked.into_borrow_air(body, facts, alloc));
        assert_eq!(&integrated.air.stmts[..], &direct.air.stmts[..]);
        assert_eq!(integrated.locals_by_pat.as_slice(), direct.locals_by_pat.as_slice());
        assert_eq!(integrated.identities.as_slice(), direct.identities.as_slice());
        integrated
    }

    fn binding(emitted: &EmittedBorrowAir<'_>, pat: PatId) -> Local {
        present(emitted.locals_by_pat.iter().find(|&&(p, _)| p == pat)).1
    }

    #[test]
    fn drop_walk_visits_unsized_slice_elements() {
        use crate::borrow_air::{ClosureDrop, DropWalk, pty_needs_drop};

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let token = fx.strukt("Token", 0, &[]);
        let token = fx.adt(token, &[]);
        let slice = fx.ty(PNode::Slice(token));
        let nested = fx.tuple(&[slice]);
        let scalar = fx.u32();
        let plain = fx.ty(PNode::Slice(scalar));
        let tys = fx.t.view();
        for (root, expected) in [(slice, true), (nested, true), (plain, false)] {
            let drops = pty_needs_drop(
                DropWalk {
                    facts: &StructuralFacts::default(),
                    copy_memo: &[],
                    drop_memo: &[],
                    closures: ClosureDrop::Ignore,
                    alloc,
                },
                root,
                || Ok(false),
                |t| Some(success(tys.node(t))),
                |l| Some(success(tys.list(l))),
                |err| err,
            );
            assert_eq!(drops, Ok(expected));
        }
    }

    #[test]
    fn signature_shape_rejects_holes_and_shares_the_column_budget() {
        use crate::borrow_air::{ShapeBuf, ShapeRefusal, read_shape};
        use crate::regions::{Arity, Count, MOST_REGION_STEPS};

        struct Counts;
        impl Arity for Counts {
            fn adt_lifetimes(&self, _: ItemKey) -> Count { Count::Known(u32::MAX) }
            fn trait_lifetimes(&self, _: ItemKey) -> Count { Count::NotKnown }
            fn opaque_captures(&self, _: ItemKey) -> Count { Count::Known(MOST_REGION_STEPS) }
            fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Count { Count::NotKnown }
        }
        let alloc = blaze_own::testing::heap().alloc();
        let mut shape = ShapeBuf::new_in(alloc);
        let mut fx = Fx::new();
        let hole = fx.ty(PNode::Infer);
        let ty = fx.u32();
        let key = fx.strukt("Many", 0, &[]);
        let many = fx.adt(key, &[]);
        let borrowed = fx.r(Mutbl::Not, ty);
        let opaque = fx.ty(PNode::Opaque(key, crate::List::EMPTY));
        let tys = fx.t.view();
        assert_eq!(read_shape(tys, &[hole], ty, &Counts, &mut shape, alloc),
            Err(ShapeRefusal::Unnameable { part: 0 }));
        assert_eq!(read_shape(tys, &[], many, &Counts, &mut shape, alloc),
            Err(ShapeRefusal::Bound { part: 0, index: None }));
        assert_eq!(read_shape(tys, &[opaque], borrowed, &Counts, &mut shape, alloc),
            Err(ShapeRefusal::Bound { part: 1, index: None }));
        let inputs = vec![ty; crate::u32_to_usize(MOST_REGION_STEPS) - 1];
        assert_eq!(read_shape(tys, &inputs, ty, &Counts, &mut shape, alloc),
            Err(ShapeRefusal::Bound { part: MOST_REGION_STEPS - 1, index: None }));
        assert_eq!(read_shape(tys, &inputs[1..], ty, &Counts, &mut shape, alloc), Ok(()));
    }

    #[test]
    fn or_pattern_initializes_one_local_from_both_borrowed_fields() {
        let mut fx = Fx::new();
        let number = fx.u32();
        let boolean = fx.ty(PNode::Bool);
        let tuple = fx.tuple(&[boolean, number, number]);
        let borrowed = fx.r(Mutbl::Not, tuple);
        let unit = fx.unit();
        let owner = fx.func("f", 0, &[borrowed], unit, vec![]);
        fx.finish();

        let mut b = Bb::new();
        let arg = b.param("arg");
        let scrutinee = b.local(arg);
        let yes = b.lit_pat(crate::body::Lit::Bool(true));
        let no = b.lit_pat(crate::body::Lit::Bool(false));
        let left = b.bind("x");
        let right = b.bind("x");
        let wild = b.wild();
        let a = b.tuple_pat(&[yes, left, wild]);
        let wild = b.wild();
        let z = b.tuple_pat(&[no, wild, right]);
        let pat = b.or_pat(&[a, z]);
        let body = b.block(&[], None);
        let root = b.match_(scrutinee, &[(pat, body)]);
        let emitted = emit(&fx, &b.view(owner, root));
        let air = &emitted.air;
        let local = binding(&emitted, left);
        assert_eq!(local, binding(&emitted, right));
        assert_eq!(air.loans.len(), 2);
        for (i, loan) in (1u32..).zip(air.loans.iter()) {
            let row = air.place(loan.place);
            assert_eq!(row.proj, Some(Proj::Field(i)));
            assert!(air.place(present(row.parent)).of_shared_ref);
        }
        assert_eq!(air.stmts.iter().filter(|s| s.kind == StmtKind::StorageLive(local)).count(), 2);
        assert_eq!(air.stmts.iter().filter(|s| s.kind == StmtKind::StorageDead(local)).count(), 1);
    }

    #[test]
    fn guard_must_not_consume_scrutinee_before_acceptance() {
        let mut fx = Fx::new();
        let key = fx.strukt("Token", 0, &[]);
        let token = fx.adt(key, &[]);
        let unit = fx.unit();
        let owner = fx.func("f", 0, &[token], unit, vec![]);
        fx.finish();
        let mut b = Bb::new();
        let arg = b.param("arg");
        let scrutinee = b.local(arg);
        let x = b.bind("x");
        let wild = b.wild();
        let guard = b.bool();
        let first = b.block(&[], None);
        let second = b.block(&[], None);
        let root = b.match_guarded(scrutinee, &[(x, Some(guard), first), (wild, None, second)]);
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::new_in(alloc);
        let result = success(check_with_borrow_air(
            &b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), alloc, &StructuralFacts::default(), alloc,
        ));
        assert!(matches!(result, BorrowAirOutcome::Done { air: Err(super::INVALID), .. }));
    }

    #[test]
    fn implicit_capability_argument_borrows_the_lexical_binding() {
        let mut fx = Fx::new();
        let key = fx.strukt("Arena", 0, &[]);
        let arena = fx.adt(key, &[]);
        let borrowed = fx.r(Mutbl::Not, arena);
        let unit = fx.unit();
        fx.func("mk", 0, &[], arena, vec![]);
        let consume = fx.func("consume", 0, &[borrowed], unit, vec![]);
        fx.set_using_params(consume, &[crate::world::UsingParam {
            name: Name::of("alloc"), param_index: 0, mutbl: Mutbl::Not,
        }]);
        let owner = fx.func("f", 0, &[], unit, vec![]);
        fx.finish();
        let mut b = Bb::new();
        let arena = b.bind("arena");
        let mk = b.path(&["mk"]);
        let init = b.call(mk, &[]);
        let stmt = b.let_(arena, None, init);
        b.mark_region(stmt);
        let consume = b.path(&["consume"]);
        let call = b.call(consume, &[]);
        let root = b.block(&[stmt], Some(call));
        let emitted = emit(&fx, &b.view(owner, root));
        let air = &emitted.air;
        let place = air.local_place(binding(&emitted, arena));
        assert!(air.loans.iter().any(|l| l.kind == BorrowKind::Shared && l.place == place));
        assert!(air.stmts.iter().any(|s| matches!(s.kind,
            StmtKind::Call { args, .. } if air.ops(args).len() == 2)));
    }

    #[test]
    fn union_fields_use_overlapping_projections() {
        let mut fx = Fx::new();
        let number = fx.u32();
        let union = fx.union_("Bits", &[("a", number), ("b", number)]);
        let bits = fx.adt(union, &[]);
        let pair = fx.tuple(&[number, number]);
        let owner = fx.func("f", 0, &[bits], pair, vec![]);
        fx.finish();
        let mut b = Bb::new();
        let x = b.param("x");
        let a = b.local(x);
        let a = b.field_expr(a, "a");
        let z = b.local(x);
        let z = b.field_expr(z, "b");
        let root = b.tuple(&[a, z]);
        let emitted = emit_with(&fx, &b.view(owner, root), &StructuralFacts { union: Some(union) });
        let air = &emitted.air;
        for i in 0..2 {
            let proj = Proj::Subslice { from: i, to: i, from_end: false };
            assert!(air.stmts.iter().any(|s| matches!(s.kind,
                StmtKind::Assign { value: Value::Use(Operand::Copy(p)), .. } if air.place(p).proj == Some(proj))));
        }
    }

    #[test]
    fn straight_line_moves_and_copies() {
        let mut fx = Fx::new();
        let token = fx.strukt("Token", 0, &[]);
        let token = fx.adt(token, &[]);
        let number = fx.u32();
        let output = fx.tuple(&[token, number]);
        let owner = fx.func("f", 0, &[token, number], output, vec![]);
        fx.finish();

        let mut b = Bb::new();
        let x = b.param("x");
        let n = b.param("n");
        let x_use = b.local(x);
        let n_use = b.local(n);
        let root = b.tuple(&[x_use, n_use]);
        let emitted = emit(&fx, &b.view(owner, root));
        let x_place = emitted.air.local_place(binding(&emitted, x));
        let n_place = emitted.air.local_place(binding(&emitted, n));
        assert!(emitted.air.stmts.iter().any(|s| matches!(s.kind,
            StmtKind::Assign { value: Value::Use(Operand::Move(p)), .. } if p == x_place)));
        assert!(emitted.air.stmts.iter().any(|s| matches!(s.kind,
            StmtKind::Assign { value: Value::Use(Operand::Copy(p)), .. } if p == n_place)));
    }

    #[test]
    fn shared_and_mutable_borrows() {
        let mut fx = Fx::new();
        let number = fx.u32();
        let unit = fx.unit();
        let owner = fx.func("f", 0, &[number], unit, vec![]);
        fx.finish();

        let mut b = Bb::new();
        let x = b.param_mut("x");
        let shared_operand = b.local(x);
        let shared = b.borrow(Mutbl::Not, shared_operand);
        let shared = b.semi(shared);
        let mut_operand = b.local(x);
        let mutable = b.borrow(Mutbl::Mut, mut_operand);
        let mutable = b.semi(mutable);
        let root = b.block(&[shared, mutable], None);
        let emitted = emit(&fx, &b.view(owner, root));
        let place = emitted.air.local_place(binding(&emitted, x));
        let loans: vec::Vec<_> = emitted.air.loans.iter().map(|l| (l.kind, l.place)).collect();
        assert_eq!(loans, [(BorrowKind::Shared, place), (BorrowKind::Mut, place)]);
    }

    #[test]
    fn branch_moves_only_one_field() {
        let mut fx = Fx::new();
        let token = fx.strukt("Token", 0, &[]);
        let token = fx.adt(token, &[]);
        let pair = fx.strukt("Pair", 0, &[("left", token), ("right", token)]);
        let pair = fx.adt(pair, &[]);
        let boolean = success(fx.t.intern(PNode::Bool));
        let unit = fx.unit();
        let owner = fx.func("f", 0, &[pair, boolean], unit, vec![]);
        fx.finish();

        let mut b = Bb::new();
        let x = b.param("x");
        let cond = b.param("cond");
        let base = b.local(x);
        let left = b.field_expr(base, "left");
        let take = b.semi(left);
        let then = b.block(&[take], None);
        let cond = b.local(cond);
        let root = b.if_(cond, then, None);
        let emitted = emit(&fx, &b.view(owner, root));
        let air = &emitted.air;
        let local = binding(&emitted, x);
        let mut moved = air.stmts.iter().filter_map(|s| {
            if let StmtKind::Assign { value: Value::Use(Operand::Move(p)), .. } = s.kind {
                return (air.place(p).local == local).then_some(air.place(p).proj);
            }
            None
        });
        assert_eq!(moved.next(), Some(Some(Proj::Field(0))));
        assert_eq!(moved.next(), None);
        assert!(air.stmts.iter().any(|s| matches!(s.kind, StmtKind::Switch { .. })));
    }

    #[test]
    fn scope_drops_binding_before_ending_storage() {
        let mut fx = Fx::new();
        let token = fx.strukt("Token", 0, &[]);
        let token = fx.adt(token, &[]);
        let unit = fx.unit();
        let owner = fx.func("f", 0, &[token], unit, vec![]);
        fx.finish();

        let mut b = Bb::new();
        let arg = b.param("arg");
        let init = b.local(arg);
        let x = b.bind("x");
        let let_x = b.let_(x, None, init);
        let inner = b.block(&[let_x], None);
        let inner = b.semi(inner);
        let after = b.bool();
        let y = b.bind("y");
        let let_y = b.let_(y, None, after);
        let root = b.block(&[inner, let_y], None);
        let emitted = emit(&fx, &b.view(owner, root));
        let x = binding(&emitted, x);
        let y = binding(&emitted, y);
        let x_place = emitted.air.local_place(x);
        let stmts = &emitted.air.stmts[..];
        let drop = present(stmts.iter().position(|s| s.kind == StmtKind::Drop(x_place)));
        assert_eq!(stmts[drop + 1].kind, StmtKind::StorageDead(x));
        let after = present(stmts.iter().position(|s| s.kind == StmtKind::StorageLive(y)));
        assert!(drop + 1 < after);
    }
}
