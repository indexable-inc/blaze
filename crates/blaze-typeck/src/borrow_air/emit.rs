//! Structural Stage A ownership AIR for a checked body.

use blaze_flow::flow::{
    Block, BorrowKind, Flow, FlowBuilder, FlowError, Local, Operand, Place, PlaceMark,
    Proj, Span, StmtKind,
};
use blaze_own::{Alloc, Vec};
use core::alloc::Allocator;

use crate::body::RhsEvaluation;
use crate::{
    AdjustKind, BodyView, CaptureKind, CaptureProj, CheckError, Checked, Def, Expr, ExprId,
    List, Mutbl, Needs, Outcome, PNode, PTy, Pat, PatId, Places, Range, Stmt, TypeCtx, UnOp, World,
};

use super::{AdtCopyArgs, ClosureCopy, CopyWalk, Facts, Identity, Role, pty_is_copy};

/// The structural accesses and control flow from a checked body.
///
/// The production region lowering supplies the lifetime relations separately.
pub struct EmittedBorrowAir<A: Allocator> {
    pub air: Flow<A>,
    pub locals_by_pat: Vec<(PatId, Local), A>,
    pub identities: Vec<Identity, A>,
}

/// A checked body, its diagnostics, or the questions needed to finish checking.
pub enum BorrowAirOutcome<'a, A: Allocator> {
    Done { checked: Checked<'a>, air: Result<EmittedBorrowAir<A>, FlowError> },
    Diagnosed(Checked<'a>),
    Need(Needs<'a>),
}

/// Emits structural AIR for a clean check and retains the checked record if emission fails.
pub fn check_with_borrow_air<'a, W: World, C: TypeCtx, F: Facts, A: Allocator + Copy>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    alloc: Alloc<'a>,
    facts: &F,
    air_alloc: A,
) -> Result<BorrowAirOutcome<'a, A>, CheckError> {
    Ok(match crate::check(body, world, ty, hints, alloc)? {
        Outcome::Done(checked) if checked.diags.is_empty() => {
            let air = checked.emit_borrow_air(body, facts, air_alloc);
            BorrowAirOutcome::Done { checked, air }
        }
        Outcome::Done(checked) => BorrowAirOutcome::Diagnosed(checked),
        Outcome::Need(needs) => BorrowAirOutcome::Need(needs),
    })
}

const INVALID: FlowError = FlowError::InvalidStageA;
type Emit<T> = Result<T, FlowError>;

pub fn emit_structural_air<A: Allocator + Copy, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    alloc: A,
) -> Result<EmittedBorrowAir<A>, FlowError> {
    let args = u32::try_from(body.params.len()).map_err(|_| INVALID)?;
    let mut lower = Lower {
        body,
        ck,
        facts,
        alloc,
        builder: FlowBuilder::new_in(args.checked_add(1).ok_or(INVALID)?, args, alloc),
        locals_by_pat: Vec::new_in(alloc),
        identities: Vec::new_in(alloc),
        bindings: Vec::new_in(alloc),
        cleanup: Vec::new_in(alloc),
        loops: Vec::new_in(alloc),
        open: false,
    };
    lower.bindings.resize(body.pats.len(), None);
    lower.identities.push(Identity::Return);
    for arg in 1..=args {
        lower.identities.push(Identity::Arg(arg));
    }
    let entry = lower.builder.block();
    lower.start(entry);
    for (index, &pat) in body.params.iter().enumerate() {
        let local = Local(index as u32 + 1);
        if matches!(lower.node(lower.pat_ty(pat)?)?, PNode::OutRef(_)) {
            lower.builder.mark_out_param(local);
        }
        let place = lower.builder.local(local.0);
        let span = lower.pat_span(pat);
        lower.cleanup.push(Cleanup::Local(local, span, false));
        lower.bind(pat, Some(place))?;
    }
    let ret = lower.builder.local(0);
    lower.expr(body.root, ret)?;
    if lower.open {
        lower.return_(lower.expr_span(body.root))?;
    }
    Ok(EmittedBorrowAir {
        air: lower.builder.finish()?,
        locals_by_pat: lower.locals_by_pat,
        identities: lower.identities,
    })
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

struct Lower<'a, 'b, 'c, A: Allocator + Copy, F: Facts> {
    body: &'a BodyView<'b>,
    ck: &'a Checked<'c>,
    facts: &'a F,
    alloc: A,
    builder: FlowBuilder<A>,
    locals_by_pat: Vec<(PatId, Local), A>,
    identities: Vec<Identity, A>,
    bindings: Vec<Option<Local>, A>,
    cleanup: Vec<Cleanup, A>,
    loops: Vec<LoopTarget, A>,
    open: bool,
}

impl<A: Allocator + Copy, F: Facts> Lower<'_, '_, '_, A, F> {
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
        self.ck.types.view().node(ty).map_err(|_| INVALID)
    }

    fn operand(&self, place: Place, ty: PTy) -> Emit<Operand> {
        let types = self.ck.types.view();
        let copy = pty_is_copy(
            CopyWalk {
                facts: self.facts,
                copy_memo: &[],
                adt_args: AdtCopyArgs::Facts,
                closures: ClosureCopy::Never,
                alloc: self.alloc,
            },
            ty,
            |ty| types.node(ty).ok(),
            |list| types.list(list).ok(),
            |_| INVALID,
        )?;
        Ok(if copy { Operand::Copy(place) } else { Operand::Move(place) })
    }

    fn local(&mut self, identity: Identity, span: Span) -> Local {
        let local = self.builder.add_local();
        self.identities.push(identity);
        self.builder.stmt(StmtKind::StorageLive(local), span);
        self.cleanup.push(Cleanup::Local(local, span, true));
        local
    }

    fn temp(&mut self, e: ExprId, role: Role) -> Place {
        let local = self.local(Identity::Temp(e, role), self.expr_span(e));
        self.builder.local(local.0)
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

    fn clean(&mut self, mark: usize) -> Emit<()> {
        for index in (mark..self.cleanup.len()).rev() {
            if !self.open {
                break;
            }
            match self.cleanup[index] {
                Cleanup::Local(local, span, storage) => {
                    self.builder.stmt(StmtKind::Drop(self.builder.local(local.0)), span);
                    if storage {
                        self.builder.stmt(StmtKind::StorageDead(local), span);
                    }
                }
                Cleanup::Defer(e) => {
                    let mark = self.cleanup.len();
                    self.cleanup[index] = Cleanup::RunningDefer;
                    self.discard(e)?;
                    self.cleanup.truncate(mark);
                    self.cleanup[index] = Cleanup::Defer(e);
                }
                Cleanup::RunningDefer => {}
            }
        }
        Ok(())
    }

    fn leave(&mut self, mark: usize) -> Emit<()> {
        self.clean(mark)?;
        self.cleanup.truncate(mark);
        Ok(())
    }

    fn return_(&mut self, span: Span) -> Emit<()> {
        self.clean(0)?;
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
        let (proj, mark) = match self.node(ty)? {
            PNode::Adt(key, _) if self.facts.adt(key).is_some_and(|adt| adt.is_box) => {
                (Proj::DerefBox, PlaceMark::None)
            }
            PNode::Ref(Mutbl::Not, _) | PNode::Ptr(..) => (Proj::Deref, PlaceMark::SharedDeref),
            _ => (Proj::Deref, PlaceMark::None),
        };
        Ok(self.builder.project_in(place, proj, mark))
    }

    fn field(&mut self, place: Place, ty: PTy, field: u32) -> Emit<Place> {
        let mark = match self.node(ty)? {
            PNode::Adt(key, _) if self.facts.adt(key).is_some_and(|adt| adt.drop_impl) => {
                PlaceMark::DropField
            }
            _ => PlaceMark::None,
        };
        Ok(self.builder.project_in(place, Proj::Field(field), mark))
    }

    fn path_place(&self, e: ExprId) -> bool {
        let ids = self.ck.expr_defs.column::<0>();
        ids.binary_search(&e)
            .ok()
            .is_some_and(|row| matches!(self.ck.expr_defs.column::<1>()[row], Def::Static(..)))
    }

    fn base_place(&mut self, e: ExprId) -> Emit<Option<(Place, PTy)>> {
        let ty = self.expr_ty(e)?;
        let place = match *self.body.exprs.get(e.ix()).ok_or(INVALID)? {
            Expr::Local(p) => self.binding(p)?,
            Expr::Paren(inner) => return self.place(inner),
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                let Some((place, base_ty)) = self.place(base)? else { return Ok(None) };
                let field = match self.body.exprs[e.ix()] {
                    Expr::TupleField { index, .. } => index,
                    _ => {
                        let row =
                            self.ck.fields.column::<0>().binary_search(&e).map_err(|_| INVALID)?;
                        self.ck.fields.column::<2>()[row]
                    }
                };
                self.field(place, base_ty, field)?
            }
            Expr::Index { base, index } => {
                let Some((place, base_ty)) = self.place(base)? else { return Ok(None) };
                self.discard(index)?;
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
            _ => {
                let place = self.temp(e, Role::Value);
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

    fn place(&mut self, e: ExprId) -> Emit<Option<(Place, PTy)>> {
        let Some((mut place, mut ty)) = self.base_place(e)? else { return Ok(None) };
        let span = self.expr_span(e);
        for row in self.adjust_rows(e) {
            let out = self.ck.adjusts.column::<2>()[row];
            place = match self.ck.adjusts.column::<1>()[row] {
                AdjustKind::Deref { .. } => self.deref(place, ty)?,
                AdjustKind::Borrow { mutbl, raw, .. } => {
                    let dest = self.temp(e, Role::Borrow);
                    if raw {
                        self.builder.mention(place, span);
                        self.builder.assign(dest, Operand::Const, span);
                    } else {
                        self.borrow(dest, place, borrow_kind(mutbl), span);
                    }
                    dest
                }
                _ => {
                    let dest = self.temp(e, Role::Value);
                    self.builder.assign(dest, self.operand(place, ty)?, span);
                    dest
                }
            };
            ty = out;
        }
        Ok(Some((place, ty)))
    }

    fn expr(&mut self, e: ExprId, dest: Place) -> Emit<()> {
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
        self.raw_expr(e, dest)
    }

    fn discard(&mut self, e: ExprId) -> Emit<()> {
        let mark = self.cleanup.len();
        let dest = self.temp(e, Role::Value);
        self.expr(e, dest)?;
        self.leave(mark)
    }

    fn inputs(&mut self, exprs: &[ExprId], ops: &mut Vec<Operand, A>) -> Emit<()> {
        for &e in exprs {
            if !self.open {
                break;
            }
            let dest = self.temp(e, Role::Value);
            self.expr(e, dest)?;
            ops.push(Operand::Move(dest));
        }
        Ok(())
    }

    fn bind(&mut self, root: PatId, root_source: Option<Place>) -> Emit<()> {
        let mut work = Vec::new_in(self.alloc);
        work.push((root, root_source));
        while let Some((p, source)) = work.pop() {
            let span = self.pat_span(p);
            let ty = self.pat_ty(p)?;
            match *self.body.pats.get(p.ix()).ok_or(INVALID)? {
                Pat::Bind { ann, sub, .. } => {
                    let local = match self.bindings[p.ix()] {
                        Some(local) => {
                            self.builder.stmt(StmtKind::StorageLive(local), span);
                            self.cleanup.push(Cleanup::Local(local, span, true));
                            local
                        }
                        None => {
                            let local = self.local(Identity::Binding(p), span);
                            self.bindings[p.ix()] = Some(local);
                            self.locals_by_pat.push((p, local));
                            local
                        }
                    };
                    let dest = self.builder.local(local.0);
                    let binding_ty = *self.ck.local_ty.get(p.ix()).ok_or(INVALID)?;
                    if let Some(place) = source {
                        let mode = ann.by_ref.or(match (self.node(ty)?, self.node(binding_ty)?) {
                            (_, PNode::Ref(mutbl, inner)) if inner == ty && ty != binding_ty => {
                                Some(mutbl)
                            }
                            _ => None,
                        });
                        if let Some(mutbl) = mode {
                            self.borrow(dest, place, borrow_kind(mutbl), span);
                        } else {
                            self.builder.assign(dest, self.operand(place, binding_ty)?, span);
                        }
                    }
                    if let Some(sub) = sub {
                        work.push((sub, source));
                    }
                }
                Pat::Ref { inner, .. } => {
                    let source = source.map(|place| self.deref(place, ty)).transpose()?;
                    work.push((inner, source));
                }
                Pat::Tuple { elems, rest } | Pat::TupleStruct { elems, rest, .. } => {
                    let (source, ty) = self.pattern_base(source, ty)?;
                    let (source, variant) = self.variant(p, source, ty)?;
                    let count = match self.node(ty)? {
                        PNode::Tuple(list) => list.len,
                        PNode::Adt(key, _) => {
                            self.facts.field_count(key, variant).unwrap_or(elems.len)
                        }
                        _ => elems.len,
                    };
                    let elems = self.body.pat_lists.get(elems.range()).ok_or(INVALID)?;
                    let base = work.len();
                    for (i, &child) in elems.iter().enumerate() {
                        let mut field = i as u32;
                        if rest.is_some_and(|rest| field >= rest) {
                            field += count.checked_sub(elems.len() as u32).ok_or(INVALID)?;
                        }
                        let place =
                            source.map(|place| self.field(place, ty, field)).transpose()?;
                        work.push((child, place));
                    }
                    work[base..].reverse();
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let (source, ty) = self.pattern_base(source, ty)?;
                    let (source, variant) = self.variant(p, source, ty)?;
                    let fields = self.body.field_pats.get(fields.range()).ok_or(INVALID)?;
                    let base = work.len();
                    for field in fields {
                        let index = match self.node(ty)? {
                            PNode::Adt(key, _) => self.facts.field(key, variant, field.name),
                            PNode::Record(schema, _) => {
                                self.ck.types.view().record_field_index(schema, field.name)
                            }
                            _ => None,
                        };
                        let place = match source {
                            Some(place) => Some(self.field(place, ty, index.ok_or(INVALID)?)?),
                            None => None,
                        };
                        work.push((field.pat, place));
                    }
                    work[base..].reverse();
                }
                Pat::Slice { elems, rest } => {
                    let (source, ty) = self.pattern_base(source, ty)?;
                    let slice = matches!(self.node(ty)?, PNode::Slice(_));
                    let elems = self.body.pat_lists.get(elems.range()).ok_or(INVALID)?;
                    let len = elems.len() as u32;
                    let min_length =
                        len.checked_sub(u32::from(rest.is_some())).ok_or(INVALID)?;
                    let mark = if slice { PlaceMark::SliceElement } else { PlaceMark::None };
                    let base = work.len();
                    for (i, &child) in elems.iter().enumerate() {
                        let i = i as u32;
                        let proj = match rest {
                            Some(rest) if i == rest => {
                                Proj::Subslice { from: i, to: len - i - 1, from_end: true }
                            }
                            Some(rest) if i > rest => {
                                Proj::ConstantIndex { offset: len - i, min_length, from_end: true }
                            }
                            _ => Proj::ConstantIndex { offset: i, min_length, from_end: false },
                        };
                        let place =
                            source.map(|place| self.builder.project_in(place, proj, mark));
                        work.push((child, place));
                    }
                    work[base..].reverse();
                }
                Pat::Or { alts } => {
                    let alts = self.body.pat_lists.get(alts.range()).ok_or(INVALID)?;
                    let (&first, _) = alts.split_first().ok_or(INVALID)?;
                    work.push((first, source));
                }
                Pat::Lit(_)
                | Pat::NegLit(_)
                | Pat::Path(_)
                | Pat::Range { .. }
                | Pat::Regex { .. }
                | Pat::Missing
                | Pat::Wild => {
                    if let Some(place) = source {
                        self.builder.mention(place, span);
                    }
                }
            }
        }
        Ok(())
    }

    fn pattern_base(
        &mut self,
        mut source: Option<Place>,
        mut ty: PTy,
    ) -> Emit<(Option<Place>, PTy)> {
        while let PNode::Ref(_, inner) = self.node(ty)? {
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
        let row = self.ck.pat_defs.column::<0>().binary_search(&pat).ok();
        let variant = match row.map(|row| self.ck.pat_defs.column::<1>()[row]) {
            Some(Def::Ctor { variant, .. }) => variant,
            _ => 0,
        };
        let source = match self.node(ty)? {
            PNode::Adt(key, _) if self.facts.adt(key).is_some_and(|adt| adt.is_enum) => {
                source.map(|place| self.builder.project(place, Proj::Downcast(variant)))
            }
            _ => source,
        };
        Ok((source, variant))
    }

    fn init_pattern(&mut self, p: PatId, init: Option<ExprId>, else_: Option<ExprId>) -> Emit<()> {
        let source = match init {
            Some(e) => self.place(e)?.map(|(place, _)| place),
            None => None,
        };
        if !self.open {
            return Ok(());
        }
        if let (Some(place), Some(other)) = (source, else_) {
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
        self.bind(p, source)
    }

    fn block(&mut self, stmts: List, tail: Option<ExprId>, dest: Place, span: Span) -> Emit<()> {
        let mark = self.cleanup.len();
        for &id in self.body.stmt_lists.get(stmts.range()).ok_or(INVALID)? {
            if !self.open {
                break;
            }
            match *self.body.stmts.get(id.ix()).ok_or(INVALID)? {
                Stmt::Let { pat, init, else_, .. } => self.init_pattern(pat, init, else_)?,
                Stmt::Expr { expr, .. } => {
                    if let Some(Expr::Defer(body)) = self.body.exprs.get(expr.ix()) {
                        self.cleanup.push(Cleanup::Defer(*body));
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
    ) -> Emit<()> {
        let mark = self.cleanup.len();
        let (on, binding) = match *self.body.exprs.get(cond.ix()).ok_or(INVALID)? {
            Expr::Let { pat, init } => {
                let Some((on, _)) = self.place(init)? else { return self.leave(mark) };
                (on, Some(pat))
            }
            _ => {
                let Some((on, _)) = self.place(cond)? else { return self.leave(mark) };
                (on, None)
            }
        };
        let yes = self.builder.block();
        let no = self.builder.block();
        let join = self.builder.block();
        let branch = self.cleanup.len();
        self.switch(on, &[yes, no], span);
        self.start(yes);
        if let Some(pat) = binding {
            self.bind(pat, Some(on))?;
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

    fn match_expr(&mut self, scrutinee: ExprId, arms: List, dest: Place, span: Span) -> Emit<()> {
        let mark = self.cleanup.len();
        let Some((on, _)) = self.place(scrutinee)? else { return self.leave(mark) };
        let arms = self.body.arms.get(arms.range()).ok_or(INVALID)?;
        let join = self.builder.block();
        let mut live = false;
        for arm in arms {
            let matched = self.builder.block();
            let next = self.builder.block();
            let branch = self.cleanup.len();
            self.switch(on, &[matched, next], self.pat_span(arm.pat));
            self.start(matched);
            self.bind(arm.pat, Some(on))?;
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

    fn loop_expr(&mut self, e: ExprId, body: ExprId, dest: Place, span: Span) -> Emit<()> {
        let head = self.builder.block();
        let exit = self.builder.block();
        let scope = self.cleanup.len();
        self.loops.push(LoopTarget { expr: e, head, exit, dest, scope, has_break: false });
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

    fn captures(&mut self, e: ExprId, dest: Place, span: Span) -> Emit<()> {
        let ck = self.ck;
        let mut ops = Vec::new_in(self.alloc);
        for capture in ck.env_fields_by::<Places>(e) {
            let mut place = self.binding(capture.base)?;
            for i in 0..capture.len {
                let ty = capture.ty_before(ck, i).ok_or(INVALID)?;
                place = match capture.proj(ck, i).ok_or(INVALID)?.0 {
                    CaptureProj::Deref => self.deref(place, ty)?,
                    CaptureProj::Field { variant, field } => {
                        if matches!(self.node(ty)?, PNode::Adt(key, _) if self.facts.adt(key).is_some_and(|adt| adt.is_enum))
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
                    ops.push(self.operand(place, capture.place_ty(ck).ok_or(INVALID)?)?)
                }
                how => {
                    let temp = self.temp(e, Role::Borrow);
                    let kind = if how == CaptureKind::ByRef {
                        BorrowKind::Shared
                    } else {
                        BorrowKind::Mut
                    };
                    self.borrow(temp, place, kind, span);
                    ops.push(Operand::Move(temp));
                }
            }
        }
        self.builder.aggregate(dest, &ops, span);
        Ok(())
    }

    fn raw_expr(&mut self, e: ExprId, dest: Place) -> Emit<()> {
        let span = self.expr_span(e);
        match *self.body.exprs.get(e.ix()).ok_or(INVALID)? {
            Expr::Block { stmts, tail, .. } => self.block(stmts, tail, dest, span)?,
            Expr::Paren(inner) => self.expr(inner, dest)?,
            Expr::If { cond, then, else_ } => self.if_expr(cond, then, else_, dest, span)?,
            Expr::Match { scrutinee, arms } => self.match_expr(scrutinee, arms, dest, span)?,
            Expr::Loop { body } => self.loop_expr(e, body, dest, span)?,
            Expr::Break { value, target } => {
                let index = self.loops.iter().rposition(|t| t.expr == target).ok_or(INVALID)?;
                let target = self.loops[index];
                match value {
                    Some(value) => self.expr(value, target.dest)?,
                    None => {
                        self.builder.assign(target.dest, Operand::Const, span);
                    }
                }
                self.clean(target.scope)?;
                let reached_exit = self.goto(target.exit, span);
                self.loops[index].has_break |= reached_exit;
            }
            Expr::Continue { target } => {
                let target =
                    self.loops.iter().rfind(|t| t.expr == target).copied().ok_or(INVALID)?;
                self.clean(target.scope)?;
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
                match self.body.exprs[e.ix()] {
                    Expr::Ref { mutbl, .. } => self.borrow(dest, place, borrow_kind(mutbl), span),
                    Expr::OutRef { .. } => self.borrow(dest, place, BorrowKind::Out, span),
                    _ => {
                        self.builder.mention(place, span);
                        self.builder.assign(dest, Operand::Const, span);
                    }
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
                let rhs_place = self.temp(rhs, Role::Value);
                self.expr(rhs, rhs_place)?;
                if !self.open {
                    return Ok(());
                }
                let Some((lhs, _)) = self.place(lhs)? else { return Ok(()) };
                if matches!(self.body.exprs[e.ix()], Expr::AssignOp { .. }) {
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
                let args = self.body.expr_lists.get(args.range()).ok_or(INVALID)?;
                let mut ops = Vec::new_in(self.alloc);
                self.inputs(&[callee], &mut ops)?;
                self.inputs(args, &mut ops)?;
                if self.open {
                    self.builder.call(&ops, dest, span);
                    if matches!(self.node(self.expr_ty(e)?)?, PNode::Never) {
                        self.abort(span);
                    }
                }
            }
            Expr::Tuple { elems }
            | Expr::Array { elems }
            | Expr::FormatArgs { args: elems, .. } => {
                let elems = self.body.expr_lists.get(elems.range()).ok_or(INVALID)?;
                self.aggregate(elems, dest, span)?;
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                let mut ops = Vec::new_in(self.alloc);
                for field in self.body.field_inits.get(fields.range()).ok_or(INVALID)? {
                    self.inputs(&[field.expr], &mut ops)?;
                }
                if let Some(base) = base.expr() {
                    if self.open {
                        let Some((place, ty)) = self.place(base)? else { return Ok(()) };
                        let (fields, types) = self.ck.fru_fields_of(e);
                        for (&field, &field_ty) in fields.iter().zip(types) {
                            let field = self.field(place, ty, field)?;
                            ops.push(self.operand(field, field_ty)?);
                        }
                    }
                }
                if self.open {
                    self.builder.aggregate(dest, &ops, span);
                }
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
                let mut ops = Vec::new_in(self.alloc);
                self.inputs(&[operand], &mut ops)?;
                if self.open {
                    self.builder.call(&ops, dest, span);
                }
            }
            Expr::Closure { .. } | Expr::AsyncBlock { .. } => self.captures(e, dest, span)?,
            Expr::Defer(body) => {
                self.cleanup.push(Cleanup::Defer(body));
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

    fn aggregate(&mut self, exprs: &[ExprId], dest: Place, span: Span) -> Emit<()> {
        let mut ops = Vec::new_in(self.alloc);
        self.inputs(exprs, &mut ops)?;
        if self.open {
            self.builder.aggregate(dest, &ops, span);
        }
        Ok(())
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
    use std::vec;

    use blaze_flow::flow::{BorrowKind, Local, Operand, Proj, StmtKind, Value};
    use blaze_own::Alloc;

    use super::{BorrowAirOutcome, EmittedBorrowAir, Facts, check_with_borrow_air};
    use crate::borrow_air::{
        AdtFacts, CallBounds, CalleeFacts, FieldLead, FieldRegion, NoRegions, Region, RegionFacts,
        Requirement, Shape, Ties, Variance,
    };
    use crate::fixture::{Bb, Fx};
    use crate::{
        BodyView, ExprId, InferCtx, ItemKey, Mutbl, Name, Needs, PNode, PTy, PTys, PatId,
    };

    struct StructuralFacts;

    impl Facts for StructuralFacts {
        fn adt(&self, _: ItemKey) -> Option<AdtFacts> {
            Some(AdtFacts {
                copy: false,
                drop_impl: false,
                needs_drop: true,
                lifetimes: 0,
                union: false,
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

    fn emit(fx: &Fx, body: &BodyView<'_>) -> EmittedBorrowAir<Alloc<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::new_in(alloc);
        let result = check_with_borrow_air(
            body,
            fx,
            &mut cx,
            &Needs::new_in(alloc),
            alloc,
            &StructuralFacts,
            alloc,
        )
        .expect("check");
        let (checked, air) = match result {
            BorrowAirOutcome::Done { checked, air } => (checked, air),
            BorrowAirOutcome::Diagnosed(checked) => {
                panic!("fixture diagnostics: {:?}", checked.diags)
            }
            BorrowAirOutcome::Need(_) => panic!("fixture needs more facts"),
        };
        let integrated = air.expect("integrated emission");
        let direct =
            checked.into_borrow_air(body, &StructuralFacts, alloc).expect("direct emission");
        assert_eq!(&integrated.air.stmts[..], &direct.air.stmts[..]);
        integrated
    }

    fn binding(emitted: &EmittedBorrowAir<Alloc<'_>>, pat: PatId) -> Local {
        emitted.locals_by_pat.iter().find(|&&(p, _)| p == pat).expect("binding").1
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
        let boolean = fx.t.intern(PNode::Bool).expect("bool type");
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
        let mut moved = air.stmts.iter().filter_map(|s| match s.kind {
            StmtKind::Assign { value: Value::Use(Operand::Move(p)), .. }
                if air.place(p).local == local =>
            {
                Some(air.place(p).proj)
            }
            _ => None,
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
        let drop = stmts.iter().position(|s| s.kind == StmtKind::Drop(x_place)).expect("drop x");
        assert_eq!(stmts[drop + 1].kind, StmtKind::StorageDead(x));
        let after = stmts.iter().position(|s| s.kind == StmtKind::StorageLive(y)).expect("start y");
        assert!(drop + 1 < after);
    }
}
