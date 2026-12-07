//! Project typed AIR into the move analysis used to elaborate drops.

use core::alloc::Allocator;

use blaze_air::lower_stage_b::{DropState, StageBError};
use blaze_air::tys::{
    AirBodyView, AirTy, Block, BorrowKind, Callee, CalleeId, LocalKind, Operand, PlaceId,
    PortableTy, Proj, Range, StmtKind, SuspendKind, Unwind, Value, VerifiedAirBody,
};
use blaze_flow::flow::{
    Block as FlowBlock, BorrowKind as FlowBorrow, Flow, FlowBuilder, Local as FlowLocal,
    Operand as FlowOperand, Place as FlowPlace, Proj as FlowProj, Span as FlowSpan,
    Stmt as FlowStmt, StmtKind as FlowStmtKind,
};
use blaze_flow::moves::{self, DropKind, Inits};
use blaze_flow::record::Plant;
use blaze_own::Vec;

use crate::BuildError;

#[derive(Clone, Copy)]
enum State {
    Init,
    Uninit,
    Partial(Range),
    Unsupported(&'static str),
}

pub(crate) struct DropAnalysis<A: Allocator> {
    states: Vec<(u32, State), A>,
    fields: Vec<PlaceId, A>,
}

impl<A: Allocator> DropAnalysis<A> {
    pub(crate) fn state(&self, statement: u32) -> Result<DropState<'_>, StageBError> {
        let index = self
            .states
            .binary_search_by_key(&statement, |&(index, _)| index)
            .map_err(|_| StageBError::MissingDropState { statement })?;
        match self.states[index].1 {
            State::Init => Ok(DropState::Init),
            State::Uninit => Ok(DropState::Uninit),
            State::Partial(fields) => Ok(DropState::Partial(&self.fields[fields.range()])),
            State::Unsupported(operation) => Err(StageBError::Unsupported { statement, operation }),
        }
    }
}

pub(crate) fn analyze<A: Allocator + Copy>(
    body: VerifiedAirBody<'_>,
    alloc: A,
) -> Result<DropAnalysis<A>, BuildError> {
    let view = body.view();
    let mut analysis = DropAnalysis { states: Vec::new_in(alloc), fields: Vec::new_in(alloc) };
    if !view
        .statements
        .iter()
        .any(|row| matches!(row.kind, StmtKind::DropPlace { .. } | StmtKind::DropWith { .. }))
    {
        return Ok(analysis);
    }
    let projection = Projection::new(view, alloc)?;
    let Projection { builder, places, drops, uncertain, .. } = projection.run()?;
    let error = |what| BuildError::AirDrop { statement: 0, what };
    let flow = builder.finish().map_err(|_| error("invalid control flow for move analysis"))?;
    let inits = moves::inits(&flow, Plant::None, alloc)
        .map_err(|_| error("move analysis exceeded its bounds"))?;
    let mut children = Vec::new_in(alloc);
    for (index, row) in view.places.iter().enumerate() {
        if let Some(parent) = row.parent {
            children.push((places[parent.index()], places[index], PlaceId(index as u32)));
        }
    }
    children.sort_unstable_by_key(|&(parent, child, _)| (parent.0, child.0));
    children.dedup_by_key(|entry| (entry.0.0, entry.1.0));
    for row in drops {
        let block = flow.stmt_block[row.flow.index()];
        let place = view.places[row.place.index()];
        let state = if !inits.reached[block.index()] {
            State::Uninit
        } else if let Some(what) = uncertain[place.local.index()] {
            State::Unsupported(what)
        } else if indirect(view, row.place) {
            State::Unsupported("automatic drop through a non-owning place")
        } else {
            let drop = DropAt {
                view,
                flow: &flow,
                inits: &inits,
                stmt: row.flow,
                places: &places,
                children: &children,
            };
            drop.plan(row.place, row.contextual, &mut analysis.fields, alloc)
        };
        analysis.states.push((row.statement, state));
    }
    Ok(analysis)
}

fn indirect(view: AirBodyView<'_>, mut place: PlaceId) -> bool {
    loop {
        let row = view.places[place.index()];
        if matches!(row.projection, Some(Proj::Deref)) {
            return true;
        }
        let Some(parent) = row.parent else {
            return false;
        };
        place = parent;
    }
}

struct DropAt<'a, A: Allocator> {
    view: AirBodyView<'a>,
    flow: &'a Flow<A>,
    inits: &'a Inits<A>,
    stmt: FlowStmt,
    places: &'a [FlowPlace],
    children: &'a [(FlowPlace, FlowPlace, PlaceId)],
}

impl<A: Allocator + Copy> DropAt<'_, A> {
    fn kind(&self, place: PlaceId) -> DropKind {
        moves::drop_kind(self.flow, self.inits, self.stmt, self.places[place.index()])
    }

    fn plan(
        &self,
        place: PlaceId,
        contextual: bool,
        fields: &mut Vec<PlaceId, A>,
        alloc: A,
    ) -> State {
        let kind = self.kind(place);
        match kind {
            DropKind::Static => return State::Init,
            DropKind::Nothing => {
                if !self.inits.drop_may_run(self.flow, self.stmt, self.places[place.index()]) {
                    return State::Uninit;
                }
            }
            DropKind::Flag => {
                return State::Unsupported("drop needs a runtime initialization flag");
            }
            DropKind::Open => {}
        }
        if contextual {
            return State::Unsupported("partial contextual drop");
        }
        let start = fields.len();
        if let Err(what) = self.collect_fields(place, fields, alloc) {
            fields.truncate(start);
            return State::Unsupported(what);
        }
        let end = fields.len();
        if end == start {
            return State::Uninit;
        }
        // Stage B's drop chain consumes the stack from its end. Rust field
        // destruction runs in declaration order, including nested tuples.
        let Ok(start_id) = u32::try_from(start) else {
            fields.truncate(start);
            return State::Unsupported("partial drop field table exceeds u32");
        };
        let Ok(end_id) = u32::try_from(end) else {
            fields.truncate(start);
            return State::Unsupported("partial drop field table exceeds u32");
        };
        fields[start..end].reverse();
        State::Partial(Range { start: start_id, end: end_id })
    }

    fn collect_fields(
        &self,
        place: PlaceId,
        fields: &mut Vec<PlaceId, A>,
        alloc: A,
    ) -> Result<(), &'static str> {
        let mut pending = Vec::new_in(alloc);
        self.push_fields(place, &mut pending)?;
        while let Some(field) = pending.pop() {
            match self.kind(field) {
                DropKind::Static => fields.push(field),
                DropKind::Nothing => {
                    if self.inits.drop_may_run(self.flow, self.stmt, self.places[field.index()]) {
                        self.push_fields(field, &mut pending)?;
                    }
                }
                DropKind::Flag => return Err("partial drop needs a runtime initialization flag"),
                DropKind::Open => self.push_fields(field, &mut pending)?,
            }
        }
        Ok(())
    }

    fn push_fields(
        &self,
        place: PlaceId,
        pending: &mut Vec<PlaceId, A>,
    ) -> Result<(), &'static str> {
        let ty = self.view.places[place.index()].ty;
        let parent = self.places[place.index()];
        let start = self.children.partition_point(|entry| entry.0.0 < parent.0);
        let end = self.children[start..].partition_point(|entry| entry.0 == parent) + start;
        let children = &self.children[start..end];
        match self.view.tys.get(ty) {
            Some(PortableTy::Tuple(types)) => {
                let Some(types) = self.view.tys.list(types) else {
                    return Err("partial drop tuple field types");
                };
                self.push_children(children, types, pending, |proj| match proj {
                    FlowProj::Field(index) => Some(index),
                    _ => None,
                })
            }
            Some(PortableTy::Array(elem, count)) => {
                let count = usize::try_from(count).map_err(|_| "partial array drop length")?;
                let types = core::iter::repeat_n(elem, count);
                self.push_children(children, types, pending, |proj| match proj {
                    FlowProj::ConstantIndex { offset, from_end: false, .. } => Some(offset),
                    _ => None,
                })
            }
            _ => Err("partial drop requires a complete field tree without a custom destructor"),
        }
    }

    fn push_children(
        &self,
        children: &[(FlowPlace, FlowPlace, PlaceId)],
        types: impl ExactSizeIterator<Item = AirTy>,
        pending: &mut Vec<PlaceId, A>,
        index: impl Fn(FlowProj) -> Option<u32>,
    ) -> Result<(), &'static str> {
        if children.len() < types.len() {
            return Err("partial drop has an unrepresented field");
        }
        let start = pending.len();
        pending.resize(start + types.len(), PlaceId(u32::MAX));
        for &(_, child, original) in children {
            if let Some(field) = self.flow.place(child).proj.and_then(&index)
                && let Some(slot) = pending[start..].get_mut(field as usize)
            {
                *slot = original;
            }
        }
        for (field, ty) in pending[start..].iter().zip(types) {
            if self.view.places.get(field.index()).is_none_or(|place| place.ty != ty) {
                return Err("partial drop has an unrepresented field");
            }
        }
        pending[start..].reverse();
        Ok(())
    }
}

fn array_index(array: Option<PortableTy>, offset: u32, from_end: bool) -> Option<FlowProj> {
    let PortableTy::Array(_, count) = array? else {
        return None;
    };
    let index = if from_end { count.checked_sub(u64::from(offset))? } else { u64::from(offset) };
    if index >= count {
        return None;
    }
    let offset = u32::try_from(index).ok()?;
    let min_length = offset.checked_add(1)?;
    Some(FlowProj::ConstantIndex { offset, min_length, from_end: false })
}

struct DropRow {
    statement: u32,
    flow: FlowStmt,
    place: PlaceId,
    contextual: bool,
}

struct Projection<'a, A: Allocator + Copy> {
    view: AirBodyView<'a>,
    builder: FlowBuilder<A>,
    places: Vec<FlowPlace, A>,
    uncertain: Vec<Option<&'static str>, A>,
    ambiguous: Vec<bool, A>,
    drops: Vec<DropRow, A>,
    scratch: FlowPlace,
    operands: Vec<FlowOperand, A>,
    targets: Vec<FlowBlock, A>,
}

impl<'a, A: Allocator + Copy> Projection<'a, A> {
    fn new(view: AirBodyView<'a>, alloc: A) -> Result<Self, BuildError> {
        // Points double statement IDs. Each source row adds at most five rows.
        const LIMIT: usize = u32::MAX as usize / 10;
        if view.locals.len() >= LIMIT
            || view.places.len() >= LIMIT
            || view.statements.len() >= LIMIT
            || view.operands.len() >= LIMIT
            || view.cases.len() >= LIMIT
        {
            return Err(BuildError::AirDrop {
                statement: 0,
                what: "AIR columns exceed move analysis bounds",
            });
        }
        let args = view.locals[1..]
            .iter()
            .take_while(|decl| matches!(decl.kind, LocalKind::Param(_)))
            .count() as u32;
        let mut builder = FlowBuilder::new_in(view.locals.len() as u32 + 1, args, alloc);
        let scratch = builder.local(view.locals.len() as u32);
        for (index, decl) in view.locals.iter().enumerate() {
            if matches!(view.tys.get(decl.ty), Some(PortableTy::OutRef(_))) {
                builder.mark_out_param(FlowLocal(index as u32));
            }
        }
        for _ in view.blocks {
            builder.block();
        }
        let mut places: Vec<FlowPlace, A> = Vec::new_in(alloc);
        let mut ambiguous: Vec<bool, A> = Vec::new_in(alloc);
        for row in view.places {
            let (place, aliases) = match (row.parent, row.projection) {
                (Some(parent), Some(proj)) => {
                    let at = places[parent.index()];
                    let aliases = match proj {
                        Proj::Index(_) | Proj::Fields(_) | Proj::Subslice { .. } => true,
                        Proj::ConstIndex { offset, from_end, .. } => array_index(
                            view.tys.get(view.places[parent.index()].ty),
                            offset,
                            from_end,
                        )
                        .is_none(),
                        _ => false,
                    };
                    let projected = match proj {
                        Proj::Field(index) => builder.project(at, FlowProj::Field(index)),
                        Proj::Fields(mask) => builder.project_fields(at, mask),
                        Proj::Deref => builder.project(at, FlowProj::Deref),
                        Proj::DerefBox => builder.project(at, FlowProj::DerefBox),
                        Proj::Index(_) => builder.project(at, FlowProj::Index),
                        Proj::ConstIndex { offset, min_length, from_end } => {
                            let ty = view.places[parent.index()].ty;
                            let proj = array_index(view.tys.get(ty), offset, from_end).unwrap_or(
                                FlowProj::ConstantIndex { offset, min_length, from_end },
                            );
                            builder.project(at, proj)
                        }
                        Proj::Subslice { from, to, from_end } => {
                            builder.project(at, FlowProj::Subslice { from, to, from_end })
                        }
                        Proj::Downcast(variant) => builder.project(at, FlowProj::Downcast(variant)),
                    };
                    (projected, aliases || ambiguous[parent.index()])
                }
                (None, None) => (builder.local(row.local.0), false),
                _ => {
                    return Err(BuildError::AirDrop {
                        statement: 0,
                        what: "invalid place during move analysis",
                    });
                }
            };
            places.push(place);
            ambiguous.push(aliases);
        }
        let mut uncertain = Vec::new_in(alloc);
        uncertain.resize(view.locals.len(), None);
        Ok(Self {
            view,
            builder,
            places,
            uncertain,
            ambiguous,
            drops: Vec::new_in(alloc),
            scratch,
            operands: Vec::new_in(alloc),
            targets: Vec::new_in(alloc),
        })
    }

    fn place(&self, place: PlaceId) -> FlowPlace {
        self.places[place.index()]
    }

    fn mark_uncertain(&mut self, place: PlaceId, what: &'static str) {
        self.uncertain[self.view.places[place.index()].local.index()] = Some(what);
    }

    fn write(&mut self, place: PlaceId) -> FlowPlace {
        if self.ambiguous[place.index()] {
            self.mark_uncertain(place, "drop after writing through an overlapping projection");
        }
        self.place(place)
    }

    fn operand(&mut self, operand: Operand) -> FlowOperand {
        match operand {
            Operand::Copy(place) => FlowOperand::Copy(self.place(place)),
            Operand::Move(place) => {
                if self.ambiguous[place.index()] || indirect(self.view, place) {
                    self.mark_uncertain(
                        place,
                        "drop after moving through an overlapping projection",
                    );
                }
                FlowOperand::Move(self.place(place))
            }
            Operand::Const(_) => FlowOperand::Const,
        }
    }

    fn push_operand(&mut self, operand: Operand) {
        let operand = self.operand(operand);
        self.operands.push(operand);
    }

    fn gather(&mut self, range: Range) {
        for &operand in &self.view.operands[range.range()] {
            self.push_operand(operand);
        }
    }

    fn value(&mut self, value: Value) {
        match value {
            Value::Use(operand)
            | Value::Unary { operand, .. }
            | Value::Cast { operand, .. }
            | Value::Repeat { operand, .. } => self.push_operand(operand),
            Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                self.push_operand(lhs);
                self.push_operand(rhs);
            }
            Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                self.gather(operands);
            }
            Value::RawAddress { .. }
            | Value::Len(_)
            | Value::Discriminant(_)
            | Value::SizeOf(_)
            | Value::AlignOf(_)
            | Value::ThreadLocalAddr(_)
            | Value::OffsetOf { .. } => {}
        }
    }

    fn callee(&mut self, callee: CalleeId) {
        match self.view.callees[callee.index()] {
            Callee::Value(operand) | Callee::WitnessMethod { witness: operand, .. } => {
                self.push_operand(operand);
            }
            Callee::FnItem { .. } | Callee::Method { .. } | Callee::Intrinsic { .. } => {}
        }
    }

    fn abort(&mut self, span: FlowSpan) {
        self.builder.stmt(FlowStmtKind::Unreachable, span);
    }

    fn finish_edge(&mut self, next: Option<Block>, unwind: Unwind, span: FlowSpan) {
        match (next, unwind) {
            (Some(next), Unwind::Cleanup(cleanup)) => {
                self.builder.switch(self.scratch, &[FlowBlock(next.0), FlowBlock(cleanup.0)], span);
            }
            (Some(next), _) | (None, Unwind::Cleanup(next)) => {
                self.builder.goto(FlowBlock(next.0), span);
            }
            (None, _) => self.abort(span),
        }
    }

    fn call(&mut self, dest: Option<PlaceId>, next: Option<Block>, unwind: Unwind, span: FlowSpan) {
        if let (Some(next), Unwind::Cleanup(cleanup)) = (next, unwind) {
            self.builder.call(&self.operands, self.scratch, span);
            if let Some(dest) = dest {
                let normal = self.builder.block();
                self.builder.switch(self.scratch, &[normal, FlowBlock(cleanup.0)], span);
                self.builder.start(normal);
                let output = self.write(dest);
                self.builder.assign(output, FlowOperand::Const, span);
                self.builder.goto(FlowBlock(next.0), span);
                return;
            }
        } else {
            let output = match (dest, next) {
                (Some(place), Some(_)) => self.write(place),
                _ => self.scratch,
            };
            self.builder.call(&self.operands, output, span);
        }
        self.finish_edge(next, unwind, span);
    }

    fn run(mut self) -> Result<Self, BuildError> {
        for (block, row) in self.view.blocks.iter().enumerate() {
            self.builder.start(FlowBlock(block as u32));
            for statement in row.stmts.range() {
                let row = self.view.statements[statement];
                let span = FlowSpan { lo: row.span.lo, hi: row.span.hi };
                self.emit(statement as u32, row.kind, span)?;
            }
        }
        Ok(self)
    }

    fn emit(&mut self, statement: u32, kind: StmtKind, span: FlowSpan) -> Result<(), BuildError> {
        self.operands.clear();
        match kind {
            StmtKind::Assign { dest, value: Value::Use(operand) } => {
                let operand = self.operand(operand);
                let dest = self.write(dest);
                self.builder.assign(dest, operand, span);
            }
            StmtKind::Assign { dest, value } => {
                self.value(value);
                let dest = self.write(dest);
                self.builder.aggregate(dest, &self.operands, span);
            }
            StmtKind::BorrowPlace { dest, place, kind, .. } => {
                let dest = self.write(dest);
                if matches!(kind, BorrowKind::Out) {
                    self.mark_uncertain(
                        place,
                        "drop after an out borrow without edge-specific initialization",
                    );
                }
                let place = self.place(place);
                let kind = match kind {
                    BorrowKind::Shared => FlowBorrow::Shared,
                    BorrowKind::Mut => FlowBorrow::Mut,
                    BorrowKind::TwoPhase => FlowBorrow::TwoPhase,
                    BorrowKind::Shallow => FlowBorrow::Shallow,
                    BorrowKind::Out => FlowBorrow::Out,
                };
                let origin = self.builder.origin(false);
                self.builder.borrow(dest, kind, place, origin, span);
            }
            StmtKind::LoadPlace { dest, place } | StmtKind::MovePlace { dest, place } => {
                let operand = if matches!(kind, StmtKind::LoadPlace { .. }) {
                    Operand::Copy(place)
                } else {
                    Operand::Move(place)
                };
                let operand = self.operand(operand);
                let dest = self.write(dest);
                self.builder.assign(dest, operand, span);
            }
            StmtKind::StorePlace { place, value } => {
                let value = self.operand(value);
                let dest = self.write(place);
                self.builder.assign(dest, value, span);
            }
            StmtKind::DropPlace { place, next, unwind }
            | StmtKind::DropWith { place, next, unwind, .. } => {
                let drop = self.write(place);
                let flow = self.builder.stmt(FlowStmtKind::Drop(drop), span);
                self.drops.push(DropRow {
                    statement,
                    flow,
                    place,
                    contextual: matches!(kind, StmtKind::DropWith { .. }),
                });
                self.finish_edge(Some(next), unwind, span);
            }
            StmtKind::StorageLive(local) => {
                self.builder.stmt(FlowStmtKind::StorageLive(FlowLocal(local.0)), span);
            }
            StmtKind::StorageDead(local) => {
                self.builder.stmt(FlowStmtKind::StorageDead(FlowLocal(local.0)), span);
            }
            StmtKind::CallPoly { callee, witness_args, using_args, args, dest, next, unwind } => {
                self.callee(callee);
                self.gather(witness_args);
                self.gather(using_args);
                self.gather(args);
                self.call(dest, next, unwind, span);
            }
            StmtKind::Intrinsic { callee, args, dest, next, unwind } => {
                self.callee(callee);
                self.gather(args);
                self.call(dest, next, unwind, span);
            }
            StmtKind::MakeClosure { dest, captures, .. } => {
                self.gather(captures);
                let dest = self.write(dest);
                self.builder.aggregate(dest, &self.operands, span);
            }
            StmtKind::Suspend { kind, resume, drop } => {
                let drop = FlowBlock(drop.0);
                if let SuspendKind::Do { operand, dest } = kind {
                    let operand = self.operand(operand);
                    self.builder.assign(self.scratch, operand, span);
                    let resumed = self.builder.block();
                    self.builder.suspend(resumed, drop);
                    self.builder.start(resumed);
                    let dest = self.write(dest);
                    self.builder.assign(dest, FlowOperand::Const, span);
                    self.builder.goto(FlowBlock(resume.0), span);
                } else {
                    self.builder.suspend(FlowBlock(resume.0), drop);
                }
            }
            StmtKind::SwitchInt { on, cases, otherwise } => {
                let operand = self.operand(on);
                self.builder.assign(self.scratch, operand, span);
                self.targets.clear();
                self.targets.push(FlowBlock(otherwise.0));
                for case in &self.view.cases[cases.range()] {
                    self.targets.push(FlowBlock(case.target.0));
                }
                self.builder.switch(self.scratch, &self.targets, span);
            }
            StmtKind::Goto(next) => {
                self.builder.goto(FlowBlock(next.0), span);
            }
            StmtKind::Assert { cond, msg, next, unwind, .. } => {
                let cond = self.operand(cond);
                self.builder.assign(self.scratch, cond, span);
                if let Unwind::Cleanup(cleanup) = unwind {
                    let fail = self.builder.block();
                    self.builder.switch(self.scratch, &[FlowBlock(next.0), fail], span);
                    self.builder.start(fail);
                    self.gather(msg);
                    self.builder.aggregate(self.scratch, &self.operands, span);
                    self.builder.goto(FlowBlock(cleanup.0), span);
                } else {
                    self.builder.goto(FlowBlock(next.0), span);
                }
            }
            StmtKind::RefineCheck { cond, next, unwind } => {
                let cond = self.operand(cond);
                self.builder.assign(self.scratch, cond, span);
                self.finish_edge(Some(next), unwind, span);
            }
            StmtKind::SetDiscriminant { place, .. } => {
                self.mark_uncertain(
                    place,
                    "drop after changing a discriminant independently of its payload",
                );
            }
            StmtKind::Deinit(place) => {
                let place = self.write(place);
                self.builder.stmt(FlowStmtKind::Drop(place), span);
            }
            StmtKind::Assume(operand) => {
                let operand = self.operand(operand);
                self.builder.assign(self.scratch, operand, span);
            }
            StmtKind::Return | StmtKind::TailCall { .. } => {
                self.builder.ret(span);
            }
            StmtKind::Unreachable
            | StmtKind::Terminate
            | StmtKind::Resume
            | StmtKind::Cancelled => {
                self.abort(span);
            }
            StmtKind::InlineAsm { .. } | StmtKind::Defer(_) => {
                return Err(BuildError::AirDrop {
                    statement,
                    what: "statement has no move analysis projection",
                });
            }
            StmtKind::FakeRead(_) | StmtKind::TwoPhaseActivate(_) | StmtKind::Nop => {}
        }
        Ok(())
    }
}
