//! Project typed AIR into the move analysis used to elaborate drops.

use core::alloc::Allocator;

use blaze_air::lower_stage_b::{
    DropField, DropFlags, DropPlan, DropProjection, DropState, DropStep, StageBError, VariantDrop,
};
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
use blaze_typeck::{AdtKind, PNode, PTy};

use crate::layout::{LayoutCx, Layouts};
use crate::{Adts, BuildError};

#[derive(Clone, Copy)]
enum State {
    Init,
    Uninit,
    Maybe,
    Partial(Range),
    Unsupported(&'static str),
}

#[derive(Clone, Copy)]
enum Shape {
    Struct(usize),
    Enum(Range),
    Box,
    Destructor,
}

#[derive(Clone, Copy)]
struct Variant {
    discriminant: u128,
    fields: usize,
    inhabited: bool,
}

pub(crate) struct DropAnalysis<A: Allocator> {
    states: Vec<(u32, State), A>,
    steps: Vec<DropStep, A>,
    variants: Vec<VariantDrop, A>,
    flags: Vec<PlaceId, A>,
    affected: Vec<Range, A>,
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
            State::Maybe => Ok(DropState::Maybe),
            State::Partial(root) => Ok(DropState::Partial(DropPlan {
                root, steps: &self.steps, variants: &self.variants,
            })),
            State::Unsupported(operation) => Err(StageBError::Unsupported { statement, operation }),
        }
    }

    pub(crate) fn flags(&self) -> DropFlags<'_> {
        DropFlags { places: &self.flags, affected: &self.affected }
    }
}

pub(crate) fn analyze<A: Allocator + Copy>(
    body: VerifiedAirBody<'_>,
    ground_types: &[PTy],
    layouts: &mut Layouts<A>,
    layout_cx: &mut LayoutCx<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<DropAnalysis<A>, BuildError> {
    let view = body.view();
    let mut analysis = DropAnalysis {
        states: Vec::new_in(alloc),
        steps: Vec::new_in(alloc),
        variants: Vec::new_in(alloc),
        flags: Vec::new_in(alloc),
        affected: Vec::new_in(alloc),
    };
    if !view
        .statements
        .iter()
        .any(|row| matches!(row.kind, StmtKind::DropPlace { .. } | StmtKind::DropWith { .. }))
    {
        return Ok(analysis);
    }
    let projection = Projection::new(view, alloc)?;
    let Projection { builder, places, drops, uncertain, changed, .. } = projection.run()?;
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
    let mut modified = Vec::new_in(alloc);
    modified.resize(flow.places.len(), false);
    for (&path, &changed) in places.iter().zip(&changed) {
        modified[path.index()] |= changed;
    }
    let mut split = Vec::new_in(alloc);
    split.resize(flow.places.len(), false);
    for &(parent, child, _) in children.iter().rev() {
        if !matches!(flow.place(child).proj, Some(FlowProj::Deref)) {
            split[parent.index()] |= modified[child.index()] || split[child.index()];
        }
    }
    let mut shapes = Vec::new_in(alloc);
    shapes.resize(view.tys.len(), None);
    let mut variants = Vec::new_in(alloc);
    for (row, path) in view.places.iter().zip(&places) {
        let Some(PortableTy::Adt { .. }) = view.tys.get(row.ty) else {
            continue;
        };
        let shape = &mut shapes[row.ty.index()];
        if !split[path.index()] || shape.is_some() {
            continue;
        }
        let ty = *ground_types.get(row.ty.index()).ok_or_else(|| error("an ADT without a ground type"))?;
        let Ok(PNode::Adt(item, _)) = layout_cx.ground.view().node(ty) else {
            return Err(error("an AIR ADT whose ground type is not an ADT"));
        };
        let adt = adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
        *shape = match adt.kind {
            _ if adts.lang_adt(blaze_typeck::LangItem::OwnedBox) == Some(item) => Some(Shape::Box),
            _ if adts.drop_impl(ty, layout_cx.ground)?.is_some() => Some(Shape::Destructor),
            AdtKind::Struct => {
                let variant = adt.variants.first().ok_or_else(|| error("a struct without its variant"))?;
                Some(Shape::Struct(variant.fields.len as usize))
            }
            AdtKind::Enum => {
                let id = layouts.of(ty, layout_cx).map_err(crate::shims::layout_error)?;
                let start = variants.len();
                for (index, variant) in adt.variants.iter().enumerate() {
                    let index = index as u32;
                    let discriminant = layouts.discriminant(id, index)
                        .ok_or_else(|| error("an enum variant without a discriminant"))? as u128;
                    let inhabited = layouts.variant(id, index)
                        .is_some_and(|variant| !layouts.get(variant).uninhabited);
                    variants.push(Variant { discriminant, fields: variant.fields.len as usize, inhabited });
                }
                Some(Shape::Enum(table_range(start, variants.len()).map_err(error)?))
            }
            _ => None,
        };
    }
    let mut flagged = Vec::new_in(alloc);
    flagged.resize(flow.places.len(), None);
    for row in drops {
        let block = flow.stmt_block[row.flow.index()];
        let place = view.places[row.place.index()];
        let step_start = analysis.steps.len();
        let state = if !inits.reached[block.index()] {
            State::Uninit
        } else if indirect(view, row.place) {
            // An overwrite drops the pointee independently of the pointer's move state.
            State::Init
        } else if let Some(what) = uncertain[place.local.index()] {
            State::Unsupported(what)
        } else if indexed(view, row.place) {
            State::Init
        } else {
            let drop = DropAt {
                view,
                flow: &flow,
                inits: &inits,
                stmt: row.flow,
                places: &places,
                children: &children,
                split: &split,
                shapes: &shapes,
                variants: &variants,
                #[cfg(test)]
                planted: adts.planted(),
            };
            drop.plan(row.place, row.contextual, &mut analysis, alloc)
        };
        match state {
            State::Maybe => flagged[places[row.place.index()].index()] = Some(row.place),
            State::Partial(_) => {
                for step in &analysis.steps[step_start..] {
                    let field = match step {
                        DropStep::Field(field) | DropStep::BoxFree(field)
                        | DropStep::Untouched { owner: field, .. }
                        | DropStep::Match { field, .. } => field,
                    };
                    if field.flagged {
                        flagged[places[field.place.index()].index()] = Some(field.place);
                    }
                }
            }
            _ => {}
        }
        analysis.states.push((row.statement, state));
    }
    analysis.states.sort_unstable_by_key(|&(statement, _)| statement);
    if flagged.iter().any(Option::is_some) {
        let mut ranges = Vec::new_in(alloc);
        ranges.resize(flow.places.len(), Range::EMPTY);
        let mut pending = Vec::new_in(alloc);
        // A preorder puts a place's own flag first and keeps its subtree contiguous.
        for local in 0..view.locals.len() {
            pending.push((flow.local_place(FlowLocal(local as u32)), false));
            while let Some((path, exiting)) = pending.pop() {
                let range = &mut ranges[path.index()];
                let cursor = analysis.flags.len() as u32;
                if exiting {
                    range.end = cursor;
                } else {
                    range.start = cursor;
                    if let Some(place) = flagged[path.index()] {
                        analysis.flags.push(place);
                    }
                    pending.push((path, true));
                    for &(_, child, _) in children_of(&children, path).iter().rev() {
                        pending.push((child, false));
                    }
                }
            }
        }
        analysis.affected.extend(places.iter().map(|path| ranges[path.index()]));
    }
    Ok(analysis)
}

fn table_range(start: usize, end: usize) -> Result<Range, &'static str> {
    let bound = "partial drop table exceeds u32";
    Ok(Range {
        start: u32::try_from(start).map_err(|_| bound)?,
        end: u32::try_from(end).map_err(|_| bound)?,
    })
}

fn children_of(
    children: &[(FlowPlace, FlowPlace, PlaceId)],
    parent: FlowPlace,
) -> &[(FlowPlace, FlowPlace, PlaceId)] {
    let start = children.partition_point(|entry| entry.0.0 < parent.0);
    let end = children[start..].partition_point(|entry| entry.0 == parent) + start;
    &children[start..end]
}

fn indirect(view: AirBodyView<'_>, mut place: PlaceId) -> bool {
    has_projection(view, place, |proj| matches!(proj, Proj::Deref))
}

fn indexed(view: AirBodyView<'_>, place: PlaceId) -> bool {
    has_projection(view, place, |proj| matches!(proj, Proj::Index(_)))
}

fn has_projection(view: AirBodyView<'_>, mut place: PlaceId, matches: impl Fn(Proj) -> bool) -> bool {
    loop {
        let row = view.places[place.index()];
        if row.projection.is_some_and(&matches) {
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
    split: &'a [bool],
    shapes: &'a [Option<Shape>],
    variants: &'a [Variant],
    #[cfg(test)]
    planted: crate::Planted,
}

impl<A: Allocator + Copy> DropAt<'_, A> {
    fn kind(&self, place: PlaceId) -> DropKind {
        let path = self.places[place.index()];
        let ty = self.view.places[place.index()].ty;
        if matches!(self.shapes[ty.index()], Some(Shape::Destructor)) {
            // A custom destructor consumes the whole place. Child projections
            // include assignments and borrows through its fields.
            let block = self.flow.stmt_block[self.stmt.index()];
            return match self.inits.place_state_at(self.flow, block, self.stmt, path) {
                (false, _) => DropKind::Nothing,
                (true, false) => DropKind::Static,
                (true, true) => DropKind::Flag,
            };
        }
        moves::drop_kind(self.flow, self.inits, self.stmt, path)
    }

    fn plan(
        &self,
        place: PlaceId,
        contextual: bool,
        analysis: &mut DropAnalysis<A>,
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
            DropKind::Flag if self.whole_drop(place) => return State::Maybe,
            DropKind::Flag => {}
            DropKind::Open => {}
        }
        if contextual {
            return State::Unsupported("partial contextual drop");
        }
        let start = analysis.steps.len();
        let variant_start = analysis.variants.len();
        let mut steps = Vec::new_in(alloc);
        match self.collect_open(place, kind, &mut steps, analysis, alloc)
            .and_then(|()| Self::save_steps(analysis, &steps))
        {
            Ok(range) if range.start == range.end => State::Uninit,
            Ok(range) => State::Partial(range),
            Err(what) => {
                analysis.steps.truncate(start);
                analysis.variants.truncate(variant_start);
                State::Unsupported(what)
            }
        }
    }

    fn save_steps(analysis: &mut DropAnalysis<A>, steps: &[DropStep]) -> Result<Range, &'static str> {
        let start = analysis.steps.len();
        analysis.steps.extend_from_slice(steps);
        table_range(start, analysis.steps.len())
    }

    fn whole_drop(&self, place: PlaceId) -> bool {
        let ty = self.view.places[place.index()].ty;
        !self.split[self.places[place.index()].index()]
            || matches!(self.shapes[ty.index()], Some(Shape::Destructor))
    }

    fn collect(
        &self,
        place: PlaceId,
        steps: &mut Vec<DropStep, A>,
        analysis: &mut DropAnalysis<A>,
        alloc: A,
    ) -> Result<(), &'static str> {
        let path = self.places[place.index()];
        let kind = self.kind(place);
        match kind {
            DropKind::Nothing if self.whole_drop(place)
                || !self.inits.drop_may_run(self.flow, self.stmt, path) => {}
            DropKind::Static => steps.push(DropStep::Field(DropField { place, flagged: false })),
            DropKind::Flag if self.whole_drop(place) => {
                steps.push(DropStep::Field(DropField { place, flagged: true }));
            }
            _ => self.collect_open(place, kind, steps, analysis, alloc)?,
        }
        Ok(())
    }

    fn collect_open(
        &self,
        place: PlaceId,
        kind: DropKind,
        steps: &mut Vec<DropStep, A>,
        analysis: &mut DropAnalysis<A>,
        alloc: A,
    ) -> Result<(), &'static str> {
        let ty = self.view.places[place.index()].ty;
        let path = self.places[place.index()];
        let children = children_of(self.children, path);
        let field = DropField { place, flagged: kind == DropKind::Flag };
        match self.shapes[ty.index()] {
            Some(Shape::Box) => {
                #[cfg(test)]
                if self.planted == crate::Planted::MovedBoxDroppedWhole {
                    steps.push(DropStep::Field(field));
                    return Ok(());
                }
                let [(_, contents, original)] = children else {
                    return Err("an open Box without exactly one contents move path");
                };
                if self.flow.place(*contents).proj != Some(FlowProj::DerefBox)
                    || kind == DropKind::Nothing
                {
                    return Err("an open Box without an initialized allocation");
                }
                self.collect(*original, steps, analysis, alloc)?;
                #[cfg(test)]
                if self.planted == crate::Planted::MovedBoxNotFreed {
                    return Ok(());
                }
                steps.push(DropStep::BoxFree(field));
            }
            Some(Shape::Enum(range)) => {
                if kind == DropKind::Nothing {
                    return Err("an open enum without an initialized discriminant");
                }
                let variants = &self.variants[range.range()];
                let mut arms = Vec::new_in(alloc);
                let mut branch = Vec::new_in(alloc);
                for (index, variant) in variants.iter().enumerate() {
                    if !variant.inhabited || variant.fields == 0 {
                        continue;
                    }
                    let downcast = children.iter().find_map(|&(_, child, original)| {
                        (self.flow.place(child).proj == Some(FlowProj::Downcast(index as u32)))
                            .then_some((child, original))
                    });
                    if let Some((downcast, original)) = downcast {
                        let variant_kind = self.kind(original);
                        if !self.split[downcast.index()] {
                            match variant_kind {
                                DropKind::Static => branch.push(DropStep::Field(DropField { place, flagged: false })),
                                DropKind::Flag => branch.push(DropStep::Field(DropField { place: original, flagged: true })),
                                DropKind::Nothing => {}
                                DropKind::Open => {
                                    return Err("an untouched enum variant with a partial payload");
                                }
                            }
                        } else {
                            self.collect_children(
                            DropField { place: original, flagged: variant_kind == DropKind::Flag },
                            Some(index as u32),
                            variant_kind != DropKind::Nothing,
                            core::iter::repeat_n(None, variant.fields),
                            &mut branch,
                            analysis,
                            alloc,
                            Self::field_index,
                            )?;
                        }
                    } else {
                        // This variant had no projected moves. Its drop glue can
                        // consume the whole enum on this discriminant edge.
                        branch.push(DropStep::Field(DropField { place, flagged: false }));
                    }
                    if !branch.is_empty() {
                        arms.push(VariantDrop {
                            discriminant: variant.discriminant,
                            steps: Self::save_steps(analysis, &branch)?,
                        });
                        branch.clear();
                    }
                }
                if !arms.is_empty() {
                    let start = analysis.variants.len();
                    analysis.variants.extend_from_slice(&arms);
                    let variants = table_range(start, analysis.variants.len())?;
                    steps.push(DropStep::Match { field, variants });
                }
            }
            Some(Shape::Destructor) => return Ok(()),
            _ => {
                self.collect_fields(field, kind != DropKind::Nothing, steps, analysis, alloc)?;
            }
        }
        Ok(())
    }

    fn field_index(proj: FlowProj) -> Option<u32> {
        match proj {
            FlowProj::Field(index) => Some(index),
            _ => None,
        }
    }

    fn collect_fields(
        &self,
        owner: DropField,
        initialized: bool,
        steps: &mut Vec<DropStep, A>,
        analysis: &mut DropAnalysis<A>,
        alloc: A,
    ) -> Result<(), &'static str> {
        let ty = self.view.places[owner.place.index()].ty;
        let incomplete = "partial drop requires a complete field tree without a custom destructor";
        match self.view.tys.get(ty) {
            Some(PortableTy::Tuple(types) | PortableTy::Record { fields: types, .. }) => {
                let Some(types) = self.view.tys.list(types) else {
                    return Err("partial drop tuple field types");
                };
                self.collect_children(owner, None, initialized, types.map(Some), steps, analysis, alloc, Self::field_index)
            }
            Some(PortableTy::Closure { .. }) => {
                // Closures have a single field, their capture tuple.
                self.collect_children(owner, None, initialized, core::iter::once(None), steps, analysis, alloc, Self::field_index)
            }
            Some(PortableTy::Adt { .. }) => {
                let Some(Shape::Struct(count)) = self.shapes[ty.index()] else { return Err(incomplete) };
                self.collect_children(owner, None, initialized, core::iter::repeat_n(None, count), steps, analysis, alloc, Self::field_index)
            }
            Some(PortableTy::Array(elem, count)) => {
                let count = usize::try_from(count).map_err(|_| "partial array drop length")?;
                let types = core::iter::repeat_n(Some(elem), count);
                self.collect_children(owner, None, initialized, types, steps, analysis, alloc, |proj| match proj {
                    FlowProj::ConstantIndex { offset, from_end: false, .. } => Some(offset),
                    _ => None,
                })
            }
            _ => Err(incomplete),
        }
    }

    fn collect_children(
        &self,
        owner: DropField,
        variant: Option<u32>,
        initialized: bool,
        types: impl ExactSizeIterator<Item = Option<AirTy>>,
        steps: &mut Vec<DropStep, A>,
        analysis: &mut DropAnalysis<A>,
        alloc: A,
        index: impl Fn(FlowProj) -> Option<u32>,
    ) -> Result<(), &'static str> {
        let children = children_of(self.children, self.places[owner.place.index()]);
        let mut fields = Vec::new_in(alloc);
        fields.resize(types.len(), None);
        for &(_, child, original) in children {
            if let Some(field) = self.flow.place(child).proj.and_then(&index)
                && let Some(slot) = fields.get_mut(field as usize)
            {
                *slot = Some(original);
            }
        }
        for (index, (field, ty)) in fields.into_iter().zip(types).enumerate() {
            if let Some(place) = field {
                if ty.is_some_and(|ty| self.view.places[place.index()].ty != ty) {
                    return Err("partial drop field type differs from its parent layout");
                }
                self.collect(place, steps, analysis, alloc)?;
            } else if initialized {
                // A missing projection could only have been initialized or moved with its owner.
                let field = u32::try_from(index).map_err(|_| "partial drop field index exceeds u32")?;
                steps.push(DropStep::Untouched { owner, projection: DropProjection { variant, field } });
            }
        }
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
    changed: Vec<bool, A>,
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
        let mut changed = Vec::new_in(alloc);
        changed.resize(view.places.len(), false);
        Ok(Self {
            view,
            builder,
            places,
            uncertain,
            ambiguous,
            changed,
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
        if !indirect(self.view, place) {
            self.uncertain[self.view.places[place.index()].local.index()] = Some(what);
        }
    }

    fn write(&mut self, place: PlaceId) -> FlowPlace {
        // Pointee writes and dynamic-index replacements preserve the owner's move state.
        if indirect(self.view, place) || indexed(self.view, place) {
            return self.scratch;
        }
        self.invalidate(place, "drop after writing through an overlapping projection")
    }

    fn invalidate(&mut self, place: PlaceId, what: &'static str) -> FlowPlace {
        if indirect(self.view, place) {
            return self.scratch;
        }
        self.changed[place.index()] = true;
        if self.ambiguous[place.index()] {
            self.mark_uncertain(place, what);
        }
        self.place(place)
    }

    fn operand(&mut self, operand: Operand) -> FlowOperand {
        match operand {
            Operand::Copy(place) => FlowOperand::Copy(self.place(place)),
            // Reading a moved pointee leaves the pointer and its owner initialized.
            Operand::Move(place) if indirect(self.view, place) => FlowOperand::Copy(self.place(place)),
            Operand::Move(place) => {
                FlowOperand::Move(self.invalidate(place, "drop after moving through an overlapping projection"))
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
                let place = self.invalidate(place, "drop after deinitializing an overlapping projection");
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
            StmtKind::InlineAsm { operands, outputs, next, unwind, .. } => {
                self.gather(operands);
                self.builder.call(&self.operands, self.scratch, span);
                if let Some(next) = next {
                    if let Unwind::Cleanup(cleanup) = unwind {
                        let normal = self.builder.block();
                        self.builder.switch(self.scratch, &[normal, FlowBlock(cleanup.0)], span);
                        self.builder.start(normal);
                    }
                    for &place in self.view.asm_outputs[outputs.range()].iter().flatten() {
                        let place = self.write(place);
                        self.builder.assign(place, FlowOperand::Const, span);
                    }
                    self.builder.goto(FlowBlock(next.0), span);
                } else {
                    self.finish_edge(None, unwind, span);
                }
            }
            StmtKind::Defer(_) => {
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
