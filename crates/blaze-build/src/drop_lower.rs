//! Project typed AIR into move analysis for drops and linear consumption.

use core::alloc::Allocator;

use crate::lower_lir::{
    DropField, DropFlags, DropPlan, DropProjection, DropState, DropStep, NeedsDrop, StageBError, VariantDrop,
};
use blaze_typeck::typed_body::{
    AirTy, Block, BorrowKind, Callee, CalleeId, Local, LocalKind, LoweringView, Operand, PlaceId,
    PortableTy, Proj, Range, StmtKind, SuspendKind, Unwind, Value, VerifiedLowering,
};
use blaze_flow::flow::{
    Block as FlowBlock, BorrowKind as FlowBorrow, Bound, Flow, FlowBuilder, FlowError, Local as FlowLocal,
    Operand as FlowOperand, Place as FlowPlace, Proj as FlowProj, Span as FlowSpan,
    Stmt as FlowStmt, StmtKind as FlowStmtKind,
};
use blaze_flow::moves::{self, DropKind, Inits};
use blaze_flow::record::Plant;
use blaze_own::{Alloc, AllocFailure, Erased};
use blaze_own::cap::Vec;
use crate::guarded::{Guarded, guard, scratch};
use blaze_typeck::{AdtKind, PNode, PTy};

use crate::layout::{LayoutCx, Layouts, Variants};
use crate::instance::PtyMap;
use crate::{Adts, BuildError};

pub(super) fn bump_drop_candidate(stmt: StmtKind) -> Option<PlaceId> {
    if let StmtKind::DropWith { place, is_bump_alloc: true, needs_drop: false, .. } = stmt {
        Some(place)
    } else {
        None
    }
}

pub(super) fn elides_bump_drop(stmt: StmtKind, layout: NeedsDrop) -> bool {
    bump_drop_candidate(stmt).is_some()
        && matches!(layout, NeedsDrop::No | NeedsDrop::DropWithBumpElidable)
}

/// Projection and code generation must agree on the existence of an unwind
/// edge. Share the same ground layout query and cache.
pub(super) fn ground_needs_drop<A: Allocator + Copy>(
    ty: PTy, cx: &mut LayoutCx<'_, '_>, adts: &dyn Adts, answers: &mut PtyMap<bool, A>,
) -> Result<bool, BuildError> {
    if matches!(cx.ground.view().node(ty), Ok(PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_))) {
        return Ok(false);
    }
    crate::body_layout::cached_drop_answer(answers, ty, || {
        crate::drop_facts::needs_drop(
            ty,
            cx.ground,
            cx.facts,
            adts.lang_adt(blaze_typeck::LangItem::ManuallyDrop),
            &mut |ty, ground| adts.drop_impl(ty, ground),
            cx.scratch,
        ).map_err(crate::shims::needs_drop_error)
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ObligationKind {
    DropGlue,
    DropWithAlloc,
    LinearConsume,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LinearObligation {
    pub(crate) statement: u32,
    pub(crate) place: PlaceId,
    pub(crate) kind: ObligationKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LinearViolation {
    pub(crate) statement: u32,
    pub(crate) place: PlaceId,
    pub(crate) definitely_unconsumed: bool,
}

#[derive(Clone, Copy)]
enum State {
    Init,
    Uninit,
    Maybe,
    Partial(Range),
    LinearViolation(usize),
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
    alloc: A,
    states: Vec<State>,
    obligations: Vec<LinearObligation>,
    linear_violations: Vec<LinearViolation>,
    steps: Vec<DropStep>,
    variants: Vec<VariantDrop>,
    flags: Vec<PlaceId>,
    affected: Vec<Range>,
}

impl<A: Allocator> Drop for DropAnalysis<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() {
            self.states.clear_and_free();
            self.obligations.clear_and_free();
            self.linear_violations.clear_and_free();
            self.steps.clear_and_free();
            self.variants.clear_and_free();
            self.flags.clear_and_free();
            self.affected.clear_and_free();
        }
    }
}

impl<A: Allocator> DropAnalysis<A> {
    pub(crate) fn state(&self, statement: u32) -> Result<DropState<'_>, StageBError> {
        let index = self.obligation_index(statement)
            .ok_or(StageBError::MissingDropState { statement })?;
        let missing = || StageBError::MissingDropState { statement };
        match *self.states.get(index).ok_or_else(missing)? {
            State::Init => Ok(DropState::Init),
            State::Uninit => Ok(DropState::Uninit),
            State::Maybe => Ok(DropState::Maybe),
            State::Partial(root) => Ok(DropState::Partial(DropPlan {
                root, steps: &self.steps, variants: &self.variants,
            })),
            State::LinearViolation(row) => {
                let violation = self.linear_violations.get(row).ok_or_else(missing)?;
                if violation.statement != statement
                    || violation.place != self.obligations.get(index).ok_or_else(missing)?.place
                {
                    return Err(missing());
                }
                let operation = if violation.definitely_unconsumed {
                    "unconsumed #[blaze::linear] value"
                } else {
                    "conditionally or partially unconsumed #[blaze::linear] value"
                };
                Err(StageBError::Unsupported { statement: violation.statement, operation })
            }
            State::Unsupported(operation) => Err(StageBError::Unsupported { statement, operation }),
        }
    }

    pub(crate) fn flags(&self) -> DropFlags<'_> {
        DropFlags { places: &self.flags, affected: &self.affected }
    }

    pub(crate) fn obligations(&self) -> &[LinearObligation] {
        &self.obligations
    }

    #[cfg(test)]
    fn linear_violations(&self) -> &[LinearViolation] {
        &self.linear_violations
    }

    #[cfg(test)]
    fn obligation_kind(&self, statement: u32) -> Option<ObligationKind> {
        self.obligation_index(statement)
            .map(|index| self.obligations[index].kind)
    }

    fn obligation_index(&self, statement: u32) -> Option<usize> {
        self.obligations()
            .binary_search_by_key(&statement, |row| row.statement)
            .ok()
    }
}

/// A moved-out binding needs no teardown. Defer this question until
/// the lexical exits and their unwind edges are in logical statement order.
pub(super) fn live_unresolved_drop<A: Allocator + Copy>(
    view: LoweringView<'_>, missing: impl Iterator<Item = PlaceId>, coroutine: Option<(Local, Block)>, alloc: A,
) -> Result<Option<PlaceId>, BuildError> {
    let erased = Erased::new(alloc);
    let cx = erased.handle();
    let coroutine_state = coroutine.map(|(state, _)| state);
    let projection = Projection::new(view, coroutine_state, alloc, cx)?;
    // The early diagnostic pass has no layout proof. Keep all unwind edges.
    let Projection { builder, places, obligations, mut ambiguous, .. } =
        projection.run(&[], coroutine.map(|(_, entry)| entry), |_| Ok(NeedsDrop::MaybePoly))?;
    let (flow, inits) = move_facts(view, builder, &obligations.0, alloc)?;
    // Projection is complete. Reuse its per-place bit column for membership.
    let candidates = ambiguous.0.as_mut_slice();
    candidates.fill(false);
    for place in missing {
        *candidates.get_mut(place.index()).ok_or(BuildError::AirDrop {
            statement: 0, what: "missing allocator candidate outside AIR places",
        })? = true;
    }
    for row in obligations.0.iter() {
        if row.kind == ObligationKind::DropGlue && candidates.get(row.place.index()) == Some(&true) {
            let path = *places.0.get(row.place.index()).ok_or(BuildError::AirDrop {
                statement: row.statement, what: "missing allocator candidate move path",
            })?;
            let error = |what| BuildError::AirDrop { statement: row.statement, what };
            let block = flow.stmt_block.get(row.flow.index()).ok_or_else(|| error("missing drop block"))?;
            // Writes through a pointer or dynamic index project to scratch.
            // Their old pointee is live independently of the scratch path.
            if *inits.reached.get(block.index()).ok_or_else(|| error("missing block reachability"))?
                && (indirect(view, row.place, coroutine_state).map_err(error)?
                    || indexed(view, row.place).map_err(error)?
                    || inits.drop_may_run(&flow, row.flow, path))
            {
                return Ok(Some(row.place));
            }
        }
    }
    Ok(None)
}

fn move_facts<A: Allocator + Copy>(
    view: LoweringView<'_>, builder: FlowBuilder<A>, obligations: &[ObligationRow], alloc: A,
) -> Result<(Flow<A>, Inits<A>), BuildError> {
    let error = |what| BuildError::AirDrop { statement: 0, what };
    let flow = builder.finish().map_err(|cause| match cause {
        FlowError::UnfilledBlock(block) => BuildError::AirDrop {
            statement: view.blocks.get(block.index()).map_or(0, |row| row.stmts.start),
            what: "unfilled block in move analysis",
        },
        FlowError::Unterminated(block) => BuildError::AirDrop {
            statement: view.blocks.get(block.index()).map_or(0, |row| row.stmts.start),
            what: "unterminated block in move analysis",
        },
        FlowError::NotInBlock => error("invalid block nesting in move analysis"),
        FlowError::Empty => error("move analysis has no blocks"),
        FlowError::InvalidStageA => error("invalid Stage A tables in move analysis"),
        FlowError::InvalidSubsetStatement(stmt) => BuildError::AirDrop {
            // Projection can emit multiple flow statements per AIR statement.
            statement: obligations.iter().find(|row| row.flow == stmt).map_or(0, |row| row.statement),
            what: "move analysis subset names an unknown statement",
        },
    })?;
    let inits = moves::inits(&flow, Plant::None, alloc).map_err(|cause| error(match cause {
        Bound::InvalidFlow { table } => table,
        Bound::Passes { what, .. } => what,
        Bound::TierTwo { .. } => "move analysis exceeded its tier-two work budget",
    }))?;
    Ok((flow, inits))
}

#[expect(clippy::too_many_arguments, reason = "explicit drop-analysis inputs avoid ambient state")]
pub(crate) fn analyze_with_coroutine<A: Allocator + Copy>(
    body: VerifiedLowering<'_>,
    ground_types: &[PTy],
    layouts: &mut Layouts<A>,
    layout_cx: &mut LayoutCx<'_, '_>,
    adts: &dyn Adts,
    linear_locals: &[Local],
    coroutine: Option<(Local, Block)>,
    has_drop: Option<bool>,
    drop_answers: &mut PtyMap<bool, A>,
    alloc: A,
) -> Result<DropAnalysis<A>, BuildError> {
    let view = body.view();
    let mut analysis = DropAnalysis {
        alloc,
        states: Vec::new(),
        obligations: Vec::new(),
        linear_violations: Vec::new(),
        steps: Vec::new(),
        variants: Vec::new(),
        flags: Vec::new(),
        affected: Vec::new(),
    };
    if !has_drop.unwrap_or_else(|| {
        (0..view.stmt_len()).any(|index| {
            matches!(view.statement_at(index).kind, StmtKind::DropPlace { .. } | StmtKind::DropWith { .. })
        })
    }) {
        return Ok(analysis);
    }
    let erased = Erased::new(alloc);
    let cx = erased.handle();
    let coroutine_state = coroutine.map(|(state, _)| state);
    let projection = Projection::new(view, coroutine_state, alloc, cx)?;
    let Projection { builder, places, mut obligations, uncertain, changed, env_local, .. } =
        projection.run(linear_locals, coroutine.map(|(_, entry)| entry), |ty| {
            let ground = *ground_types.get(ty.index()).ok_or(BuildError::Malformed {
                what: "a contextual drop without an AIR ground type",
            })?;
            Ok(if ground_needs_drop(ground, layout_cx, adts, drop_answers)? {
                NeedsDrop::Yes
            } else {
                NeedsDrop::No
            })
        })?;
    let places = places.0.as_slice();
    let changed = changed.0.as_slice();
    let uncertain = uncertain.0.as_slice();
    let obligations = obligations.0.as_mut_slice();
    let error = |what| BuildError::AirDrop { statement: 0, what };
    let (flow, inits) = move_facts(view, builder, obligations, alloc)?;
    let mut children = scratch(Vec::new(), cx);
    for (index, row) in view.places.iter().enumerate() {
        let pid = PlaceId(u32::try_from(index).map_err(|_| error("drop place index exceeds u32"))?);
        if let Some(parent) = row.parent {
            if is_coroutine_env_deref(view, pid, coroutine_state).map_err(error)? {
                continue;
            }
            let parent = *places.get(parent.index()).ok_or_else(|| error("missing parent drop place"))?;
            let child = *places.get(index).ok_or_else(|| error("missing child drop place"))?;
            with alloc = cx { children.push((parent, child, pid)); }
        }
    }
    children.sort_unstable_by_key(|&(parent, child, _)| (parent.0, child.0));
    // Preserve the first projection for each sorted path pair.
    let mut previous = None;
    children.retain_mut(|entry| {
        let key = (entry.0.0, entry.1.0);
        previous.replace(key) != Some(key)
    });
    let mut modified = scratch(Vec::new(), cx);
    with alloc = cx { modified.resize(flow.places.len(), false); }
    for (&path, &changed) in places.iter().zip(changed) {
        *modified.get_mut(path.index()).ok_or_else(|| error("missing modified drop path"))? |= changed;
    }
    let mut split = scratch(Vec::new(), cx);
    with alloc = cx { split.resize(flow.places.len(), false); }
    for &(parent, child, _) in children.iter().rev() {
        if !matches!(flow.place(child).proj, Some(FlowProj::Deref)) {
            let changed = *modified.get(child.index()).ok_or_else(|| error("missing modified child"))?
                || *split.get(child.index()).ok_or_else(|| error("missing split child"))?;
            *split.get_mut(parent.index()).ok_or_else(|| error("missing split parent"))? |= changed;
        }
    }
    let mut shapes = scratch(Vec::new(), cx);
    with alloc = cx { shapes.resize(view.tys.len(), None); }
    let mut variants = scratch(Vec::new(), cx);
    for (row, path) in view.places.iter().zip(places) {
        let shape = shapes.get_mut(row.ty.index()).ok_or_else(|| error("missing drop shape"))?;
        if !*split.get(path.index()).ok_or_else(|| error("missing split path"))? || shape.is_some() {
            continue;
        }
        let portable = view.tys.get(row.ty);
        if let Some(PortableTy::Union(members)) = portable {
            let ty = *ground_types.get(row.ty.index()).ok_or_else(|| error("a union without a ground type"))?;
            let id = layouts.of(ty, layout_cx).map_err(crate::shims::layout_error)?;
            let start = variants.len();
            for index in 0..members.len() {
                let inhabited = match layouts.get(id).variants {
                    Variants::Multiple { .. } => layouts.variant(id, index)
                        .map_or(false, |variant| !layouts.get(variant).uninhabited),
                    Variants::Single { index: present } => index == present && !layouts.get(id).uninhabited,
                };
                let discriminant = if inhabited {
                    let value = layouts.discriminant(id, index)
                        .ok_or_else(|| error("a union variant without a discriminant"))?;
                    u128::from_ne_bytes(value.to_ne_bytes())
                } else {
                    u128::from(index)
                };
                with alloc = cx { variants.push(Variant { discriminant, fields: 1, inhabited }); }
            }
            *shape = Some(Shape::Enum(table_range(start, variants.len()).map_err(error)?));
            continue;
        }
        if !matches!(portable, Some(PortableTy::Adt { .. })) {
            continue;
        }
        let ty = *ground_types.get(row.ty.index()).ok_or_else(|| error("an ADT without a ground type"))?;
        let Ok(PNode::Adt(item, _)) = layout_cx.ground.view().node(ty) else {
            return Err(error("an AIR ADT whose ground type is not an ADT"));
        };
        let adt = adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
        *shape = if adts.lang_adt(blaze_typeck::LangItem::OwnedBox) == Some(item) {
            Some(Shape::Box)
        } else if adts.drop_impl(ty, layout_cx.ground)?.is_some() {
            Some(Shape::Destructor)
        } else {
            match adt.kind {
                AdtKind::Struct => {
                    let variant = adt.variants.first().ok_or_else(|| error("a struct without its variant"))?;
                    let fields = usize::try_from(variant.fields.len).map_err(|_| error("struct field count exceeds usize"))?;
                    Some(Shape::Struct(fields))
                }
                AdtKind::Enum => {
                    let id = layouts.of(ty, layout_cx).map_err(crate::shims::layout_error)?;
                    let start = variants.len();
                    for (index, variant) in adt.variants.iter().enumerate() {
                        let index = u32::try_from(index).map_err(|_| error("enum variant index exceeds u32"))?;
                        let value = layouts.discriminant(id, index)
                            .ok_or_else(|| error("an enum variant without a discriminant"))?;
                        let discriminant = u128::from_ne_bytes(value.to_ne_bytes());
                        let inhabited = layouts.variant(id, index)
                            .map_or(false, |variant| !layouts.get(variant).uninhabited);
                        let fields = usize::try_from(variant.fields.len).map_err(|_| error("enum field count exceeds usize"))?;
                        with alloc = cx { variants.push(Variant { discriminant, fields, inhabited }); }
                    }
                    Some(Shape::Enum(table_range(start, variants.len()).map_err(error)?))
                }
                AdtKind::Union => None,
            }
        };
    }
    let mut flagged = scratch(Vec::new(), cx);
    with alloc = cx { flagged.resize(flow.places.len(), None); }
    obligations.sort_unstable_by_key(|row| row.statement);
    for row in obligations {
        let obligation = LinearObligation {
            statement: row.statement,
            place: row.place,
            kind: row.kind,
        };
        with alloc = cx { analysis.obligations.push(obligation); }
        let error = |what| BuildError::AirDrop { statement: row.statement, what };
        let block = flow.stmt_block.get(row.flow.index()).ok_or_else(|| error("missing drop block"))?;
        let place = view.places.get(row.place.index()).ok_or_else(|| error("missing drop place"))?;
        let step_start = analysis.steps.len();
        let state = if !*inits.reached.get(block.index()).ok_or_else(|| error("missing block reachability"))? {
            State::Uninit
        } else if indirect(view, row.place, coroutine_state).map_err(error)? {
            // An overwrite drops the pointee independently of the pointer's move state.
            State::Init
        } else if let Some(what) = *uncertain.get(place.local.index()).ok_or_else(|| error("missing drop local"))? {
            State::Unsupported(what)
        } else if indexed(view, row.place).map_err(error)? {
            State::Init
        } else {
            let drop = DropAt {
                view,
                flow: &flow,
                inits: &inits,
                stmt: row.flow,
                places,
                children: &children,
                split: &split,
                shapes: &shapes,
                variants: &variants,
                #[cfg(test)]
                planted: adts.planted(),
            };
            with alloc = cx {
                drop.plan_obligation(obligation.statement, obligation.place, obligation.kind, &mut analysis)
            }.map_err(error)?
        };
        let mut flag = |place: PlaceId| {
            let path = places.get(place.index()).ok_or_else(|| error("missing flag path"))?;
            *flagged.get_mut(path.index()).ok_or_else(|| error("missing flag slot"))? = Some(place);
            Ok::<(), BuildError>(())
        };
        match state {
            State::Maybe => flag(row.place)?,
            State::Partial(_) => {
                for step in analysis.steps.get(step_start..).ok_or_else(|| error("invalid drop step range"))? {
                    let field = match step {
                        DropStep::Field(field) | DropStep::BoxFree(field)
                        | DropStep::Untouched { owner: field, .. }
                        | DropStep::Match { field, .. } => field,
                    };
                    if field.flagged {
                        flag(field.place)?;
                    }
                }
            }
            State::Init | State::Uninit | State::Unsupported(_) | State::LinearViolation(_) => {}
        }
        with alloc = cx { analysis.states.push(state); }
    }
    if flagged.iter().any(Option::is_some) {
        let mut ranges = scratch(Vec::new(), cx);
        with alloc = cx { ranges.resize(flow.places.len(), Range::EMPTY); }
        let mut pending = scratch(Vec::new(), cx);
        // A preorder puts a place's own flag first and keeps its subtree contiguous.
        let locals = u32::try_from(view.locals.len()).map_err(|_| error("drop local count exceeds u32"))?;
        let roots = (0..locals).map(|idx| flow.local_place(FlowLocal(idx)));
        for root_place in roots.chain(env_local) {
            with alloc = cx { pending.push((root_place, false)); }
            while let Some((path, exiting)) = pending.pop() {
                let range = ranges.get_mut(path.index()).ok_or_else(|| error("missing drop flag range"))?;
                let cursor = u32::try_from(analysis.flags.len()).map_err(|_| error("drop flag count exceeds u32"))?;
                if exiting {
                    range.end = cursor;
                } else {
                    range.start = cursor;
                    if let Some(place) = *flagged.get(path.index()).ok_or_else(|| error("missing drop flag"))? {
                        with alloc = cx { analysis.flags.push(place); }
                    }
                    with alloc = cx { pending.push((path, true)); }
                    for &(_, child, _) in children_of(&children, path).map_err(error)?.iter().rev() {
                        with alloc = cx { pending.push((child, false)); }
                    }
                }
            }
        }
        for path in places {
            with alloc = cx { analysis.affected.push(*ranges.get(path.index()).ok_or_else(|| error("missing affected range"))?); }
        }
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
) -> Result<&[(FlowPlace, FlowPlace, PlaceId)], &'static str> {
    let start = children.partition_point(|entry| entry.0.0 < parent.0);
    let tail = children.get(start..).ok_or("invalid child path start")?;
    let count = tail.partition_point(|entry| entry.0 == parent);
    tail.get(..count).ok_or("invalid child path range")
}

fn is_coroutine_env_deref(
    view: LoweringView<'_>,
    place: PlaceId,
    coroutine_state: Option<Local>,
) -> Result<bool, &'static str> {
    let Some(state_local) = coroutine_state else { return Ok(false) };
    let row = view.places.get(place.index()).ok_or("missing coroutine place")?;
    let (Some(Proj::Deref), Some(parent)) = (row.projection, row.parent) else {
        return Ok(false);
    };
    let p = view.places.get(parent.index()).ok_or("missing coroutine parent")?;
    Ok(p.parent.is_none() && p.local == state_local)
}

fn indirect(view: LoweringView<'_>, place: PlaceId, coroutine_state: Option<Local>) -> Result<bool, &'static str> {
    has_projection(view, place, |id, proj| {
        Ok(matches!(proj, Proj::Deref) && !is_coroutine_env_deref(view, id, coroutine_state)?)
    })
}

fn indexed(view: LoweringView<'_>, place: PlaceId) -> Result<bool, &'static str> {
    has_projection(view, place, |_, proj| Ok(matches!(proj, Proj::Index(_))))
}

fn has_projection(
    view: LoweringView<'_>,
    mut place: PlaceId,
    matches: impl Fn(PlaceId, Proj) -> Result<bool, &'static str>,
) -> Result<bool, &'static str> {
    loop {
        let row = view.places.get(place.index()).ok_or("missing projected place")?;
        if let Some(proj) = row.projection {
            if matches(place, proj)? {
                return Ok(true);
            }
        }
        let Some(parent) = row.parent else {
            return Ok(false);
        };
        place = parent;
    }
}

struct DropAt<'a, A: Allocator> {
    view: LoweringView<'a>,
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
    fn kind(&self, place: PlaceId, obligation: ObligationKind) -> Result<(DropKind, FlowPlace, bool), &'static str> {
        let path = *self.places.get(place.index()).ok_or("missing drop path")?;
        let ty = self.view.places.get(place.index()).ok_or("missing drop place")?.ty;
        // DropWith takes the entire receiver by value. It must check for
        // moved descendants even when the type also has an ordinary Drop.
        if obligation == ObligationKind::DropGlue
            && matches!(self.shapes.get(ty.index()).ok_or("missing drop shape")?, Some(Shape::Destructor))
        {
            // A custom destructor consumes the whole place. Child projections
            // include assignments and borrows through its fields.
            let block = *self.flow.stmt_block.get(self.stmt.index()).ok_or("missing drop block")?;
            let kind = match self.inits.place_state_at(self.flow, block, self.stmt, path) {
                (false, _) => DropKind::Nothing,
                (true, false) => DropKind::Static,
                (true, true) => DropKind::Flag,
            };
            return Ok((kind, path, true));
        }
        let whole = !*self.split.get(path.index()).ok_or("missing split path")?;
        Ok((moves::drop_kind(self.flow, self.inits, self.stmt, path), path, whole))
    }

    fn plan_obligation(
        &self,
        statement: u32,
        place: PlaceId,
        kind: ObligationKind,
        analysis: &mut DropAnalysis<A>,
    ) -> Result<State, &'static str> using alloc: Alloc<'_> {
        let (drop_kind, path, whole) = self.kind(place, kind)?;
        let fully_consumed = || !self.inits.drop_may_run(self.flow, self.stmt, path);
        match kind {
            ObligationKind::DropGlue | ObligationKind::DropWithAlloc => {
                match drop_kind {
                    DropKind::Static => return Ok(State::Init),
                    DropKind::Nothing if fully_consumed() => return Ok(State::Uninit),
                    DropKind::Flag if whole => return Ok(State::Maybe),
                    DropKind::Nothing | DropKind::Flag | DropKind::Open if kind == ObligationKind::DropWithAlloc => {
                        return Ok(State::Unsupported("DropWith requires a fully initialized receiver after a partial move"));
                    }
                    DropKind::Nothing | DropKind::Flag | DropKind::Open => {}
                }
            }
            ObligationKind::LinearConsume => {
                let definitely_unconsumed = match drop_kind {
                    DropKind::Nothing if fully_consumed() => return Ok(State::Uninit),
                    DropKind::Static => true,
                    DropKind::Flag | DropKind::Open | DropKind::Nothing => false,
                };
                let row = analysis.linear_violations.len();
                analysis.linear_violations.push(LinearViolation {
                    statement,
                    place,
                    definitely_unconsumed,
                });
                return Ok(State::LinearViolation(row));
            }
        }
        let start = analysis.steps.len();
        let variant_start = analysis.variants.len();
        let mut steps = scratch(Vec::new(), alloc);
        let result = match self.collect_open(place, drop_kind, &mut steps, analysis) {
            Ok(()) => Self::save_steps(analysis, &steps),
            Err(what) => Err(what),
        };
        Ok(match result {
            Ok(range) if range.start == range.end => State::Uninit,
            Ok(range) => State::Partial(range),
            Err(what) => {
                analysis.steps.truncate(start);
                analysis.variants.truncate(variant_start);
                State::Unsupported(what)
            }
        })
    }

    fn save_steps(analysis: &mut DropAnalysis<A>, steps: &[DropStep]) -> Result<Range, &'static str> using alloc: Alloc<'_> {
        let start = analysis.steps.len();
        analysis.steps.extend_from_slice(steps);
        table_range(start, analysis.steps.len())
    }

    fn collect(
        &self,
        place: PlaceId,
        steps: &mut Vec<DropStep>,
        analysis: &mut DropAnalysis<A>,
    ) -> Result<(), &'static str> using alloc: Alloc<'_> {
        let (kind, path, whole) = self.kind(place, ObligationKind::DropGlue)?;
        match kind {
            DropKind::Nothing if whole
                || !self.inits.drop_may_run(self.flow, self.stmt, path) => {}
            DropKind::Static => steps.push(DropStep::Field(DropField { place, flagged: false })),
            DropKind::Flag if whole => {
                steps.push(DropStep::Field(DropField { place, flagged: true }));
            }
            DropKind::Nothing | DropKind::Flag | DropKind::Open => self.collect_open(place, kind, steps, analysis)?,
        }
        Ok(())
    }

    fn collect_open(
        &self,
        place: PlaceId,
        kind: DropKind,
        steps: &mut Vec<DropStep>,
        analysis: &mut DropAnalysis<A>,
    ) -> Result<(), &'static str> using alloc: Alloc<'_> {
        let ty = self.view.places.get(place.index()).ok_or("missing open drop place")?.ty;
        let path = *self.places.get(place.index()).ok_or("missing open drop path")?;
        let children = children_of(self.children, path)?;
        let field = DropField { place, flagged: kind == DropKind::Flag };
        match *self.shapes.get(ty.index()).ok_or("missing open drop shape")? {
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
                self.collect(*original, steps, analysis)?;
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
                let variants = self.variants.get(range.range()).ok_or("invalid drop variant range")?;
                let mut arms = scratch(Vec::new(), alloc);
                let mut branch = scratch(Vec::new(), alloc);
                for (index, variant) in (0..range.len()).zip(variants) {
                    if !variant.inhabited || variant.fields == 0 {
                        continue;
                    }
                    let downcast = children.iter().find_map(|&(_, child, original)| {
                        (self.flow.place(child).proj == Some(FlowProj::Downcast(index)))
                            .then_some((child, original))
                    });
                    if let Some((downcast, original)) = downcast {
                        let (variant_kind, _, _) = self.kind(original, ObligationKind::DropGlue)?;
                        if !*self.split.get(downcast.index()).ok_or("missing split variant")? {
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
                                Some(index),
                                variant_kind != DropKind::Nothing,
                                (0..variant.fields).map(|_| None),
                                &mut branch,
                                analysis,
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
            Some(Shape::Struct(_)) | None => {
                self.collect_fields(field, kind != DropKind::Nothing, steps, analysis)?;
            }
        }
        Ok(())
    }

    fn field_index(proj: FlowProj) -> Option<u32> {
        if let FlowProj::Field(index) = proj { Some(index) } else { None }
    }

    fn collect_fields(
        &self,
        owner: DropField,
        initialized: bool,
        steps: &mut Vec<DropStep>,
        analysis: &mut DropAnalysis<A>,
    ) -> Result<(), &'static str> using alloc: Alloc<'_> {
        let ty = self.view.places.get(owner.place.index()).ok_or("missing drop owner")?.ty;
        let incomplete = "partial drop requires a complete field tree without a custom destructor";
        let portable = self.view.tys.get(ty);
        if let Some(PortableTy::Tuple(types) | PortableTy::Record { fields: types, .. }) = portable {
            let Some(types) = self.view.tys.list(types) else {
                return Err("partial drop tuple field types");
            };
            self.collect_children(owner, None, initialized, types.map(Some), steps, analysis, Self::field_index)
        } else if let Some(PortableTy::Closure { .. }) = portable {
            // Closures have a single field, their capture tuple.
            self.collect_children(owner, None, initialized, core::iter::once(None), steps, analysis, Self::field_index)
        } else if let Some(PortableTy::Adt { .. }) = portable {
            let Some(Shape::Struct(count)) = self.shapes.get(ty.index()).copied().flatten() else { return Err(incomplete) };
            self.collect_children(owner, None, initialized, (0..count).map(|_| None), steps, analysis, Self::field_index)
        } else if let Some(PortableTy::Array(elem, count)) = portable {
            let count = usize::try_from(count).map_err(|_| "partial array drop length")?;
            let types = (0..count).map(|_| Some(elem));
            self.collect_children(owner, None, initialized, types, steps, analysis, |proj| {
                if let FlowProj::ConstantIndex { offset, from_end: false, .. } = proj {
                    Some(offset)
                } else {
                    None
                }
            })
        } else {
            Err(incomplete)
        }
    }

    fn collect_children(
        &self,
        owner: DropField,
        variant: Option<u32>,
        initialized: bool,
        types: impl ExactSizeIterator<Item = Option<AirTy>>,
        steps: &mut Vec<DropStep>,
        analysis: &mut DropAnalysis<A>,
        index: impl Fn(FlowProj) -> Option<u32>,
    ) -> Result<(), &'static str> using alloc: Alloc<'_> {
        let path = *self.places.get(owner.place.index()).ok_or("missing owner drop path")?;
        let children = children_of(self.children, path)?;
        let mut fields = scratch(Vec::new(), alloc);
        u32::try_from(types.len()).map_err(|_| "partial drop field count exceeds u32")?;
        fields.try_reserve_exact(types.len()).map_err(|cause| match cause {
            AllocFailure::CapacityOverflow { .. } => "partial drop field table exceeds allocation size limit",
            AllocFailure::Refused { .. } => "allocator refused partial drop field table",
        })?;
        fields.resize(types.len(), None);
        for &(_, child, original) in children {
            if let Some(field) = self.flow.place(child).proj.and_then(&index) {
                let field = usize::try_from(field).map_err(|_| "partial drop field index exceeds usize")?;
                if let Some(slot) = fields.get_mut(field) {
                    *slot = Some(original);
                }
            }
        }
        for (index, (field, ty)) in fields.iter().copied().zip(types).enumerate() {
            if let Some(place) = field {
                let field_ty = self.view.places.get(place.index()).ok_or("missing drop field")?.ty;
                if matches!(ty, Some(ty) if field_ty != ty) {
                    return Err("partial drop field type differs from its parent layout");
                }
                self.collect(place, steps, analysis)?;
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

struct ObligationRow {
    statement: u32,
    flow: FlowStmt,
    place: PlaceId,
    kind: ObligationKind,
}

struct Projection<'a, 's, A: Allocator + Copy> {
    view: LoweringView<'a>,
    entry: FlowBlock,
    builder: FlowBuilder<A>,
    places: Guarded<'s, Vec<FlowPlace>>,
    uncertain: Guarded<'s, Vec<Option<&'static str>>>,
    ambiguous: Guarded<'s, Vec<bool>>,
    changed: Guarded<'s, Vec<bool>>,
    obligations: Guarded<'s, Vec<ObligationRow>>,
    scratch: FlowPlace,
    env_local: Option<FlowPlace>,
    coroutine_state: Option<Local>,
    operands: Guarded<'s, Vec<FlowOperand>>,
    targets: Guarded<'s, Vec<FlowBlock>>,
}

impl<'a, 's, A: Allocator + Copy> Projection<'a, 's, A> {
    fn new(view: LoweringView<'a>, coroutine_state: Option<Local>, alloc: A, cx: Alloc<'s>) -> Result<Self, BuildError> {
        // Points double statement IDs. Each source row adds at most five rows.
        let error = |what| BuildError::AirDrop { statement: 0, what };
        let limit = usize::try_from(u32::MAX / 10).map_err(|_| error("move analysis limit exceeds usize"))?;
        if view.locals.len() >= limit
            || view.places.len() >= limit
            || view.stmt_len() >= limit
            || view.operands.len() >= limit
            || view.cases.len() >= limit
            || view.blocks.len() >= limit
        {
            return Err(BuildError::AirDrop {
                statement: 0,
                what: "AIR columns exceed move analysis bounds",
            });
        }
        let args = view.locals.get(1..).ok_or_else(|| error("missing return local"))?.iter()
            .take_while(|decl| matches!(decl.kind, LocalKind::Param(_)))
            .count();
        let args = u32::try_from(args).map_err(|_| error("argument count exceeds u32"))?;
        let locals = u32::try_from(view.locals.len()).map_err(|_| error("local count exceeds u32"))?;
        let extra = u32::from(coroutine_state.is_some());
        let env_index = locals.checked_add(1).ok_or_else(|| error("scratch local exceeds u32"))?;
        let count = env_index.checked_add(extra).ok_or_else(|| error("environment local exceeds u32"))?;
        let mut builder = FlowBuilder::new_in(count, args, alloc);
        let scratch = builder.local(locals);
        let env_local = coroutine_state.map(|_| builder.local(env_index));
        for (index, decl) in view.locals.iter().enumerate() {
            if matches!(view.tys.get(decl.ty), Some(PortableTy::OutRef(_))) {
                let index = u32::try_from(index).map_err(|_| error("out parameter exceeds u32"))?;
                builder.mark_out_param(FlowLocal(index));
            }
        }
        for _ in view.blocks {
            builder.block();
        }
        let mut places = guard(Vec::<FlowPlace>::new(), cx);
        let mut ambiguous = guard(Vec::<bool>::new(), cx);
        for (place_idx, row) in view.places.iter().enumerate() {
            let pid = PlaceId(u32::try_from(place_idx).map_err(|_| error("place index exceeds u32"))?);
            let is_env = is_coroutine_env_deref(view, pid, coroutine_state).map_err(error)?;
            let (place, aliases) = if let Some(env_place) = env_local.filter(|_| is_env) {
                (env_place, false)
            } else {
                match (row.parent, row.projection) {
                    (Some(parent), Some(proj)) => {
                        let at = *places.0.get(parent.index()).ok_or_else(|| error("missing parent path"))?;
                        let ty = view.places.get(parent.index()).ok_or_else(|| error("missing parent place"))?.ty;
                        let aliases = match proj {
                            Proj::Index(_) | Proj::Fields(_) | Proj::Subslice { .. } => true,
                            Proj::ConstIndex { offset, from_end, .. } => array_index(
                                view.tys.get(ty),
                                offset,
                                from_end,
                            )
                            .is_none(),
                            Proj::Field(_) | Proj::Deref | Proj::DerefBox | Proj::Downcast(_) => false,
                        };
                        let projected = match proj {
                            Proj::Field(index) => builder.project(at, FlowProj::Field(index)),
                            Proj::Fields(mask) => builder.project_fields(at, mask),
                            Proj::Deref => builder.project(at, FlowProj::Deref),
                            Proj::DerefBox => builder.project(at, FlowProj::DerefBox),
                            Proj::Index(_) => builder.project(at, FlowProj::Index),
                            Proj::ConstIndex { offset, min_length, from_end } => {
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
                        let parent_aliases = *ambiguous.0.get(parent.index()).ok_or_else(|| error("missing parent alias state"))?;
                        (projected, aliases || parent_aliases)
                    }
                    (None, None) => (builder.local(row.local.0), false),
                    (Some(_), None) | (None, Some(_)) => {
                        return Err(BuildError::AirDrop {
                            statement: 0,
                            what: "invalid place during move analysis",
                        });
                    }
                }
            };
            with alloc = cx { places.0.push(place); }
            with alloc = cx { ambiguous.0.push(aliases); }
        }
        let mut uncertain = guard(Vec::new(), cx);
        with alloc = cx { uncertain.0.resize(view.locals.len(), None); }
        let mut changed = guard(Vec::new(), cx);
        with alloc = cx { changed.0.resize(view.places.len(), false); }
        Ok(Self {
            view,
            entry: FlowBlock(0),
            builder,
            places,
            uncertain,
            ambiguous,
            changed,
            obligations: guard(Vec::new(), cx),
            scratch,
            env_local,
            coroutine_state,
            operands: guard(Vec::new(), cx),
            targets: guard(Vec::new(), cx),
        })
    }

    fn place(&self, place: PlaceId) -> Result<FlowPlace, &'static str> {
        self.places.0.get(place.index()).copied().ok_or("missing projected move path")
    }

    fn mark_uncertain(&mut self, place: PlaceId, what: &'static str) -> Result<(), &'static str> {
        if !indirect(self.view, place, self.coroutine_state)? {
            let local = self.view.places.get(place.index()).ok_or("missing uncertain place")?.local;
            *self.uncertain.0.get_mut(local.index()).ok_or("missing uncertain local")? = Some(what);
        }
        Ok(())
    }

    fn write(&mut self, place: PlaceId) -> Result<FlowPlace, &'static str> {
        // Pointee writes and dynamic-index replacements preserve the owner's move state.
        if indexed(self.view, place)? {
            return Ok(self.scratch);
        }
        self.invalidate(place, "drop after writing through an overlapping projection")
    }

    fn invalidate(&mut self, place: PlaceId, what: &'static str) -> Result<FlowPlace, &'static str> {
        if indirect(self.view, place, self.coroutine_state)? {
            return Ok(self.scratch);
        }
        *self.changed.0.get_mut(place.index()).ok_or("missing changed place")? = true;
        if *self.ambiguous.0.get(place.index()).ok_or("missing alias state")? {
            self.mark_uncertain(place, what)?;
        }
        self.place(place)
    }

    fn operand(&mut self, operand: Operand) -> Result<FlowOperand, &'static str> {
        Ok(match operand {
            Operand::Copy(place) => FlowOperand::Copy(self.place(place)?),
            // Reading a moved pointee leaves the pointer and its owner initialized.
            Operand::Move(place) if indirect(self.view, place, self.coroutine_state)? => FlowOperand::Copy(self.place(place)?),
            Operand::Move(place) => {
                FlowOperand::Move(self.invalidate(place, "drop after moving through an overlapping projection")?)
            }
            Operand::Const(_) => FlowOperand::Const,
        })
    }

    fn push_operand(&mut self, operand: Operand) -> Result<(), &'static str> {
        let operand = self.operand(operand)?;
        with alloc = self.operands.1 { self.operands.0.push(operand); }
        Ok(())
    }

    fn gather(&mut self, range: Range) -> Result<(), &'static str> {
        for &operand in self.view.operands.get(range.range()).ok_or("invalid operand range")? {
            self.push_operand(operand)?;
        }
        Ok(())
    }

    fn value(&mut self, value: Value) -> Result<(), &'static str> {
        match value {
            Value::Use(operand)
            | Value::Unary { operand, .. }
            | Value::Cast { operand, .. }
            | Value::Repeat { operand, .. } => self.push_operand(operand)?,
            Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                self.push_operand(lhs)?;
                self.push_operand(rhs)?;
            }
            Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                self.gather(operands)?;
            }
            Value::RawAddress { .. }
            | Value::Len(_)
            | Value::Discriminant(_)
            | Value::SizeOf(_)
            | Value::AlignOf(_)
            | Value::ThreadLocalAddr(_)
            | Value::OffsetOf { .. } => {}
        }
        Ok(())
    }

    fn callee(&mut self, callee: CalleeId) -> Result<(), &'static str> {
        match *self.view.callees.get(callee.index()).ok_or("missing callee")? {
            Callee::Value(operand) | Callee::WitnessMethod { witness: operand, .. } => {
                self.push_operand(operand)?;
            }
            Callee::FnItem { .. } | Callee::Method { .. } | Callee::Intrinsic { .. } => {}
        }
        Ok(())
    }

    fn abort(&mut self, span: FlowSpan) {
        self.builder.stmt(FlowStmtKind::Unreachable, span);
    }

    fn target(&self, block: Block) -> FlowBlock {
        if block.0 == 0 { self.entry } else { FlowBlock(block.0) }
    }

    fn finish_edge(&mut self, next: Option<Block>, unwind: Unwind, span: FlowSpan) {
        match (next, unwind) {
            (Some(next), Unwind::Cleanup(cleanup)) => {
                self.builder.switch(self.scratch, &[self.target(next), self.target(cleanup)], span);
            }
            (Some(next), Unwind::Continue | Unwind::Unreachable | Unwind::Terminate)
            | (None, Unwind::Cleanup(next)) => {
                self.builder.goto(self.target(next), span);
            }
            (None, Unwind::Continue | Unwind::Unreachable | Unwind::Terminate) => self.abort(span),
        }
    }

    fn call(&mut self, dest: Option<PlaceId>, next: Option<Block>, unwind: Unwind, span: FlowSpan) -> Result<(), &'static str> {
        if let (Some(next), Unwind::Cleanup(cleanup)) = (next, unwind) {
            self.builder.call(&self.operands.0, self.scratch, span);
            if let Some(dest) = dest {
                let normal = self.builder.block();
                self.builder.switch(self.scratch, &[normal, self.target(cleanup)], span);
                self.builder.start(normal);
                let output = self.write(dest)?;
                self.builder.assign(output, FlowOperand::Const, span);
                self.builder.goto(self.target(next), span);
                return Ok(());
            }
        } else {
            let output = match (dest, next) {
                (Some(place), Some(_)) => self.write(place)?,
                (None, _) | (Some(_), None) => self.scratch,
            };
            self.builder.call(&self.operands.0, output, span);
        }
        self.finish_edge(next, unwind, span);
        Ok(())
    }

    fn run(
        mut self, linear_locals: &[Local], unresumed: Option<Block>,
        mut layout: impl FnMut(AirTy) -> Result<NeedsDrop, BuildError>,
    ) -> Result<Self, BuildError> {
        for (block, row) in self.view.blocks.iter().enumerate() {
            let block = u32::try_from(block).map_err(|_| BuildError::AirDrop {
                statement: 0, what: "block index exceeds u32",
            })?;
            self.builder.start(FlowBlock(block));
            if let (0, Some(env_place)) = (block, self.env_local) {
                self.builder.assign(env_place, FlowOperand::Const, FlowSpan::default());
                if let Some(cancel) = unresumed {
                    // The external dispatcher can cancel before the first
                    // poll. Give its entire cleanup chain the initialized
                    // capture prefix. Backedges bypass this dispatcher.
                    self.entry = self.builder.block();
                    let span = FlowSpan::default();
                    self.builder.assign(self.scratch, FlowOperand::Const, span);
                    self.builder.switch(self.scratch, &[self.entry, self.target(cancel)], span);
                    self.builder.start(self.entry);
                }
            }
            for statement in row.stmts.range() {
                let row = self.view.statement_at(statement);
                let span = FlowSpan { lo: row.span.lo, hi: row.span.hi };
                let statement = u32::try_from(statement).map_err(|_| BuildError::AirDrop {
                    statement: 0, what: "statement index exceeds u32",
                })?;
                let needs = if let Some(place) = bump_drop_candidate(row.kind) {
                    let place = self.view.places.get(place.index()).ok_or(BuildError::AirDrop {
                        statement, what: "missing bump drop place",
                    })?;
                    layout(place.ty)?
                } else {
                    NeedsDrop::MaybePoly
                };
                self.emit(statement, row.kind, span, linear_locals, needs)
                    .map_err(|what| BuildError::AirDrop { statement, what })?;
            }
        }
        Ok(self)
    }

    fn emit(
        &mut self,
        statement: u32,
        kind: StmtKind,
        span: FlowSpan,
        linear_locals: &[Local],
        needs: NeedsDrop,
    ) -> Result<(), &'static str> {
        self.operands.0.clear();
        match kind {
            StmtKind::Assign { dest, value: Value::Use(operand) } => {
                let operand = self.operand(operand)?;
                let dest = self.write(dest)?;
                self.builder.assign(dest, operand, span);
            }
            StmtKind::Assign { dest, value } => {
                self.value(value)?;
                let dest = self.write(dest)?;
                self.builder.aggregate(dest, &self.operands.0, span);
            }
            StmtKind::BorrowPlace { dest, place, kind, .. } => {
                let dest = self.write(dest)?;
                if matches!(kind, BorrowKind::Out) {
                    self.mark_uncertain(
                        place,
                        "drop after an out borrow without edge-specific initialization",
                    )?;
                }
                let place = self.place(place)?;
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
                let operand = self.operand(operand)?;
                let dest = self.write(dest)?;
                self.builder.assign(dest, operand, span);
            }
            StmtKind::StorePlace { place, value } => {
                let value = self.operand(value)?;
                let dest = self.write(place)?;
                self.builder.assign(dest, value, span);
            }
            StmtKind::DropPlace { place, next, unwind }
            | StmtKind::DropWith { place, next, unwind, .. } => {
                let owner = self.view.places.get(place.index()).ok_or("missing linear place")?;
                // Check the binding even when a bump drop will be elided.
                let obligation = if let StmtKind::DropWith { ctx, .. } = kind {
                    if owner.parent.is_none()
                        && let Some(decl) = self.view.locals.get(owner.local.index())
                        && let Some(expected) = decl.drop_context
                        && expected.binding != ctx
                    {
                        return Err("DropWith context local disagrees with local originating drop context");
                    }
                    ObligationKind::DropWithAlloc
                } else if owner.parent.is_none() && linear_locals.contains(&owner.local) {
                    ObligationKind::LinearConsume
                } else {
                    ObligationKind::DropGlue
                };
                let drop = self.write(place)?;
                let flow = self.builder.stmt(FlowStmtKind::Drop(drop), span);
                // The ownership transfer still happens, but no call can
                // unwind or require a conditional initialization flag.
                if elides_bump_drop(kind, needs) {
                    self.builder.goto(self.target(next), span);
                    return Ok(());
                }
                with alloc = self.obligations.1 {
                    self.obligations.0.push(ObligationRow { statement, flow, place, kind: obligation });
                }
                self.finish_edge(Some(next), unwind, span);
            }
            StmtKind::StorageLive(local) => {
                self.builder.stmt(FlowStmtKind::StorageLive(FlowLocal(local.0)), span);
            }
            StmtKind::StorageDead(local) => {
                self.builder.stmt(FlowStmtKind::StorageDead(FlowLocal(local.0)), span);
            }
            StmtKind::CallPoly { callee, witness_args, using_args, args, dest, next, unwind } => {
                self.callee(callee)?;
                self.gather(witness_args)?;
                self.gather(using_args)?;
                self.gather(args)?;
                self.call(dest, next, unwind, span)?;
            }
            StmtKind::Intrinsic { callee, args, dest, next, unwind } => {
                self.callee(callee)?;
                self.gather(args)?;
                self.call(dest, next, unwind, span)?;
            }
            StmtKind::MakeClosure { dest, captures, .. } => {
                self.gather(captures)?;
                let dest = self.write(dest)?;
                self.builder.aggregate(dest, &self.operands.0, span);
            }
            StmtKind::Suspend { kind, resume, drop } => {
                let drop = self.target(drop);
                if let SuspendKind::Do { operand, dest } = kind {
                    let operand = self.operand(operand)?;
                    self.builder.assign(self.scratch, operand, span);
                    let resumed = self.builder.block();
                    self.builder.suspend(resumed, drop);
                    self.builder.start(resumed);
                    let dest = self.write(dest)?;
                    self.builder.assign(dest, FlowOperand::Const, span);
                    self.builder.goto(self.target(resume), span);
                } else {
                    self.builder.suspend(self.target(resume), drop);
                }
            }
            StmtKind::SwitchInt { on, cases, otherwise } => {
                let operand = self.operand(on)?;
                self.builder.assign(self.scratch, operand, span);
                self.targets.0.clear();
                with alloc = self.targets.1 { self.targets.0.push(self.target(otherwise)); }
                for case in self.view.cases.get(cases.range()).ok_or("invalid switch case range")? {
                    with alloc = self.targets.1 { self.targets.0.push(self.target(case.target)); }
                }
                self.builder.switch(self.scratch, &self.targets.0, span);
            }
            StmtKind::Goto(next) => {
                self.builder.goto(self.target(next), span);
            }
            StmtKind::Assert { cond, msg, next, unwind, .. } => {
                let cond = self.operand(cond)?;
                self.builder.assign(self.scratch, cond, span);
                if let Unwind::Cleanup(cleanup) = unwind {
                    let fail = self.builder.block();
                    self.builder.switch(self.scratch, &[self.target(next), fail], span);
                    self.builder.start(fail);
                    self.gather(msg)?;
                    self.builder.aggregate(self.scratch, &self.operands.0, span);
                    self.builder.goto(self.target(cleanup), span);
                } else {
                    self.builder.goto(self.target(next), span);
                }
            }
            StmtKind::RefineCheck { cond, next, unwind } => {
                let cond = self.operand(cond)?;
                self.builder.assign(self.scratch, cond, span);
                self.finish_edge(Some(next), unwind, span);
            }
            StmtKind::SetDiscriminant { place, .. } => {
                self.mark_uncertain(
                    place,
                    "drop after changing a discriminant independently of its payload",
                )?;
            }
            StmtKind::Deinit(place) => {
                let place = self.invalidate(place, "drop after deinitializing an overlapping projection")?;
                self.builder.stmt(FlowStmtKind::Drop(place), span);
            }
            StmtKind::Assume(operand) => {
                let operand = self.operand(operand)?;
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
                self.gather(operands)?;
                self.builder.call(&self.operands.0, self.scratch, span);
                if let Some(next) = next {
                    if let Unwind::Cleanup(cleanup) = unwind {
                        let normal = self.builder.block();
                        self.builder.switch(self.scratch, &[normal, self.target(cleanup)], span);
                        self.builder.start(normal);
                    }
                    let outputs = self.view.asm_outputs.get(outputs.range()).ok_or("invalid assembly output range")?;
                    for &place in outputs.iter().flatten() {
                        let place = self.write(place)?;
                        self.builder.assign(place, FlowOperand::Const, span);
                    }
                    self.builder.goto(self.target(next), span);
                } else {
                    self.finish_edge(None, unwind, span);
                }
            }
            StmtKind::Defer(_) => {
                return Err("statement has no move analysis projection");
            }
            StmtKind::FakeRead(_) | StmtKind::TwoPhaseActivate(_) | StmtKind::Nop => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use alloc::alloc::Global;

    use blaze_typeck::typed_body::{
        AirBodyBuilder, AirTy, Block, BlockDecl, BlockKind, DropContext, Local, LocalDecl, LocalKind,
        Operand, Place, PlaceId, PortableTy, PortableTys, Proj, Range, Span, Statement, StmtKind,
        SwitchCase, Unwind,
    };
    use blaze_own::{Alloc, DropWith, LinearGuard};
    use blaze_typeck::{Adt, IntTy, ItemKey, PNode, PTy, PortableTys as GroundTys};

    use super::{LinearObligation, LinearViolation, ObligationKind, analyze_with_coroutine, live_unresolved_drop};
    use crate::instance::PtyMap;
    use crate::layout::{LayoutCx, LayoutFacts, Layouts, Missing, ReprAttrs, ValidRange};
    use crate::lower_lir::{DropState, StageBError};
    use crate::{Adts, BuildError, OverflowChecks, UbChecks};

    // The primitive AIR fixture has no ADT layout queries.
    struct TestAdts;

    impl Adts for TestAdts {
        fn adt(&self, _: ItemKey) -> Option<Adt<'_>> {
            None
        }

        fn facts(&self) -> &dyn LayoutFacts {
            self
        }

        fn overflow_checks(&self) -> OverflowChecks {
            OverflowChecks::Off
        }

        fn ub_checks(&self) -> UbChecks {
            UbChecks::Off
        }

        fn drop_impl(
            &self,
            _: PTy,
            _: &mut GroundTys<'_>,
        ) -> Result<Option<ItemKey>, BuildError> {
            Ok(None)
        }
    }

    impl LayoutFacts for TestAdts {
        fn adt(&self, _: ItemKey) -> Option<Adt<'_>> {
            None
        }

        fn repr(&self, item: ItemKey) -> Result<ReprAttrs, Missing> {
            Err(Missing { item })
        }

        fn discriminant(&self, item: ItemKey, _: u32) -> Result<Option<i128>, Missing> {
            Err(Missing { item })
        }

        fn valid_range(&self, item: ItemKey) -> Result<ValidRange, Missing> {
            Err(Missing { item })
        }
    }

    fn add_local(body: &mut AirBodyBuilder, ty: AirTy, kind: LocalKind) -> PlaceId
    using alloc: Alloc<'_> {
        let Ok(local_index) = u32::try_from(body.locals.len()) else { panic!("local index exceeds u32") };
        let local = Local(local_index);
        body.locals.push(LocalDecl {
            ty, kind, mutable: true, drop_context: None, region_alloc: false,
        });
        let Ok(place_index) = u32::try_from(body.places.len()) else { panic!("place index exceeds u32") };
        let place = PlaceId(place_index);
        body.places.push(Place { local, parent: None, projection: None, ty });
        place
    }

    fn add_block(body: &mut AirBodyBuilder, statements: &[StmtKind]) -> u32
    using alloc: Alloc<'_> {
        let Ok(start) = u32::try_from(body.statements.len()) else { panic!("block start exceeds u32") };
        for &kind in statements {
            body.statements.push(Statement { kind, span: Span::default() });
        }
        let Ok(end) = u32::try_from(body.statements.len()) else { panic!("block end exceeds u32") };
        body.blocks.push(BlockDecl {
            stmts: Range { start, end },
            kind: BlockKind::Normal,
        });
        start
    }

    fn check_obligations(
        move_on_branch: [bool; 2],
        drop_state: DropState<'static>,
        violation: Option<(bool, &'static str)>,
    ) {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, int, LocalKind::Return);
            let glue = add_local(&mut body, int, LocalKind::Param(0));
            let contextual = add_local(&mut body, int, LocalKind::Param(1));
            let linear = add_local(&mut body, int, LocalKind::Param(2));
            let selector = add_local(&mut body, int, LocalKind::Param(3));
            let Ok(ctx_index) = u32::try_from(body.locals.len()) else { panic!("context index exceeds u32") };
            let ctx = Local(ctx_index);
            add_local(&mut body, int, LocalKind::Param(4));
            let sink = add_local(&mut body, int, LocalKind::Temp(0));
            let linear_local = body.places[linear.index()].local;

            body.cases.push(SwitchCase { value: 0, target: Block(1) });
            let entry = add_block(&mut body, &[StmtKind::SwitchInt {
                on: Operand::Copy(selector),
                cases: Range { start: 0, end: 1 },
                otherwise: Block(2),
            }]);
            for moved in move_on_branch {
                let join = StmtKind::Goto(Block(3));
                if moved {
                    add_block(&mut body, &[
                        StmtKind::MovePlace { dest: sink, place: glue },
                        StmtKind::MovePlace { dest: sink, place: contextual },
                        StmtKind::MovePlace { dest: sink, place: linear },
                        join,
                    ]);
                } else {
                    add_block(&mut body, &[join]);
                }
            }
            let glue_stmt = add_block(&mut body, &[StmtKind::DropPlace {
                place: glue, next: Block(4), unwind: Unwind::Continue,
            }]);
            let contextual_stmt = add_block(&mut body, &[StmtKind::DropWith {
                place: contextual, ctx, is_bump_alloc: false, needs_drop: true,
                next: Block(5), unwind: Unwind::Continue,
            }]);
            let linear_stmt = add_block(&mut body, &[StmtKind::DropPlace {
                place: linear, next: Block(6), unwind: Unwind::Continue,
            }]);
            add_block(&mut body, &[
                StmtKind::LoadPlace { dest: ret, place: selector },
                StmtKind::Return,
            ]);

            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let body = match body.verify() {
                Ok(body) => body,
                Err(err) => panic!("drop fixture verification failed: {err:?}"),
            };
            // The same DropPlace models a pending allocator diagnostic.
            // A conditional move still needs a context on the other branch.
            let missing = match live_unresolved_drop(body.as_lowering().view(), core::iter::once(glue), None, Global) {
                Ok(place) => place,
                Err(error) => panic!("allocator move analysis failed: {error:?}"),
            };
            assert_eq!(missing, (drop_state != DropState::Uninit).then_some(glue));
            let adts = TestAdts;
            let mut ground = GroundTys::new_in(alloc);
            let int = match ground.intern(PNode::Int(IntTy::I32)) {
                Ok(int) => int,
                Err(err) => panic!("failed to intern i32: {err:?}"),
            };
            let mut layout_cx = LayoutCx { ground: &mut ground, facts: &adts, scratch: alloc };
            let analysis = match analyze_with_coroutine(
                body.as_lowering(), &[int], &mut Layouts::new_in(Global), &mut layout_cx, &adts,
                &[linear_local], None, None, &mut PtyMap::new_in(Global), Global,
            ) {
                Ok(analysis) => analysis,
                Err(err) => panic!("drop analysis failed: {err:?}"),
            };

            let obligations = [
                LinearObligation { statement: glue_stmt, place: glue, kind: ObligationKind::DropGlue },
                LinearObligation {
                    statement: contextual_stmt, place: contextual, kind: ObligationKind::DropWithAlloc,
                },
                LinearObligation {
                    statement: linear_stmt, place: linear, kind: ObligationKind::LinearConsume,
                },
            ];
            assert_eq!(analysis.obligations(), &obligations);
            for row in obligations {
                assert_eq!(analysis.obligation_kind(row.statement), Some(row.kind));
            }
            assert_eq!(analysis.obligation_kind(entry), None);
            for statement in [glue_stmt, contextual_stmt] {
                match analysis.state(statement) {
                    Ok(state) => assert_eq!(state, drop_state),
                    Err(err) => panic!("drop state at {statement}: {err:?}"),
                }
            }
            if drop_state == DropState::Maybe {
                let flags = analysis.flags();
                assert_eq!(flags.places, &[glue, contextual]);
                assert_eq!(flags.affected[glue.index()].range(), 0..1);
                assert_eq!(flags.affected[contextual.index()].range(), 1..2);
                assert!(flags.affected[linear.index()].is_empty());
            } else {
                assert!(analysis.flags().places.is_empty());
            }
            if let Some((definitely_unconsumed, expected)) = violation {
                assert_eq!(analysis.linear_violations(), &[LinearViolation {
                    statement: linear_stmt, place: linear, definitely_unconsumed,
                }]);
                match analysis.state(linear_stmt) {
                    Err(StageBError::Unsupported { statement, operation }) => {
                        assert_eq!(statement, linear_stmt);
                        assert_eq!(operation, expected);
                    }
                    Err(error) => panic!("unexpected linear obligation error: {error:?}"),
                    Ok(state) => panic!("expected linear obligation error, got {state:?}"),
                }
            } else {
                assert!(analysis.linear_violations().is_empty());
                match analysis.state(linear_stmt) {
                    Ok(state) => assert_eq!(state, DropState::Uninit),
                    Err(err) => panic!("linear drop state failed: {err:?}"),
                }
            }
        }
    }

    #[test]
    fn contextual_drop_rejects_a_different_binding_before_elision() -> Result<(), BuildError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let adts = TestAdts;
            let mut ground = GroundTys::new_in(alloc);
            let i32_ty = ground.intern(PNode::Int(IntTy::I32)).map_err(BuildError::Erasure)?;
            for is_bump_alloc in [false, true] {
                let mut types = PortableTys::new();
                let int = types.push(PortableTy::I32);
                let mut body = AirBodyBuilder::new(types);
                let ret = add_local(&mut body, int, LocalKind::Return);
                let context = add_local(&mut body, int, LocalKind::Param(0));
                add_local(&mut body, int, LocalKind::Param(1));
                let owner = add_local(&mut body, int, LocalKind::Param(2));
                let Some(decl) = body.locals.last_mut() else { panic!("missing fixture owner") };
                decl.drop_context = Some(DropContext { binding: Local(1), slot: 1 });
                add_block(&mut body, &[StmtKind::DropWith {
                    place: owner, ctx: Local(2), is_bump_alloc, needs_drop: false,
                    next: Block(1), unwind: Unwind::Continue,
                }]);
                add_block(&mut body, &[
                    StmtKind::LoadPlace { dest: ret, place: context },
                    StmtKind::Return,
                ]);
                let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
                let body = body.verify().map_err(BuildError::AirBody)?;
                let mut layout_cx = LayoutCx { ground: &mut ground, facts: &adts, scratch: alloc };
                let result = analyze_with_coroutine(
                    body.as_lowering(), &[i32_ty], &mut Layouts::new_in(Global), &mut layout_cx,
                    &adts, &[], None, None, &mut PtyMap::new_in(Global), Global,
                );
                assert!(matches!(result, Err(BuildError::AirDrop {
                    statement: 0,
                    what: "DropWith context local disagrees with local originating drop context",
                })));
            }
        }
        Ok(())
    }

    #[test]
    fn unresumed_cancellation_reaches_every_contextual_drop() -> Result<(), BuildError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, int, LocalKind::Return);
            let context = add_local(&mut body, int, LocalKind::Param(0));
            let first = add_local(&mut body, int, LocalKind::Param(1));
            let second = add_local(&mut body, int, LocalKind::Param(2));
            add_block(&mut body, &[
                StmtKind::LoadPlace { dest: ret, place: context },
                StmtKind::Return,
            ]);
            for (place, next) in [(first, Block(2)), (second, Block(3))] {
                add_block(&mut body, &[StmtKind::DropWith {
                    place, ctx: Local(1), is_bump_alloc: false, needs_drop: true,
                    next, unwind: Unwind::Terminate,
                }]);
            }
            add_block(&mut body, &[StmtKind::Cancelled]);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(body) = body.verify() else { panic!("invalid cancellation fixture") };
            let adts = TestAdts;
            let mut ground = GroundTys::new_in(alloc);
            let int = ground.intern(PNode::Int(IntTy::I32)).map_err(BuildError::Erasure)?;
            let mut layout_cx = LayoutCx { ground: &mut ground, facts: &adts, scratch: alloc };
            for (entry, expected) in [(None, DropState::Uninit), (Some((Local(1), Block(1))), DropState::Init)] {
                let analysis = analyze_with_coroutine(
                    body.as_lowering(), &[int], &mut Layouts::new_in(Global), &mut layout_cx,
                    &adts, &[], entry, None, &mut PtyMap::new_in(Global), Global,
                )?;
                for statement in [2, 3] {
                    assert_eq!(analysis.state(statement).map_err(BuildError::AirStageB)?, expected);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn contextual_receiver_requires_all_fields() -> Result<(), BuildError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let adts = TestAdts;
            let mut ground = GroundTys::new_in(alloc);
            let i32_ty = ground.intern(PNode::Int(IntTy::I32)).map_err(BuildError::Erasure)?;
            let elems = ground.intern_list(&[i32_ty, i32_ty]).map_err(BuildError::Erasure)?;
            let pair_ty = ground.intern(PNode::Tuple(elems)).map_err(BuildError::Erasure)?;
            for moved in [false, true] {
                let mut types = PortableTys::new();
                let int = types.push(PortableTy::I32);
                let fields = types.push_list(&[int, int]);
                let pair = types.push(PortableTy::Tuple(fields));
                let mut body = AirBodyBuilder::new(types);
                let ret = add_local(&mut body, int, LocalKind::Return);
                let owner = add_local(&mut body, pair, LocalKind::Param(0));
                add_local(&mut body, int, LocalKind::Param(1));
                let Ok(index) = u32::try_from(body.places.len()) else { panic!("field index exceeds u32") };
                let field = PlaceId(index);
                body.places.push(Place {
                    local: Local(1), parent: Some(owner), projection: Some(Proj::Field(0)), ty: int,
                });
                let read = if moved {
                    StmtKind::MovePlace { dest: ret, place: field }
                } else {
                    StmtKind::LoadPlace { dest: ret, place: field }
                };
                add_block(&mut body, &[read, StmtKind::DropWith {
                    place: owner, ctx: Local(2), is_bump_alloc: false, needs_drop: true,
                    next: Block(1), unwind: Unwind::Continue,
                }]);
                add_block(&mut body, &[StmtKind::Return]);
                let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
                let Ok(body) = body.verify() else { panic!("invalid contextual receiver fixture") };
                let mut layout_cx = LayoutCx { ground: &mut ground, facts: &adts, scratch: alloc };
                let analysis = analyze_with_coroutine(
                    body.as_lowering(), &[i32_ty, pair_ty], &mut Layouts::new_in(Global), &mut layout_cx,
                    &adts, &[], None, None, &mut PtyMap::new_in(Global), Global,
                )?;
                if moved {
                    assert!(matches!(analysis.state(1), Err(StageBError::Unsupported {
                        statement: 1, operation: "DropWith requires a fully initialized receiver after a partial move",
                    })));
                } else {
                    assert!(matches!(analysis.state(1), Ok(DropState::Init)));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn initialized_obligations() {
        check_obligations(
            [false, false], DropState::Init, Some((true, "unconsumed #[blaze::linear] value")),
        );
    }

    #[test]
    fn consumed_obligations() {
        check_obligations([true, true], DropState::Uninit, None);
    }

    #[test]
    fn conditional_obligations() {
        check_obligations(
            [true, false],
            DropState::Maybe,
            Some((false, "conditionally or partially unconsumed #[blaze::linear] value")),
        );
    }
}
