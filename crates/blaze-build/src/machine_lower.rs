//! The one-shot .do ABI over the same checked AIR as a regular body.

use core::alloc::Allocator;

use crate::abi::air_column_start;
use crate::lower_lir::{CoroutinePlan, DoMachineAbi};
use blaze_typeck::typed_body::{
    AirBodyBuilder, AirTy, Block, BlockDecl, BlockKind, Callee, Local, LocalDecl, LocalKind,
    Operand, Place, PlaceId, PortableTy, Proj, Range, Span, Statement, StmtKind, Unwind, Value,
};
use blaze_lir::coroutine_machine::MachineShape;
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap::Vec as CapVec};
#[cfg(test)]
use blaze_own::Vec;
use blaze_typeck::{BodyView, Checked, FnSig, Mutbl, PNode, PTy};

use crate::body_lower::{DirectAirLowering, LowerEntry, lower_checked_direct};
use crate::body_layout::build_pre_split_machine;
use crate::layout::{LayoutCx, Layouts};
use crate::vtable::{PolyWitnessBound, Shape};
use crate::{Abi, Adts, AirCoroutine, BuildError, Instance, Subst};

/// Build the verified pre-split form used by the bounded and unbounded machine splitters.
pub fn build_do_machine_body<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    grace_max_steps: u32,
    alloc: A,
) -> Result<(blaze_lir::Func<A>, MachineShape), BuildError> {
    let erased = Erased::new(alloc);
    let arena = erased.handle();
    let exec = crate::exec_body(body, checked, subst.scratch)?;
    let air = lower_checked_direct(
        &exec, sig, subst, adts, alloc, LowerEntry::Owned { source_entry: true },
    )?;
    let mut air = LinearGuard::new(air, |air| air.drop_with(arena));
    let backing = alloc;
    with alloc = arena {
        let coroutine = prepare(&mut air, subst, adts, grace_max_steps, backing)?;
        build_pre_split_machine(&mut air, subst, adts, coroutine, backing)
    }
}

fn abi_type<A: Allocator>(
    air: &mut DirectAirLowering<A>, ground: PTy, ty: PortableTy,
) -> AirTy using alloc: Alloc<'_> {
    if let Some(id) = air.air_types.get(ground) {
        return id;
    }
    let id = air.builder.tys.push(ty);
    air.ground_types.push(ground);
    air.air_types.set(ground, id);
    id
}

pub(crate) fn prepare<A: Allocator + Copy>(
    air: &mut DirectAirLowering<A>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    grace_max_steps: u32,
    backing: A,
) -> Result<AirCoroutine, BuildError> using alloc: Alloc<'_>
{
    let view = air.view();
    let invalid_entry = || BuildError::Malformed { what: "a .do machine without a valid AIR entry" };
    if matches!(view.stmt_order, Some(order) if order.len() != view.statements.len()) {
        return Err(BuildError::Malformed { what: "an AIR statement order with the wrong length" });
    }
    let first = match view.stmt_order {
        Some(order) => usize::try_from(*order.first().ok_or_else(invalid_entry)?)
            .map_err(|_| invalid_entry())?,
        None => 0,
    };
    let span = view.statements.get(first).ok_or_else(invalid_entry)?.span;
    if view.blocks.is_empty() {
        return Err(invalid_entry());
    }
    let mut args = crate::guarded::scratch(CapVec::new(), alloc);
    let mut arg_types = crate::guarded::scratch(CapVec::new(), alloc);
    for row in view.locals.get(1..).ok_or_else(invalid_entry)? {
        if !matches!(row.kind, LocalKind::Param(_)) {
            break;
        }
        args.push(row.ty);
        arg_types.push(*air.ground_types.get(row.ty.index()).ok_or(BuildError::Malformed {
            what: "a .do machine argument without a ground type",
        })?);
    }
    // Account for the three hidden parameters, prefix, argument projections,
    // initializers and the drop/cancellation blocks before remapping any IDs.
    let extra = if args.is_empty() { 1 } else { 2 };
    let count = air_column_start(args.len(), 4)?;
    let start = air_column_start(view.statements.len(), args.len() + extra)?;
    let unresumed = Block(air_column_start(view.blocks.len(), extra)?);
    air_column_start(view.places.len(), args.len() + 4)?;
    air_column_start(view.tys.len(), 2)?;
    air_column_start(view.tys.list_words().len(), args.len())?;
    let list = subst.ground.intern_list(&arg_types).map_err(BuildError::Erasure)?;
    let tuple = subst.ground.intern(PNode::Tuple(list)).map_err(BuildError::Erasure)?;
    let state_ptr = subst.ground.intern(PNode::Ptr(Mutbl::Mut, tuple)).map_err(BuildError::Erasure)?;
    let mut layouts = Layouts::new_in(backing);
    let layout = layouts
        .of(
            tuple,
            &mut LayoutCx { ground: subst.ground, facts: adts.facts(), scratch: subst.scratch },
        )
        .map_err(crate::shims::layout_error)?;
    let layout = layouts.get(layout);
    let prefix_size = u32::try_from(layout.size).map_err(|_| BuildError::UnsupportedSig {
        what: "a .do machine argument prefix larger than u32 bytes",
    })?;
    let prefix_align = layout.align;
    let tuple = if let Some(ty) = air.air_types.get(tuple) {
        ty
    } else if args.is_empty() {
        abi_type(air, tuple, PortableTy::Unit)
    } else {
        let fields = air.builder.tys.push_list(&args);
        abi_type(air, tuple, PortableTy::Tuple(fields))
    };
    let pointer = abi_type(air, state_ptr, PortableTy::RawMut(tuple));
    let body = &mut air.builder;
    let roots = &mut air.facts.root_places;
    for row in body.locals.iter_mut() {
        if let LocalKind::Param(index) = row.kind {
            row.kind = LocalKind::Temp(index);
        }
    }
    let root = insert_params(body, roots, 1, 3, pointer)?;
    let prefix = push_place(
        body,
        Place { local: Local(1), parent: Some(root), projection: Some(Proj::Deref), ty: tuple },
    );
    for (index, &ty) in (0..count).zip(args.iter()) {
        let local = Local(index + 4);
        let dest = roots
            .get(local.index())
            .copied()
            .flatten()
            .ok_or(BuildError::Malformed { what: "a .do argument without an AIR root place" })?;
        let source = push_place(
            body,
            Place {
                local: Local(1),
                parent: Some(prefix),
                projection: Some(Proj::Field(index)),
                ty,
            },
        );
        body.statements.push(Statement {
            kind: StmtKind::Assign { dest, value: Value::Use(Operand::Move(source)) },
            span,
        });
    }
    if !args.is_empty() {
        // Only the permutation moves. Block ranges, loans and subset facts
        // all name logical positions in the resulting statement stream.
        let initializers = start..start + count;
        if let Some(order) = &mut air.stmt_order {
            order.reserve(args.len() + 2);
            order.extend_from_iter(initializers);
            order.rotate_right(args.len());
        } else {
            let mut order = CapVec::with_capacity(body.statements.len() + 2);
            order.extend_from_iter(initializers);
            order.extend_from_iter(0..start);
            air.stmt_order = Some(order);
        }
        let shift = |pos: u32| pos.checked_add(count).ok_or(BuildError::Malformed {
            what: "a .do machine statement position exceeds the AIR column index range",
        });
        let (entry, rest) = body.blocks.split_first_mut().ok_or_else(invalid_entry)?;
        entry.stmts.end = shift(entry.stmts.end)?;
        for block in rest {
            block.stmts.start = shift(block.stmts.start)?;
            block.stmts.end = shift(block.stmts.end)?;
        }
        for loan in body.loans.iter_mut() {
            loan.statement = shift(loan.statement)?;
        }
        for edge in body.subsets.iter_mut() {
            edge.statement = shift(edge.statement)?;
        }
    }
    if !args.is_empty() {
        let next = Block(unresumed.0 + 1);
        append(
            body, &mut air.stmt_order,
            StmtKind::DropPlace { place: prefix, next, unwind: Unwind::Terminate },
            span,
        );
        air.facts.has_drop = true;
    }
    append(body, &mut air.stmt_order, StmtKind::Cancelled, span);
    // Both extra blocks are Normal. Cancelled counts as a suspension for
    // lowering, but only real Suspend terminators count toward grace steps.
    air.facts.has_suspend = true;
    air.facts.first_suspend_span.get_or_insert(span);
    let grace_max_steps = if grace_max_steps == 0 {
        let suspends = body.statements.iter()
            .filter(|row| matches!(row.kind, StmtKind::Suspend { .. })).count();
        air_column_start(suspends, 0)?
    } else {
        grace_max_steps
    };
    let plan = CoroutinePlan {
        state_param: 0,
        prefix_size,
        prefix_align,
        unresumed,
        do_machine: Some(DoMachineAbi { grace_max_steps }),
        pending_bits: 0,
        expected_tag: None,
        region: None,
        panic_returned: None,
        panic_panicked: None,
    };
    air.entry = None;
    air.using_caps = crate::UsingCapList::EMPTY;
    Ok(AirCoroutine { ty: pointer, plan })
}

// New parameter roots occupy consecutive place IDs starting at the returned ID.
fn insert_params(
    body: &mut AirBodyBuilder, roots: &mut CapVec<Option<PlaceId>>,
    first: u32, count: u32, pointer: AirTy,
) -> Result<PlaceId, BuildError> using alloc: Alloc<'_>
{
    let invalid = || BuildError::Malformed { what: "inconsistent AIR parameter and root columns" };
    let extra = usize::try_from(count).map_err(|_| invalid())?;
    let locals = air_column_start(body.locals.len(), extra)?;
    if first == 0 || first > locals || roots.len() != body.locals.len() {
        return Err(invalid());
    }
    let start = PlaceId(air_column_start(body.places.len(), extra)?);
    let remap = |local: Local| {
        if local.0 >= locals {
            return Err(invalid());
        }
        Ok(if local.0 < first { local } else { Local(local.0 + count) })
    };
    for row in body.locals.iter_mut() {
        row.kind = match row.kind {
            LocalKind::DropFlag(local) => LocalKind::DropFlag(remap(local)?),
            LocalKind::Return | LocalKind::Param(_) | LocalKind::Var(_) | LocalKind::Temp(_) => row.kind,
        };
        if let Some(context) = &mut row.drop_context {
            context.binding = remap(context.binding)?;
        }
    }
    for place in body.places.iter_mut() {
        place.local = remap(place.local)?;
        if let Some(Proj::Index(local)) = &mut place.projection {
            *local = remap(*local)?;
        }
    }
    for row in body.statements.iter_mut() {
        match &mut row.kind {
            StmtKind::DropWith { ctx, .. }
            | StmtKind::StorageLive(ctx)
            | StmtKind::StorageDead(ctx) => {
                *ctx = remap(*ctx)?;
            }
            StmtKind::Nop | StmtKind::Assign { .. } | StmtKind::BorrowPlace { .. }
            | StmtKind::TwoPhaseActivate(_) | StmtKind::LoadPlace { .. }
            | StmtKind::StorePlace { .. } | StmtKind::MovePlace { .. } | StmtKind::DropPlace { .. }
            | StmtKind::CallPoly { .. } | StmtKind::MakeClosure { .. } | StmtKind::Suspend { .. }
            | StmtKind::SwitchInt { .. } | StmtKind::Goto(_) | StmtKind::Return | StmtKind::Resume
            | StmtKind::Unreachable | StmtKind::InlineAsm { .. } | StmtKind::Intrinsic { .. }
            | StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::RefineCheck { .. }
            | StmtKind::SetDiscriminant { .. } | StmtKind::Cancelled | StmtKind::Terminate
            | StmtKind::FakeRead(_) | StmtKind::Deinit(_) | StmtKind::Defer(_)
            | StmtKind::TailCall { .. } => {}
        }
    }
    for index in first..first + count {
        let root = push_place(
            body, Place { local: Local(index), parent: None, projection: None, ty: pointer },
        );
        let position = usize::try_from(index).map_err(|_| invalid())?;
        roots.insert_shift(position, Some(root));
        body.locals.insert_shift(
            position,
            LocalDecl {
                ty: pointer,
                kind: LocalKind::Param(index - 1),
                mutable: false,
                drop_context: None,
                region_alloc: false,
            },
        );
    }
    Ok(start)
}

/// Add hidden witness parameters and lower the object-safe calls that read them.
pub(crate) fn add_witness_params<A: Allocator + Copy>(
    air: &mut DirectAirLowering<A>,
    bounds: &[PolyWitnessBound],
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    backing: A,
) -> Result<(), BuildError> {
    let erased = Erased::new(backing);
    let arena = erased.handle();
    air.using_caps = air.using_caps.with_witnesses(bounds.len())?;
    if air.builder.statements.iter().any(|statement| {
        matches!(
            statement.kind,
            StmtKind::DropPlace { .. }
                | StmtKind::DropWith { .. }
                | StmtKind::Assign { value: Value::SizeOf(_) | Value::AlignOf(_), .. }
        )
    }) {
        return Err(BuildError::UnsupportedSig {
            what: "an AIR witness layout or destructor operation without a value-witness plan",
        });
    }
    let empty = subst.ground.intern_list(&[]).map_err(BuildError::Erasure)?;
    let unit = subst.ground.intern(PNode::Tuple(empty)).map_err(BuildError::Erasure)?;
    let ptr = subst.ground.intern(PNode::Ptr(Mutbl::Not, unit)).map_err(BuildError::Erasure)?;
    with alloc = arena
    {
        air_column_start(air.builder.tys.view().len(), 2)?;
        let unit = abi_type(air, unit, PortableTy::Unit);
        let pointer = abi_type(air, ptr, PortableTy::RawConst(unit));
        let body = &mut air.builder;
        let params = body.locals.get(1..).ok_or(BuildError::Malformed {
            what: "an AIR witness body without a return local",
        })?
            .iter()
            .take_while(|row| matches!(row.kind, LocalKind::Param(_)))
            .count();
        let first = air_column_start(params + 1, bounds.len())?;
        let count = air_column_start(bounds.len(), 0)?;
        let roots = insert_params(body, &mut air.facts.root_places, first, count, pointer)?;
        let callees = &mut air.callees;
        if callees.len() != body.callees.len() {
            return Err(BuildError::Malformed { what: "inconsistent AIR witness callee columns" });
        }
        for (callee, target) in body.callees.iter_mut().zip(callees.iter_mut()) {
            let crate::CalleeTarget::Direct(instance) = *target else {
                return Err(BuildError::UnsupportedSig {
                    what: "an indirect or witness callee in a shared AIR witness body",
                });
            };
            if instance.args.len == 0 {
                continue;
            }
            if !matches!(*callee, Callee::Method { .. }) {
                return Err(BuildError::UnsupportedSig {
                    what: "a polymorphic AIR call outside the witness method ABI",
                });
            }
            // Match the erased witness slot BEFORE checking ABI / `#[track_caller]` so a
            // non-witness polymorphic call is rejected cleanly without ever touching the trait
            // solver, and check `#[track_caller]` on the trait method declaration itself rather
            // than `adts.track_caller(instance, ...)` (whose `Self` is a synthetic erased witness
            // placeholder with no concrete Rust impl).
            let (table, slot) = witness_slot(instance, bounds, subst, adts)?;
            if adts.abi(instance.item) != Some(Abi::Rust)
                || adts.item_track_caller(instance.item) == Some(true)
            {
                return Err(BuildError::UnsupportedSig {
                    what: "a polymorphic AIR call outside the witness method ABI",
                });
            }
            let table = air_column_start(table, 0)?;
            let witness = Operand::Copy(PlaceId(roots.0 + table));
            *callee = Callee::WitnessMethod { witness, method: slot };
            *target = crate::CalleeTarget::WitnessSlot { table, slot };
        }
    }
    Ok(())
}

fn witness_slot(
    instance: Instance,
    bounds: &[PolyWitnessBound],
    subst: &Subst<'_, '_>,
    adts: &dyn Adts,
) -> Result<(usize, u32), BuildError> {
    let invalid = |what| BuildError::Malformed { what };
    let ground = subst.ground.view();
    let args = ground
        .list(instance.args)
        .map_err(BuildError::Erasure)?;
    let mut matched = None;
    for (table, bound) in bounds.iter().enumerate() {
        let param = usize::try_from(bound.param_index)
            .map_err(|_| invalid("an invalid AIR witness parameter index"))?;
        if subst.args.get(param) != args.first() {
            continue;
        }
        let Some(principal) = adts.object_trait(bound.principal) else {
            continue;
        };
        if !principal.methods.iter().any(|method| method.item == instance.item) {
            continue;
        }
        let bound_args = ground
            .list(bound.args)
            .map_err(BuildError::Erasure)?;
        if args.get(1..) != Some(bound_args) {
            continue;
        }
        let shape = Shape::of(bound.principal, |t| adts.object_trait(t), subst.scratch)
            .map_err(|error| BuildError::Vtable { at: None, error })?;
        if let Some((slot, false)) = shape.slot_info(instance.item) {
            if matched.replace((table, slot)).is_some() {
                return Err(BuildError::UnsupportedSig {
                    what: "an AIR witness receiver with ambiguous erased bounds",
                });
            }
        }
    }
    matched.ok_or(BuildError::UnsupportedSig {
        what: "an AIR witness call without a unique Rust method slot",
    })
}

fn push_place(body: &mut AirBodyBuilder, place: Place) -> PlaceId using alloc: Alloc<'_>
{
    // The caller reserves the full column range with air_column_start before pushing.
    let id = PlaceId(u32::try_from(body.places.len()).unwrap_or(u32::MAX));
    body.places.push(place);
    id
}

fn append(
    body: &mut AirBodyBuilder, order: &mut Option<CapVec<u32>>, kind: StmtKind, span: Span,
) using alloc: Alloc<'_>
{
    // prepare checks the entire statement range, including both trailing blocks.
    let start = u32::try_from(body.statements.len()).unwrap_or(u32::MAX);
    if let Some(order) = order {
        order.push(start);
    }
    body.statements.push(Statement { kind, span });
    body.blocks.push(BlockDecl {
        stmts: Range { start, end: start.saturating_add(1) },
        kind: BlockKind::Normal,
    });
}

#[cfg(test)]
mod tests {
    use super::{
        Adts, AirBodyBuilder, AirTy, Alloc, BlockDecl, BlockKind, BuildError, Callee, CapVec,
        DirectAirLowering, DropWith, Instance, LinearGuard, Local, LocalKind, Mutbl, Operand,
        Place, PlaceId, PolyWitnessBound, PortableTy, Range, Span, Statement, StmtKind, Subst,
        Vec, add_witness_params, append, prepare, push_place,
    };
    use crate::layout::{LayoutFacts, Missing, ReprAttrs, ValidRange};
    use crate::vtable::{MethodDispatch, ObjectMethod, ObjectTrait};
    use crate::{Abi, OverflowChecks, Panic, UbChecks};
    use blaze_typeck::typed_body::{Block, CalleeId, ItemId, LocalDecl, Unwind};
    use blaze_ids::ContentId;
    use blaze_typeck::{Adt, ItemKey, List, PNode, PTy, PTys, PortableTys, ResolveError};

    struct WitnessOnlyAdts {
        trait_key: ItemKey,
        method_key: ItemKey,
        methods: [ObjectMethod; 1],
        item_tracked: Option<bool>,
    }

    impl LayoutFacts for WitnessOnlyAdts {
        fn adt(&self, _: ItemKey) -> Option<Adt<'_>> { None }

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

    impl Adts for WitnessOnlyAdts {
        fn adt(&self, _: ItemKey) -> Option<Adt<'_>> { None }
        fn facts(&self) -> &dyn LayoutFacts { self }
        fn overflow_checks(&self) -> OverflowChecks { OverflowChecks::Off }
        fn ub_checks(&self) -> UbChecks { UbChecks::Off }
        fn panic(&self) -> Panic { Panic::Abort }
        fn int_lit(&self, _: ItemKey, _: blaze_typeck::ExprId) -> Option<u128> { None }
        fn drop_impl(&self, _: PTy, _: &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> { Ok(None) }
        fn abi(&self, item: ItemKey) -> Option<Abi> {
            (item == self.method_key).then_some(Abi::Rust)
        }
        fn object_trait(&self, trait_: ItemKey) -> Option<ObjectTrait<'_>> {
            (trait_ == self.trait_key).then_some(ObjectTrait {
                supers: &[],
                tys: PTys::EMPTY,
                methods: &self.methods,
                shape: ContentId([0; 32]),
            })
        }
        fn track_caller(&self, instance: Instance, _: &mut PortableTys<'_>) -> Result<Option<bool>, BuildError> {
            Err(BuildError::Select(ResolveError::NoImpl {
                trait_: self.trait_key,
                item: instance.item,
            }))
        }
        fn item_track_caller(&self, item: ItemKey) -> Option<bool> {
            (item == self.method_key).then_some(self.item_tracked).flatten()
        }
    }

    fn test_air(
        unit: PTy, param: PTy, ty: PortableTy, alloc: Alloc<'_>,
    ) -> DirectAirLowering<Alloc<'_>> {
        let mut body = AirBodyBuilder::new(blaze_typeck::typed_body::PortableTys::new());
        let mut root_places = CapVec::new();
        let mut ground_types = Vec::new_in(alloc);
        let mut air_types = crate::instance::PtyMap::new_in(alloc);
        with alloc = alloc {
            for (ground, portable, kind) in [
                (unit, PortableTy::Unit, LocalKind::Return),
                (param, ty, LocalKind::Param(0)),
            ] {
                let ty = body.tys.push(portable);
                let Ok(index) = u32::try_from(body.locals.len()) else {
                    panic!("local index exceeds u32");
                };
                let local = Local(index);
                body.locals.push(LocalDecl {
                    ty, kind, mutable: false, drop_context: None, region_alloc: false,
                });
                root_places.push(Some(push_place(
                    &mut body, Place { local, parent: None, projection: None, ty },
                )));
                ground_types.push(ground);
                air_types.set(ground, ty);
            }
        }
        DirectAirLowering {
            builder: body,
            stmt_order: None,
            facts: crate::body_lower::LowerFacts {
                has_drop: false,
                has_landing: false,
                has_suspend: false,
                first_suspend_span: None,
                first_do_span: None,
                root_places,
            },
            air_types,
            drop_answers: crate::instance::PtyMap::new_in(alloc),
            array_tys: CapVec::new(),
            owner: ItemKey(99),
            entry: None,
            using_caps: crate::UsingCapList::EMPTY,
            ground_types,
            refs: Vec::new_in(alloc),
            callees: Vec::new_in(alloc),
        }
    }

    fn witness_air(
        method_key: ItemKey,
        instance_args: List,
        unit: PTy,
        receiver: PTy,
        alloc: Alloc<'_>,
    ) -> DirectAirLowering<Alloc<'_>> {
        let mut air = test_air(unit, receiver, PortableTy::RawMut(AirTy(0)), alloc);
        let body = &mut air.builder;
        with alloc = alloc {
            let Ok(index) = u32::try_from(body.callees.len()) else {
                panic!("callee index exceeds u32");
            };
            let callee_id = CalleeId(index);
            body.callees.push(Callee::Method { item: ItemId(0), args: Range { start: 0, end: 0 } });
            body.operands.push(Operand::Copy(PlaceId(1)));
            append(
                body, &mut air.stmt_order,
                StmtKind::CallPoly {
                    callee: callee_id,
                    witness_args: Range { start: 0, end: 0 },
                    using_args: Range { start: 0, end: 0 },
                    args: Range { start: 0, end: 1 },
                    dest: Some(PlaceId(0)),
                    next: Some(Block(1)),
                    unwind: Unwind::Continue,
                },
                Span::default(),
            );
            append(body, &mut air.stmt_order, StmtKind::Return, Span::default());
        }
        air.callees.push(crate::CalleeTarget::Direct(Instance { item: method_key, args: instance_args }));
        air
    }

    #[test]
    fn machine_prefix_preserves_physical_rows_and_shifts_logical_facts() {
        use blaze_typeck::typed_body::{BorrowKind, LoanDecl, Subset};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut ground = PortableTys::new_in(alloc);
        let unit = match ground.intern(PNode::Tuple(List::EMPTY)) {
            Ok(ty) => ty,
            Err(err) => panic!("unit: {err:?}"),
        };
        let param = match ground.intern(PNode::Bool) {
            Ok(ty) => ty,
            Err(err) => panic!("bool: {err:?}"),
        };
        let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
        let adts = WitnessOnlyAdts {
            trait_key: ItemKey(101),
            method_key: ItemKey(102),
            methods: [ObjectMethod { item: ItemKey(102), dispatch: MethodDispatch::Direct }],
            item_tracked: None,
        };
        let air = test_air(unit, param, PortableTy::Bool, alloc);
        let mut air = LinearGuard::new(air, |air| air.drop_with(alloc));
        let span = Span { lo: 2, hi: 3 };
        let place = PlaceId(1);
        let kind = BorrowKind::Shared;
        with alloc = alloc {
            air.stmt_order = Some(CapVec::from_slice(&[2, 0, 3, 1]));
            let body = &mut air.builder;
            body.origins = 1;
            body.loans.push(LoanDecl { place, kind, origin: 0, statement: 0 });
            body.subsets.push(Subset { statement: 0, from: 0, into: 0 });
            body.statements.push(Statement { kind: StmtKind::StorageDead(Local(1)), span });
            body.statements.push(Statement { kind: StmtKind::Return, span: Span::default() });
            body.statements.push(Statement {
                kind: StmtKind::BorrowPlace { dest: PlaceId(0), place, kind, loan: 0 },
                span,
            });
            body.statements.push(Statement { kind: StmtKind::Goto(Block(1)), span });
            body.blocks.push(BlockDecl { kind: BlockKind::Normal, stmts: Range { start: 0, end: 3 } });
            body.blocks.push(BlockDecl { kind: BlockKind::Normal, stmts: Range { start: 3, end: 4 } });
            if let Err(err) = prepare(&mut air, &mut subst, &adts, 0, alloc) {
                panic!("machine preparation failed: {err:?}");
            }
        }
        let verified = match blaze_typeck::typed_body::verify_lowering(air.view()) {
            Ok(verified) => verified,
            Err(err) => panic!("invalid lowering: {err:?}"),
        };
        let view = verified.view();
        assert_eq!(view.stmt_order, Some(&[4, 2, 0, 3, 1, 5, 6][..]));
        assert_eq!(view.blocks[1].stmts, Range { start: 4, end: 5 });
        assert!(matches!(view.statement_at(2).kind, StmtKind::StorageDead(Local(4))));
        assert!(matches!(view.statement_at(5).kind, StmtKind::DropPlace { next: Block(3), unwind: Unwind::Terminate, .. }));
        assert!(matches!(view.statement_at(6).kind, StmtKind::Cancelled));
        assert_eq!(view.statement_at(0).span, span);
        assert!(matches!(view.statement_at(0).kind, StmtKind::Assign { dest, .. } if dest == place));
        assert_eq!(view.loans[0].statement, 1);
        assert_eq!(view.subsets[0].statement, 1);
        assert_eq!(air.facts.root_places[4], Some(place));
        assert_eq!(view.places[place.index()].local, Local(4));
        assert!(air.facts.has_drop && air.facts.has_suspend && !air.facts.has_landing);
        assert_eq!(air.facts.first_suspend_span, Some(span));
        let mut expected = crate::guarded::scratch(CapVec::new(), alloc);
        with alloc = alloc {
            for index in 0..view.stmt_len() {
                expected.push(*view.statement_at(index));
            }
        }
        let owned = match LinearGuard::dismiss(air).into_owned(alloc) {
            Ok(body) => crate::guarded::guard(body, alloc),
            Err(err) => panic!("materializing AIR failed: {err:?}"),
        };
        let verified = match owned.0.body.verify() {
            Ok(verified) => verified,
            Err(err) => panic!("invalid owned AIR: {err:?}"),
        };
        assert_eq!(verified.view().statements, &expected[..]);
    }

    #[test]
    fn witness_params_use_item_track_caller_without_solving_erased_receiver() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let trait_key = ItemKey(101);
        let method_key = ItemKey(102);
        let mut ground = PortableTys::new_in(alloc);
        let unit = match ground.intern(PNode::Tuple(List::EMPTY)) {
            Ok(ty) => ty,
            Err(err) => panic!("unit: {err:?}"),
        };
        let erased = match ground.intern(PNode::Foreign(crate::synthetic_item::OPAQUE_THIN_FOREIGN_KEY)) {
            Ok(ty) => ty,
            Err(err) => panic!("erased: {err:?}"),
        };
        let receiver = match ground.intern(PNode::Ptr(Mutbl::Mut, unit)) {
            Ok(ty) => ty,
            Err(err) => panic!("receiver: {err:?}"),
        };
        let arg_ty = match ground.intern(PNode::Str) {
            Ok(ty) => ty,
            Err(err) => panic!("arg: {err:?}"),
        };
        let bound_args = match ground.intern_list(&[arg_ty]) {
            Ok(args) => args,
            Err(err) => panic!("bound args: {err:?}"),
        };
        let call_args = match ground.intern_list(&[erased, arg_ty]) {
            Ok(args) => args,
            Err(err) => panic!("call args: {err:?}"),
        };
        let bounds = [PolyWitnessBound { param_index: 0, principal: trait_key, args: bound_args }];
        let adts = WitnessOnlyAdts {
            trait_key,
            method_key,
            methods: [ObjectMethod { item: method_key, dispatch: MethodDispatch::Direct }],
            item_tracked: Some(false),
        };
        let subst_args = [erased];
        let mut subst = Subst { args: &subst_args, ground: &mut ground, scratch: alloc };
        let air = witness_air(method_key, call_args, unit, receiver, alloc);
        let mut lowered = LinearGuard::new(air, |air| air.drop_with(alloc));
        crate::lowering_counts::reset();
        if let Err(err) = add_witness_params(&mut lowered, &bounds, &mut subst, &adts, alloc) {
            panic!("witness method lowering must not invoke trait solver on erased receiver: {err:?}");
        }
        assert_eq!(lowered.using_caps.witness_count(), 1);
        assert_eq!(lowered.callees[0], crate::CalleeTarget::WitnessSlot { table: 0, slot: 0 });
        assert_eq!(lowered.facts.root_places[2], Some(PlaceId(2)));
        let mut reference_ground = match subst.ground.fork_in(alloc) {
            Ok(ground) => ground,
            Err(err) => panic!("forking ground types failed: {err:?}"),
        };
        let stage = match crate::body_layout::DirectStage::verify(&mut lowered, None, alloc, alloc) {
            Ok(stage) => stage,
            Err(err) => panic!("invalid direct stage: {err:?}"),
        };
        assert!(matches!(stage.body.view().callees[0],
            Callee::WitnessMethod { method: 0, witness: Operand::Copy(PlaceId(2)) }));
        let direct = match stage.build(&mut subst, &adts, None, None, None, alloc, alloc) {
            Ok(direct) => direct,
            Err(err) => panic!("direct build failed: {err:?}"),
        };
        let counts = crate::lowering_counts::snapshot();
        assert_eq!((counts.checked_body_lowering_visits, counts.direct_stage_b_runs), (0, 1));
        assert_eq!((counts.owned_air_materializations, counts.copied_statement_rows), (0, 0));
        let owned = match LinearGuard::dismiss(lowered).into_owned(alloc) {
            Ok(body) => crate::guarded::guard(body, alloc),
            Err(err) => panic!("materializing AIR failed: {err:?}"),
        };
        let mut inputs = Subst { args: &subst_args, ground: &mut reference_ground, scratch: alloc };
        let reference = match crate::build_air_stage_b(&owned.0, &mut inputs, &adts, None, alloc, alloc) {
            Ok(reference) => reference,
            Err(err) => panic!("reference build failed: {err:?}"),
        };
        assert_eq!(*subst.ground, reference_ground);
        let view = direct.lir.view();
        assert_eq!(view, reference.lir.view());
        assert_eq!(direct.lir.stats().shared_witness_calls, 1);
        assert_eq!(view.params(blaze_lir::Block(0)).len(), 2);
        let Some(call) = (0..view.len()).find(|&i| view.op(i) == blaze_lir::Op::CallIndirect) else {
            panic!("missing indirect call");
        };
        let mut args = view.operands(call);
        let _method = args.value();
        assert_eq!(view.sig(args.sig()).params.len(), 1, "only the erased receiver is forwarded");
        for stage in [&direct, &reference] {
            assert!(stage.refs.is_empty() && stage.vtables.is_empty());
            assert!(stage.statics.is_empty() && stage.statics.thread_locals().is_empty());
        }

        let tracked_adts = WitnessOnlyAdts { item_tracked: Some(true), ..adts };
        let air2 = witness_air(method_key, call_args, unit, receiver, alloc);
        let mut tracked = LinearGuard::new(air2, |air| air.drop_with(alloc));
        assert!(matches!(
            add_witness_params(&mut tracked, &bounds, &mut subst, &tracked_adts, alloc),
            Err(BuildError::UnsupportedSig { .. })
        ));
    }
}
