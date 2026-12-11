//! The one-shot .do ABI over the same checked AIR as a regular body.

use core::alloc::Allocator;

use blaze_air::lower_stage_b::{CoroutinePlan, DoMachineAbi};
use blaze_air::tys::{
    AirBodyBuilder, AirTy, Block, BlockDecl, BlockKind, Callee, Local, LocalDecl, LocalKind,
    Operand, Place, PlaceId, PortableTy, Proj, Range, Span, Statement, StmtKind, Unwind, Value,
};
use blaze_lir::coroutine_machine::MachineShape;
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, Vec};
use blaze_typeck::{BodyView, Checked, FnSig, Mutbl, PNode, PTy};

use crate::air_stage_b::build_pre_split_machine;
use crate::layout::{LayoutCx, Layouts};
use crate::vtable::{PolyWitnessBound, Shape};
use crate::{
    Abi, Adts, AirCoroutine, BuildError, Instance, LoweredAir, Subst, lower_checked_to_air,
};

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
    let air = lower_checked_to_air(body, checked, sig, subst, adts, alloc)?;
    let backing = alloc;
    with alloc = arena
    {
        let (air, coroutine) = prepare(air, subst, adts, grace_max_steps, backing)?;
        let air = LinearGuard::new(air, |air| air.drop_with(arena));
        build_pre_split_machine(&air, subst, adts, coroutine, backing)
    }
}

fn prepare<A: Allocator + Copy>(
    air: LoweredAir<A>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    grace_max_steps: u32,
    backing: A,
) -> Result<(LoweredAir<A>, AirCoroutine), BuildError> using alloc: Alloc<'_>
{
    let LoweredAir { body, owner, mut ground_types, refs, callees, .. } = air;
    let mut body =
        LinearGuard::new(body.into_builder(), |body: AirBodyBuilder| body.drop_with(alloc));
    let mut args = Vec::new_in(backing);
    let mut arg_types = Vec::new_in(backing);
    for row in &body.locals[1..] {
        if !matches!(row.kind, LocalKind::Param(_)) {
            break;
        }
        args.push(row.ty);
        arg_types.push(ground_types[row.ty.index()]);
    }
    let first = &body.blocks[0];
    let span = body.statements[first.stmts.start as usize].span;
    let malformed =
        |_| BuildError::Malformed { what: "the .do machine's argument type table is full" };
    let list = subst.ground.intern_list(&arg_types).map_err(malformed)?;
    let tuple = subst.ground.intern(PNode::Tuple(list)).map_err(|_| BuildError::Malformed {
        what: "the .do machine's argument type table is full",
    })?;
    let state_ptr = subst.ground.intern(PNode::Ptr(Mutbl::Mut, tuple)).map_err(|_| {
        BuildError::Malformed { what: "the .do machine's state pointer type table is full" }
    })?;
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
    let tuple = if let Some(index) = ground_types.iter().position(|&ty| ty == tuple) {
        AirTy(index as u32)
    } else {
        let tys = body.tys.push_list(&args);
        let ty = body.tys.push(PortableTy::Tuple(tys));
        ground_types.push(tuple);
        ty
    };
    let pointer = if let Some(index) = ground_types.iter().position(|&ty| ty == state_ptr) {
        AirTy(index as u32)
    } else {
        let ty = body.tys.push(PortableTy::RawMut(tuple));
        ground_types.push(state_ptr);
        ty
    };
    for row in body.locals.iter_mut() {
        if let LocalKind::Param(index) = row.kind {
            row.kind = LocalKind::Temp(index);
        }
    }
    insert_params(&mut body, 1, 3, pointer);
    let root = push_place(
        &mut body,
        Place { local: Local(1), parent: None, projection: None, ty: pointer },
    );
    for index in 2..=3 {
        push_place(
            &mut body,
            Place { local: Local(index), parent: None, projection: None, ty: pointer },
        );
    }
    let prefix = push_place(
        &mut body,
        Place { local: Local(1), parent: Some(root), projection: Some(Proj::Deref), ty: tuple },
    );
    let mut root_places = Vec::new_in(backing);
    root_places.resize(body.locals.len(), None);
    for (idx, place) in body.places.iter().enumerate() {
        if place.parent.is_none()
            && let Some(slot) = root_places.get_mut(place.local.index())
            && slot.is_none()
        {
            *slot = Some(PlaceId(idx as u32));
        }
    }
    let mut initializers = Vec::with_capacity_in(args.len(), backing);
    for (index, &ty) in args.iter().enumerate() {
        let local = Local(index as u32 + 4);
        let dest = root_places
            .get(local.index())
            .copied()
            .flatten()
            .ok_or(BuildError::Malformed { what: "a .do argument without an AIR root place" })?;
        let source = push_place(
            &mut body,
            Place {
                local: Local(1),
                parent: Some(prefix),
                projection: Some(Proj::Field(index as u32)),
                ty,
            },
        );
        initializers.push(Statement {
            kind: StmtKind::Assign { dest, value: Value::Use(Operand::Move(source)) },
            span,
        });
    }
    if !initializers.is_empty() {
        let start = body.statements.len();
        let count = initializers.len();
        body.statements.extend_from_slice(&initializers);
        body.statements[..start + count].rotate_right(count);
        let count = count as u32;
        body.blocks[0].stmts.end += count;
        for block in &mut body.blocks[1..] {
            block.stmts.start += count;
            block.stmts.end += count;
        }
        for loan in body.loans.iter_mut() {
            loan.statement += count;
        }
        for edge in body.subsets.iter_mut() {
            edge.statement += count;
        }
    }
    let suspends =
        body.statements.iter().filter(|row| matches!(row.kind, StmtKind::Suspend { .. })).count();
    let unresumed = Block(body.blocks.len() as u32);
    if !args.is_empty() {
        let next = Block(unresumed.0 + 1);
        append(
            &mut body,
            StmtKind::DropPlace { place: prefix, next, unwind: Unwind::Terminate },
            span,
        );
    }
    append(&mut body, StmtKind::Cancelled, span);
    let plan = CoroutinePlan {
        state_param: 0,
        prefix_size,
        prefix_align,
        unresumed,
        do_machine: Some(DoMachineAbi {
            grace_max_steps: if grace_max_steps == 0 { suspends as u32 } else { grace_max_steps },
        }),
        pending_bits: 0,
        expected_tag: None,
        region: None,
        panic_returned: None,
        panic_panicked: None,
    };
    let body = LinearGuard::dismiss(body).finish();
    Ok((
        LoweredAir {
            body, owner, entry: None, using_caps: crate::UsingCapList::EMPTY, ground_types, refs, callees,
        },
        AirCoroutine { ty: pointer, plan },
    ))
}

fn insert_params(body: &mut AirBodyBuilder, first: u32, count: u32, pointer: AirTy)
using alloc: Alloc<'_>
{
    let remap = |local: Local| {
        if local.0 < first { local } else { Local(local.0 + count) }
    };
    for row in body.locals.iter_mut() {
        row.kind = match row.kind {
            LocalKind::DropFlag(local) => LocalKind::DropFlag(remap(local)),
            kind => kind,
        };
        if let Some(context) = &mut row.drop_context {
            context.binding = remap(context.binding);
        }
    }
    for place in body.places.iter_mut() {
        place.local = remap(place.local);
        if let Some(Proj::Index(local)) = &mut place.projection {
            *local = remap(*local);
        }
    }
    for row in body.statements.iter_mut() {
        match &mut row.kind {
            StmtKind::DropWith { ctx, .. }
            | StmtKind::StorageLive(ctx)
            | StmtKind::StorageDead(ctx) => {
                *ctx = remap(*ctx);
            }
            _ => {}
        }
    }
    for index in first..first + count {
        body.locals.insert_shift(
            index as usize,
            LocalDecl {
                ty: pointer,
                kind: LocalKind::Param(index - 1),
                mutable: false,
                drop_context: None,
                region_alloc: false,
            },
        );
    }
}

/// Add hidden witness parameters and lower the object-safe calls that read them.
pub(crate) fn add_witness_params<A: Allocator + Copy>(
    air: LoweredAir<A>,
    bounds: &[PolyWitnessBound],
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    backing: A,
) -> Result<LoweredAir<A>, BuildError> {
    let erased = Erased::new(backing);
    let arena = erased.handle();
    let LoweredAir { body, owner, entry, using_caps, mut ground_types, refs, mut callees } = air;
    let mut body =
        LinearGuard::new(body.into_builder(), |body: AirBodyBuilder| body.drop_with(arena));
    let using_caps = using_caps.with_witnesses(bounds.len())?;
    if body.statements.iter().any(|statement| {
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
    let empty = subst.ground.intern_list(&[]).map_err(|_| BuildError::Malformed {
        what: "the AIR witness parameter type table is full",
    })?;
    let unit = subst.ground.intern(PNode::Tuple(empty)).map_err(|_| BuildError::Malformed {
        what: "the AIR witness parameter type table is full",
    })?;
    let ptr = subst.ground.intern(PNode::Ptr(Mutbl::Not, unit)).map_err(|_| {
        BuildError::Malformed { what: "the AIR witness parameter type table is full" }
    })?;
    with alloc = arena
    {
        let unit = ground_types.iter().position(|&ty| ty == unit).map_or_else(
            || {
                let ty = body.tys.push(PortableTy::Unit);
                ground_types.push(unit);
                ty
            },
            |index| AirTy(index as u32),
        );
        let pointer = ground_types.iter().position(|&ty| ty == ptr).map_or_else(
            || {
                let ty = body.tys.push(PortableTy::RawConst(unit));
                ground_types.push(ptr);
                ty
            },
            |index| AirTy(index as u32),
        );
        let first = 1 + body.locals[1..]
            .iter()
            .take_while(|row| matches!(row.kind, LocalKind::Param(_)))
            .count() as u32;
        insert_params(&mut body, first, bounds.len() as u32, pointer);
        let mut roots = Vec::new_in(backing);
        for i in 0..bounds.len() {
            roots.push(push_place(
                &mut body,
                Place {
                    local: Local(first + i as u32),
                    parent: None,
                    projection: None,
                    ty: pointer,
                },
            ));
        }
        for (index, callee) in body.callees.iter_mut().enumerate() {
            let crate::CalleeTarget::Direct(instance) = callees[index] else {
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
            *callee = Callee::WitnessMethod { witness: Operand::Copy(roots[table]), method: slot };
            callees[index] = crate::CalleeTarget::WitnessSlot { table: table as u32, slot };
        }
        let body = LinearGuard::dismiss(body).finish();
        Ok(LoweredAir {
            body, owner, entry, using_caps, ground_types, refs, callees,
        })
    }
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
        .map_err(|_| invalid("an invalid AIR witness method argument list"))?;
    let mut matched = None;
    for (table, bound) in bounds.iter().enumerate() {
        if subst.args.get(bound.param_index as usize) != args.first() {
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
            .map_err(|_| invalid("an invalid AIR witness bound argument list"))?;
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
    let id = PlaceId(body.places.len() as u32);
    body.places.push(place);
    id
}

fn append(body: &mut AirBodyBuilder, kind: StmtKind, span: Span)
using alloc: Alloc<'_>
{
    let start = body.statements.len() as u32;
    body.statements.push(Statement { kind, span });
    body.blocks.push(BlockDecl { stmts: Range { start, end: start + 1 }, kind: BlockKind::Normal });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::LayoutFacts;
    use crate::vtable::{MethodDispatch, ObjectMethod, ObjectTrait};
    use crate::{Abi, OverflowChecks, Panic, UbChecks};
    use blaze_air::tys::{Block, CalleeId, ItemId, LocalDecl, Unwind};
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

    fn witness_air(
        method_key: ItemKey,
        instance_args: List,
        unit: PTy,
        erased: PTy,
        alloc: Alloc<'_>,
    ) -> LoweredAir<Alloc<'_>> {
        let mut body = AirBodyBuilder::new(blaze_air::tys::PortableTys::new());
        with alloc = alloc {
            let unit_ty = body.tys.push(PortableTy::Unit);
            let recv_ty = body.tys.push(PortableTy::Unit);
            body.locals.push(LocalDecl { ty: unit_ty, kind: LocalKind::Return, mutable: false, drop_context: None, region_alloc: false });
            body.locals.push(LocalDecl { ty: recv_ty, kind: LocalKind::Param(0), mutable: false, drop_context: None, region_alloc: false });
            let dst = push_place(&mut body, Place { local: Local(0), parent: None, projection: None, ty: unit_ty });
            let callee_id = CalleeId(body.callees.len() as u32);
            body.callees.push(Callee::Method { item: ItemId(0), args: Range { start: 0, end: 0 } });
            append(
                &mut body,
                StmtKind::CallPoly {
                    callee: callee_id,
                    witness_args: Range { start: 0, end: 0 },
                    using_args: Range { start: 0, end: 0 },
                    args: Range { start: 0, end: 0 },
                    dest: Some(dst),
                    next: Some(Block(1)),
                    unwind: Unwind::Continue,
                },
                Span::default(),
            );
            append(&mut body, StmtKind::Return, Span::default());
        }
        let mut ground_types = Vec::new_in(alloc);
        ground_types.push(unit);
        ground_types.push(erased);
        let mut callees = Vec::new_in(alloc);
        callees.push(crate::CalleeTarget::Direct(Instance { item: method_key, args: instance_args }));
        LoweredAir {
            body: body.finish(),
            owner: ItemKey(99),
            entry: None,
            using_caps: crate::UsingCapList::EMPTY,
            ground_types,
            refs: Vec::new_in(alloc),
            callees,
        }
    }

    #[test]
    fn witness_params_use_item_track_caller_without_solving_erased_receiver() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let trait_key = ItemKey(101);
        let method_key = ItemKey(102);
        let mut ground = PortableTys::new_in(alloc);
        let empty = ground.intern_list(&[]).expect("empty list");
        let unit = ground.intern(PNode::Tuple(empty)).expect("unit");
        let erased = ground.intern(PNode::Foreign(crate::synthetic_item::OPAQUE_THIN_FOREIGN_KEY)).expect("erased");
        let arg_ty = ground.intern(PNode::Str).expect("arg");
        let bound_args = ground.intern_list(&[arg_ty]).expect("bound args");
        let call_args = ground.intern_list(&[erased, arg_ty]).expect("call args");
        let bounds = [PolyWitnessBound { param_index: 0, principal: trait_key, args: bound_args }];
        let adts = WitnessOnlyAdts {
            trait_key,
            method_key,
            methods: [ObjectMethod { item: method_key, dispatch: MethodDispatch::Direct }],
            item_tracked: Some(false),
        };
        let subst_args = [erased];
        let mut subst = Subst { args: &subst_args, ground: &mut ground, scratch: alloc };
        let air = witness_air(method_key, call_args, unit, erased, alloc);
        let lowered = add_witness_params(air, &bounds, &mut subst, &adts, alloc)
            .expect("witness method lowering must not invoke trait solver on erased receiver");
        assert_eq!(lowered.using_caps.witness_count(), 1);
        assert_eq!(lowered.callees[0], crate::CalleeTarget::WitnessSlot { table: 0, slot: 0 });
        {
            let verified = lowered.body.verify().expect("valid AIR body");
            assert!(matches!(verified.view().callees[0], Callee::WitnessMethod { method: 0, .. }));
        }
        lowered.drop_with(alloc);

        let tracked_adts = WitnessOnlyAdts { item_tracked: Some(true), ..adts };
        let air2 = witness_air(method_key, call_args, unit, erased, alloc);
        match add_witness_params(air2, &bounds, &mut subst, &tracked_adts, alloc) {
            Err(BuildError::UnsupportedSig { .. }) => {}
            Err(other) => panic!("expected UnsupportedSig, got {other:?}"),
            Ok(unexpected) => {
                unexpected.drop_with(alloc);
                panic!("track_caller trait method must be rejected from witness ABI");
            }
        }
    }
}
