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
    let mut initializers = Vec::new_in(backing);
    for (index, &ty) in args.iter().enumerate() {
        let local = Local(index as u32 + 4);
        let dest = body
            .places
            .iter()
            .position(|place| place.local == local && place.parent.is_none())
            .map(|index| PlaceId(index as u32))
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
            if !matches!(*callee, Callee::Method { .. })
                || adts.abi(instance.item) != Some(Abi::Rust)
                || adts.using_caps(instance, subst.ground)?.tracks_caller()
            {
                return Err(BuildError::UnsupportedSig {
                    what: "a polymorphic AIR call outside the witness method ABI",
                });
            }
            let (table, slot) = witness_slot(instance, bounds, subst, adts)?;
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
