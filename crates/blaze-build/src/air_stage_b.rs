//! Ground layout and reference resolution for verified AIR lowering.

use core::alloc::Allocator;
use core::ops::Range;

use blaze_air::lower_stage_b::{IntrinsicResult, IntrinsicValue, StageBIntrinsic};
use blaze_air::lower_stage_b::{DynamicReceiverPlan, IndirectReceiver, UnsizeCopy, UnsizeMetadata, UnsizePlan};
use blaze_air::lower_stage_b::{
    BoxDropCall, CallAbi, CallPass, CoroutinePlan, DropFlags, DropProjection, DropState, DropTarget, EnumTag, FieldLayout, LayoutKind, NeedsDrop, StageBAsm,
    StageBError, StageBLowerCx, StageBOpts, TypeLayout, VerifiedStageB, WitnessPlan,
    lower_do_machine_to_lir_with_allocator, lower_stage_a_to_b_with_allocator,
};
use blaze_air::sink_bridge::{
    AirDirectPlan, DirectIselOpts, DirectIselOut, Names, SinkBridgeError,
    plan_stage_a_cold_direct_isel, select_stage_a_cold_direct_isel,
};
use blaze_air::tys::{
    ASM_CONST_PIECE, AirBodyView, AirTy, AsmArch, AssertKind, BinOp, Callee, CalleeId, ConstId, ConstKind, Local, Operand, PlaceId, PortableTy,
    PortableTys, StmtKind, Unwind, VerifiedAirBody,
};
use blaze_lir::builder::{AsmOperand, AsmPiece, MemAttrs, Param, RegKind, Sink, Variadic};
use blaze_lir::func::{AsmOperandKind, AsmPieceRec, AsmRec, Conv, FnAttrs, RefKind, SlotId};
use blaze_lir::{Builder, Flags, Ty, Value as Ssa, VerifiedFunc};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith};
use blaze_typeck::{AdtKind, ItemKey, LangItem, PNode, PTy};

use crate::air_drop::{self, DropAnalysis};
use crate::air_lower::{CalleeTarget, LoweredAir};
use crate::guarded::{Guarded, guard};
use crate::intrinsics::target::{self, Target};
use crate::intrinsics::{self, Arg, Call, GenericArg, IntrinsicCx, IntrinsicError, Out, VaListKind, Which};
use crate::layout::{DynChain, Fields, LayoutCx, LayoutId, Layouts, TagEncoding, Tail, Variants};
use crate::{Abi, Adts, BuildError, Built, Instance, List, PanicConst, Subst, UsingCapQuery};

mod const_data;

/// A split plan for AIR whose entry ABI includes a coroutine state pointer.
#[derive(Clone, Copy, Debug)]
pub struct AirCoroutine {
    pub ty: AirTy,
    pub plan: CoroutinePlan,
}

/// Pre-laid state offsets for an async coroutine's AIR locals and dynamic drop flags.
#[derive(Clone, Copy)]
pub(crate) struct CoroutineSlotMap<'s> {
    pub local_offsets: &'s [Option<u32>],
    pub flag_offsets: &'s [Option<u32>],
    pub rest_bases: &'s [Option<u32>],
}

/// A verified target function and its function reference directory.
pub struct AirStageB<A: Allocator> {
    pub lir: VerifiedStageB<A>,
    pub refs: Vec<Instance, A>,
    pub statics: StageBStatics<A>,
    pub vtables: Vec<crate::vtable::VtableRef, A>,
}

/// Static item identities in the two directories addressed by LIR.
#[derive(Clone)]
pub struct StageBStatics<A: Allocator> {
    ordinary: Vec<ItemKey, A>,
    thread_local: Vec<ItemKey, A>,
}

impl<A: Allocator> StageBStatics<A> {
    pub fn thread_locals(&self) -> &[ItemKey] {
        &self.thread_local
    }
}

impl<A: Allocator> core::ops::Deref for StageBStatics<A> {
    type Target = [ItemKey];

    fn deref(&self) -> &[ItemKey] {
        &self.ordinary
    }
}

/// Resolve layout, moves and references for checked AIR, then write one verified
/// function into the destination allocator. Reference places index the returned directory.
pub fn build_air_stage_b<A: Allocator + Copy>(
    air: &LoweredAir<A>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    coroutine: Option<AirCoroutine>,
    scratch: Alloc<'_>,
    alloc: A,
) -> Result<AirStageB<A>, BuildError> {
    let _ = core::any::type_name::<A>();
    let cx = LowerCx::new(air, subst, adts, coroutine, None, alloc)?;
    materialize_air_stage_b(cx, alloc, scratch)
}

#[expect(clippy::too_many_arguments, reason = "explicit coroutine slot map and allocator avoid ambient state")]
pub(crate) fn build_air_stage_b_coroutine<A: Allocator + Copy>(
    air: &LoweredAir<A>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    coroutine: AirCoroutine,
    slots: Option<CoroutineSlotMap<'_>>,
    slot_locals_out: &mut Vec<(u32, Local), A>,
    scratch: Alloc<'_>,
    alloc: A,
) -> Result<AirStageB<A>, BuildError> {
    let _ = core::any::type_name::<A>();
    let mut cx = LowerCx::new(air, subst, adts, Some(coroutine), slots, alloc)?;
    let body = cx.body;
    let opts = cx.stage_opts();
    let result = lower_stage_a_to_b_with_allocator(&body, &mut cx, opts, alloc, scratch);
    slot_locals_out.extend_from_slice(&cx.local_slots);
    if let Some(error) = cx.failure {
        return Err(error);
    }
    let lir = result.map_err(BuildError::AirStageB)?;
    finish_stage_b(cx, lir)
}

fn materialize_air_stage_b<A: Allocator + Copy>(
    mut cx: LowerCx<'_, '_, '_, A>,
    alloc: A,
    scratch: Alloc<'_>,
) -> Result<AirStageB<A>, BuildError> {
    let body = cx.body;
    let opts = cx.stage_opts();
    let result = lower_stage_a_to_b_with_allocator(&body, &mut cx, opts, alloc, scratch);
    if let Some(error) = cx.failure {
        return Err(error);
    }
    let lir = result.map_err(BuildError::AirStageB)?;
    finish_stage_b(cx, lir)
}

fn finish_stage_b<A: Allocator + Copy>(
    cx: LowerCx<'_, '_, '_, A>,
    lir: VerifiedStageB<A>,
) -> Result<AirStageB<A>, BuildError> {
    let view = lir.view();
    for reference in view.refs {
        let limit = match RefKind::from_word(reference.kind) {
            Some(RefKind::Func) => cx.refs.len(),
            Some(RefKind::Static) => cx.statics.len(),
            Some(RefKind::Tls) => cx.thread_locals.len(),
            Some(RefKind::Data) => view.datas.len(),
            Some(RefKind::Vtable) => cx.vtables.len(),
            _ => 0,
        };
        if reference.place as usize >= limit {
            return Err(BuildError::Malformed {
                what: "an AIR reference without a resolved directory row",
            });
        }
    }
    let statics = StageBStatics { ordinary: cx.statics, thread_local: cx.thread_locals };
    Ok(AirStageB { lir, refs: cx.refs, statics, vtables: cx.vtables })
}

/// Cold entry policy decides whether the prepared AIR can drive the AArch64
/// direct selector. Other bodies own one verified function in the caller's arena.
pub enum ColdAirStageB<'a> {
    Direct(PreparedAirStageB<'a>),
    Materialized(AirStageB<Alloc<'a>>),
}

/// Stage A and the ground facts its Stage B producer needs. The reference
/// directory is immutable while the caller resolves instance identities.
pub struct PreparedAirStageB<'a> {
    air: Guarded<'a, LoweredAir<Alloc<'a>>>,
    refs: Vec<Instance, Alloc<'a>>,
    vtables: Vec<crate::vtable::VtableRef, Alloc<'a>>,
    drops: DropAnalysis<Alloc<'a>>,
    tables: Guarded<'a, ColdFactTables>,
    location_layouts: Layouts<Alloc<'a>>,
    entry_caps: UsingCapQuery,
    entry_attrs: FnAttrs,
    opts: StageBOpts,
    plan: AirDirectPlan<'a>,
}

impl PreparedAirStageB<'_> {
    pub fn refs(&self) -> &[Instance] {
        &self.refs
    }

    pub fn vtables(&self) -> &[crate::vtable::VtableRef] {
        &self.vtables
    }

    pub fn plan(&self) -> &AirDirectPlan<'_> {
        &self.plan
    }

    pub fn select<'o>(
        &self,
        names: &'o dyn Names,
        opts: DirectIselOpts<'o>,
        alloc: Alloc<'o>,
    ) -> Result<DirectIselOut<'o>, BuildError> {
        let body = self.air.0.body.verify().map_err(BuildError::AirBody)?;
        let mut cx = FrozenCx {
            tables: &self.tables.0,
            drops: &self.drops,
            location_layouts: &self.location_layouts,
            entry_caps: self.entry_caps,
            entry_attrs: self.entry_attrs,
            witness_params: self.air.0.using_caps.witness_count(),
            missing_fact: false,
        };
        let out =
            select_stage_a_cold_direct_isel(&body, &mut cx, self.opts, &self.plan, names, opts, alloc);
        if cx.missing_fact {
            return Err(BuildError::Malformed {
                what: "a Stage B fact missing from the cold AIR plan",
            });
        }
        out.map_err(BuildError::AirSink)
    }
}

/// Resolve the ABI and collect the exact references the Stage B producer will
/// request, including generated drop and panic callees. Eligibility and fact
/// capture use the producer with a sink that retains no LIR instruction columns.
pub fn prepare_air_stage_b_cold<'a>(
    #[blaze::consumes] air: LoweredAir<Alloc<'a>>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: Alloc<'a>,
) -> Result<ColdAirStageB<'a>, BuildError> {
    let air = guard(air, alloc);
    let mut cx = LowerCx::new(&air.0, subst, adts, None, None, alloc)?;
    if cx.needs_const_data()? {
        return materialize_air_stage_b(cx, alloc, alloc).map(ColdAirStageB::Materialized);
    }
    let body = cx.body;
    let opts = cx.stage_opts();
    let mut tables = with alloc = alloc {
        guard(ColdFactTables::new(
            air.0.ground_types.len(),
            body.view().callees.len(),
            body.view().consts.len(),
        ), alloc)
    };
    let mut planning = PlanningCx { live: &mut cx, tables: &mut tables.0, alloc };
    let plan = plan_stage_a_cold_direct_isel(&body, &mut planning, opts, alloc);
    if let Some(error) = cx.failure.take() {
        return Err(error);
    }
    let plan = plan.map_err(|error| match error {
        SinkBridgeError::StageB(error) => BuildError::AirStageB(error),
        error => BuildError::AirSink(error),
    })?;
    let Some(plan) = plan else {
        return materialize_air_stage_b(cx, alloc, alloc).map(ColdAirStageB::Materialized);
    };
    tables.0.assertion_targets.as_mut_slice().sort_unstable_by_key(|row| row.0);
    tables.0.locations.as_mut_slice().sort_unstable_by_key(|row| row.statement);
    let entry_attrs = cx.entry_attrs();
    let LowerCx { refs, vtables, drops, layouts: location_layouts, entry_caps, .. } = cx;
    Ok(ColdAirStageB::Direct(PreparedAirStageB {
        air, refs, vtables, drops, tables, location_layouts, entry_caps, entry_attrs, opts, plan,
    }))
}

pub(crate) fn build_pre_split_machine<A: Allocator + Copy>(
    air: &LoweredAir<A>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    coroutine: AirCoroutine,
    alloc: A,
) -> Result<(blaze_lir::Func<A>, blaze_lir::coroutine_machine::MachineShape), BuildError> {
    let erased = blaze_own::Erased::new(alloc);
    let scratch = erased.handle();
    let mut cx = LowerCx::new(air, subst, adts, Some(coroutine), None, alloc)?;
    let body = cx.body;
    let opts = cx.stage_opts();
    let result = lower_do_machine_to_lir_with_allocator(&body, &mut cx, opts, alloc, scratch);
    if let Some(error) = cx.failure {
        return Err(error);
    }
    let (func, shape) = result.map_err(BuildError::AirStageB)?;
    if !cx.refs.is_empty() || !cx.statics.is_empty() || !cx.thread_locals.is_empty() || !cx.vtables.is_empty() {
        return Err(BuildError::UnsupportedSig {
            what: "a .do machine with external references at the pre-split API",
        });
    }
    Ok((func.into_func(), shape))
}

pub(crate) fn build_from_stage_b<A: Allocator + Copy>(
    func: VerifiedFunc<A>,
    refs: Vec<Instance, A>,
    statics: StageBStatics<A>,
    vtables: Vec<crate::vtable::VtableRef, A>,
    alloc: A,
) -> Built<A> {
    Built {
        func,
        refs,
        statics: statics.ordinary,
        thread_locals: statics.thread_local,
        vtables,
        traps: Vec::new_in(alloc),
        copy_insts: 0,
    }
}

type FieldRows = Range<usize>;

enum CachedTag {
    Single { variant: u32, discriminant: u128 },
    Explicit { offset: u64, ty: Ty, signed: bool, values: Range<usize> },
    Niche {
        offset: u64,
        ty: Ty,
        data_variant: u32,
        first_tagged: u32,
        last_tagged: u32,
        values: Range<usize>,
        discriminants: Range<usize>,
    },
}

enum CachedLayoutKind {
    Scalar(Ty),
    WidePointer(Ty),
    Unsized { metadata: Ty },
    Aggregate,
    Array { count: u64 },
    Enum { tag: CachedTag, variants: Range<usize> },
    Closure { entry_offset: u64 },
}

struct CachedLayout {
    size: u64,
    align: u64,
    stride: u64,
    fields: FieldRows,
    kind: CachedLayoutKind,
}

struct CachedUnsize {
    from: AirTy,
    to: AirTy,
    source_pointer: u64,
    dest_pointer: u64,
    metadata: UnsizeMetadata,
    copies: Range<usize>,
}

struct CachedLocation {
    statement: u32,
    layout: LayoutId,
    item: ItemKey,
    offset: u32,
    file: Range<usize>,
}

#[derive(Clone)]
struct CachedDynamicReceiver {
    wide_pointer_offset: u64,
    indirect: Option<IndirectReceiver>,
    copies: Range<usize>,
}

/// Arena-owned layout and target facts, indexed by AIR identities. Layout
/// ranges borrow the flat columns; no operand or instruction data lives here.
#[blaze::linear]
struct ColdFactTables {
    layouts: CapVec<Option<CachedLayout>>,
    storage_layouts: CapVec<Option<TypeLayout<'static>>>,
    box_pointer_offsets: CapVec<Option<u64>>,
    dynamic_receivers: CapVec<Option<CachedDynamicReceiver>>,
    dyn_tails: CapVec<(AirTy, DynChain)>,
    call_passes: CapVec<[Option<CallPass>; CALL_PASS_COLUMNS]>,
    entry_abi: Option<CallAbi>,
    callee_abis: CapVec<Option<CallAbi>>,
    fields: CapVec<FieldLayout>,
    variants: CapVec<FieldRows>,
    tag_values: CapVec<u128>,
    needs_drop: CapVec<Option<NeedsDrop>>,
    witnesses: CapVec<Option<WitnessPlan>>,
    tracked_calls: CapVec<Option<bool>>,
    reified_functions: CapVec<Option<u32>>,
    locations: CapVec<CachedLocation>,
    location_paths: CapVec<u8>,
    scalar_constants: CapVec<Option<u128>>,
    drop_targets: CapVec<((AirTy, Option<AirTy>), DropTarget)>,
    box_drops: CapVec<(AirTy, Range<usize>)>,
    box_drop_calls: CapVec<BoxDropCall>,
    untouched_drops: CapVec<((AirTy, DropProjection), Option<BoxDropCall>)>,
    assertion_targets: CapVec<(u32, DropTarget)>,
    unsizings: CapVec<CachedUnsize>,
    unsize_copies: CapVec<UnsizeCopy>,
    coroutine_tags: CapVec<(AirTy, Option<(u32, Ty)>)>,
}

impl ColdFactTables {
    fn new(types: usize, callees: usize, consts: usize) -> Self using alloc: Alloc<'_> {
        let mut layouts = CapVec::with_capacity(types);
        layouts.extend_from_iter(core::iter::repeat_with(|| None).take(types));
        Self {
            layouts,
            storage_layouts: CapVec::from_elem(None, types),
            box_pointer_offsets: CapVec::from_elem(None, types),
            dynamic_receivers: CapVec::from_elem(None, types),
            dyn_tails: CapVec::new(),
            call_passes: CapVec::from_elem([None; CALL_PASS_COLUMNS], types),
            entry_abi: None,
            callee_abis: CapVec::from_elem(None, callees),
            fields: CapVec::new(),
            variants: CapVec::new(),
            tag_values: CapVec::new(),
            needs_drop: CapVec::from_elem(None, types),
            witnesses: CapVec::from_elem(None, callees),
            tracked_calls: CapVec::from_elem(None, callees),
            reified_functions: CapVec::from_elem(None, types),
            locations: CapVec::new(),
            location_paths: CapVec::new(),
            scalar_constants: CapVec::from_elem(None, consts),
            drop_targets: CapVec::new(),
            box_drops: CapVec::new(),
            box_drop_calls: CapVec::new(),
            untouched_drops: CapVec::new(),
            assertion_targets: CapVec::new(),
            unsizings: CapVec::new(),
            unsize_copies: CapVec::new(),
            coroutine_tags: CapVec::new(),
        }
    }

    fn save_layout(&mut self, ty: AirTy, layout: TypeLayout<'_>) using alloc: Alloc<'_> {
        let mut fields = append(&mut self.fields, layout.fields);
        let kind = match layout.kind {
            LayoutKind::Scalar(scalar) => CachedLayoutKind::Scalar(scalar),
            LayoutKind::WidePointer(metadata) => CachedLayoutKind::WidePointer(metadata),
            LayoutKind::Unsized { metadata } => CachedLayoutKind::Unsized { metadata },
            LayoutKind::Aggregate => CachedLayoutKind::Aggregate,
            LayoutKind::Array { count } => CachedLayoutKind::Array { count },
            LayoutKind::Closure { entry_offset } => CachedLayoutKind::Closure { entry_offset },
            LayoutKind::FlatEnum { tag, variants } => CachedLayoutKind::Enum {
                tag: self.save_tag(tag),
                variants: append(&mut self.variants, variants),
            },
            LayoutKind::Enum(layout) => {
                let start = self.variants.len();
                for variant in layout.variants {
                    let rows = append(&mut self.fields, variant);
                    self.variants.push(rows.start - fields.start..rows.end - fields.start);
                }
                fields.end = self.fields.len();
                CachedLayoutKind::Enum {
                    tag: self.save_tag(layout.tag),
                    variants: start..self.variants.len(),
                }
            }
        };
        self.layouts[ty.index()] = Some(CachedLayout {
            size: layout.size,
            align: layout.align,
            stride: layout.stride,
            fields,
            kind,
        });
    }

    fn save_tag(&mut self, tag: EnumTag<'_>) -> CachedTag using alloc: Alloc<'_> {
        match tag {
            EnumTag::Single { variant, discriminant } => CachedTag::Single { variant, discriminant },
            EnumTag::Explicit { offset, ty, signed, values } => CachedTag::Explicit {
                offset,
                ty,
                signed,
                values: append(&mut self.tag_values, values),
            },
            EnumTag::Niche { offset, ty, data_variant, first_tagged, last_tagged, values, discriminants } => CachedTag::Niche {
                offset,
                ty,
                data_variant,
                first_tagged,
                last_tagged,
                values: append(&mut self.tag_values, values),
                discriminants: append(&mut self.tag_values, discriminants),
            },
        }
    }

    fn layout(&self, ty: AirTy) -> Result<TypeLayout<'_>, StageBError> {
        let layout = self
            .layouts
            .get(ty.index())
            .and_then(Option::as_ref)
            .ok_or(StageBError::Layout { ty })?;
        let kind = match &layout.kind {
            CachedLayoutKind::Scalar(ty) => LayoutKind::Scalar(*ty),
            CachedLayoutKind::WidePointer(metadata) => LayoutKind::WidePointer(*metadata),
            CachedLayoutKind::Unsized { metadata } => LayoutKind::Unsized { metadata: *metadata },
            CachedLayoutKind::Aggregate => LayoutKind::Aggregate,
            CachedLayoutKind::Array { count } => LayoutKind::Array { count: *count },
            CachedLayoutKind::Closure { entry_offset } => {
                LayoutKind::Closure { entry_offset: *entry_offset }
            }
            CachedLayoutKind::Enum { tag, variants } => {
                let tag = match tag {
                    CachedTag::Single { variant, discriminant } => EnumTag::Single {
                        variant: *variant,
                        discriminant: *discriminant,
                    },
                    CachedTag::Explicit { offset, ty, signed, values } => EnumTag::Explicit {
                        offset: *offset,
                        ty: *ty,
                        signed: *signed,
                        values: &self.tag_values[values.clone()],
                    },
                    CachedTag::Niche { offset, ty, data_variant, first_tagged, last_tagged, values, discriminants } => EnumTag::Niche {
                        offset: *offset,
                        ty: *ty,
                        data_variant: *data_variant,
                        first_tagged: *first_tagged,
                        last_tagged: *last_tagged,
                        values: &self.tag_values[values.clone()],
                        discriminants: &self.tag_values[discriminants.clone()],
                    },
                };
                LayoutKind::FlatEnum { tag, variants: &self.variants[variants.clone()] }
            }
        };
        Ok(TypeLayout {
            size: layout.size,
            align: layout.align,
            stride: layout.stride,
            fields: &self.fields[layout.fields.clone()],
            kind,
        })
    }

    fn drop_target(&self, ty: AirTy, context: Option<AirTy>) -> Option<DropTarget> {
        self.drop_targets.iter().find(|row| row.0 == (ty, context)).map(|row| row.1)
    }

    fn box_drop_calls(&self, ty: AirTy) -> Option<&[BoxDropCall]> {
        let (_, calls) = self.box_drops.iter().find(|row| row.0 == ty)?;
        self.box_drop_calls.get(calls.clone())
    }

    fn untouched_drop_call(&self, ty: AirTy, projection: DropProjection) -> Option<Option<BoxDropCall>> {
        self.untouched_drops.iter().find(|row| row.0 == (ty, projection)).map(|row| row.1)
    }

    fn assertion_target(&self, statement: u32) -> Option<DropTarget> {
        let at = self.assertion_targets.binary_search_by_key(&statement, |row| row.0).ok()?;
        Some(self.assertion_targets[at].1)
    }

    fn unsize_plan(&self, from: AirTy, to: AirTy) -> Option<UnsizePlan<'_>> {
        let row = self.unsizings.iter().find(|row| row.from == from && row.to == to)?;
        Some(UnsizePlan {
            source_pointer: row.source_pointer,
            dest_pointer: row.dest_pointer,
            metadata: row.metadata,
            copies: &self.unsize_copies[row.copies.clone()],
        })
    }

    fn dynamic_receiver_plan(&self, ty: AirTy) -> Result<DynamicReceiverPlan<'_>, StageBError> {
        let row = self.dynamic_receivers.get(ty.index()).and_then(Option::as_ref)
            .ok_or(StageBError::Layout { ty })?;
        Ok(DynamicReceiverPlan {
            wide_pointer_offset: row.wide_pointer_offset,
            indirect: row.indirect,
            copies: &self.unsize_copies[row.copies.clone()],
        })
    }
}

fn append<T: Clone>(rows: &mut CapVec<T>, new: &[T]) -> Range<usize> using alloc: Alloc<'_> {
    let start = rows.len();
    rows.extend_from_slice(new);
    start..rows.len()
}

impl DropWith<Alloc<'_>> for ColdFactTables {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.layouts.drop_with(alloc);
        self.storage_layouts.drop_with(alloc);
        self.box_pointer_offsets.drop_with(alloc);
        self.dynamic_receivers.drop_with(alloc);
        self.dyn_tails.drop_with(alloc);
        self.call_passes.drop_with(alloc);
        self.callee_abis.drop_with(alloc);
        self.fields.drop_with(alloc);
        self.variants.drop_with(alloc);
        self.tag_values.drop_with(alloc);
        self.needs_drop.drop_with(alloc);
        self.witnesses.drop_with(alloc);
        self.tracked_calls.drop_with(alloc);
        self.reified_functions.drop_with(alloc);
        self.locations.drop_with(alloc);
        self.location_paths.drop_with(alloc);
        self.scalar_constants.drop_with(alloc);
        self.drop_targets.drop_with(alloc);
        self.box_drops.drop_with(alloc);
        self.box_drop_calls.drop_with(alloc);
        self.untouched_drops.drop_with(alloc);
        self.assertion_targets.drop_with(alloc);
        self.unsizings.drop_with(alloc);
        self.unsize_copies.drop_with(alloc);
        self.coroutine_tags.drop_with(alloc);
    }
}

struct PlanningCx<'p, 'b, 'g, 't, 'a> {
    live: &'p mut LowerCx<'b, 'g, 't, Alloc<'a>>,
    tables: &'p mut ColdFactTables,
    alloc: Alloc<'a>,
}

impl StageBLowerCx for PlanningCx<'_, '_, '_, '_, '_> {
    fn untouched_drop_call(
        &mut self, ty: AirTy, projection: DropProjection,
    ) -> Result<Option<BoxDropCall>, StageBError> {
        if let Some(call) = self.tables.untouched_drop_call(ty, projection) {
            return Ok(call);
        }
        let call = self.live.untouched_drop_call(ty, projection)?;
        with alloc = self.alloc {
            self.tables.untouched_drops.push(((ty, projection), call));
        }
        Ok(call)
    }

    fn entry_attrs(&self) -> FnAttrs {
        self.live.entry_attrs()
    }

    fn entry_tracks_caller(&self) -> bool {
        self.live.entry_tracks_caller()
    }

    fn entry_witnesses(&self) -> u32 {
        self.live.entry_witnesses()
    }

    fn call_tracks_caller(&mut self, callee: CalleeId) -> Result<bool, StageBError> {
        let cached = &mut self.tables.tracked_calls[callee.index()];
        if let Some(tracked) = *cached {
            return Ok(tracked);
        }
        let tracked = self.live.call_tracks_caller(callee)?;
        *cached = Some(tracked);
        Ok(tracked)
    }

    fn caller_location_at<A: Allocator + Clone, S: Sink<A>>(
        &mut self,
        builder: &mut blaze_lir::Builder<A, S>,
        statement: u32,
    ) -> Result<blaze_lir::Value, StageBError> {
        let (layout, site) = self.live.caller_location_fact(statement)?;
        with alloc = self.alloc {
            let file = append(&mut self.tables.location_paths, site.file.as_bytes());
            self.tables.locations.push(CachedLocation {
                statement, layout, item: site.item, offset: site.offset, file,
            });
        }
        self.live.emit_caller_location(builder, statement, layout, site)
    }

    fn reify_function(&mut self, ty: AirTy) -> Result<u32, StageBError> {
        let cached = &mut self.tables.reified_functions[ty.index()];
        if let Some(reference) = *cached {
            return Ok(reference);
        }
        let reference = self.live.reify_function(ty)?;
        *cached = Some(reference);
        Ok(reference)
    }

    fn unsize_plan(&mut self, from: AirTy, to: AirTy) -> Result<UnsizePlan<'_>, StageBError> {
        if self.tables.unsize_plan(from, to).is_none() {
            let plan = self.live.unsize_plan(from, to)?;
            with alloc = self.alloc {
                let copies = append(&mut self.tables.unsize_copies, plan.copies);
                self.tables.unsizings.push(CachedUnsize {
                    from,
                    to,
                    source_pointer: plan.source_pointer,
                    dest_pointer: plan.dest_pointer,
                    metadata: plan.metadata,
                    copies,
                });
            }
        }
        self.tables.unsize_plan(from, to).ok_or(StageBError::Layout { ty: to })
    }

    fn scalar_constant(&mut self, constant: ConstId) -> Result<u128, StageBError> {
        let row = self.tables.scalar_constants.get_mut(constant.index())
            .ok_or(StageBError::MissingScalarConstant { constant })?;
        if let Some(bits) = *row {
            return Ok(bits);
        }
        let bits = self.live.scalar_constant(constant)?;
        *row = Some(bits);
        Ok(bits)
    }

    fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        if self.tables.layouts.get(ty.index()).is_none_or(Option::is_none) {
            let layout = self.live.layout_of(ty, tys)?;
            with alloc = self.alloc {
                self.tables.save_layout(ty, layout);
            }
        }
        self.tables.layout(ty)
    }

    fn storage_layout(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        let cached = self.tables.storage_layouts.get_mut(ty.index()).ok_or(StageBError::Layout { ty })?;
        if let Some(layout) = *cached {
            return Ok(layout);
        }
        let id = self.live.layout_id(ty)?;
        let layout = self.live.storage(id, ty)?;
        *cached = Some(layout);
        Ok(layout)
    }

    fn box_pointer_offset(&mut self, ty: AirTy) -> Result<u64, StageBError> {
        let cached = self.tables.box_pointer_offsets.get_mut(ty.index()).ok_or(StageBError::Layout { ty })?;
        if let Some(offset) = *cached {
            return Ok(offset);
        }
        let offset = self.live.box_pointer_offset(ty)?;
        *cached = Some(offset);
        Ok(offset)
    }

    fn dynamic_receiver_plan(&mut self, ty: AirTy) -> Result<DynamicReceiverPlan<'_>, StageBError> {
        let cached = self.tables.dynamic_receivers.get_mut(ty.index()).ok_or(StageBError::Layout { ty })?;
        if cached.is_none() {
            let plan = self.live.dynamic_receiver_plan(ty)?;
            *cached = Some(CachedDynamicReceiver {
                wide_pointer_offset: plan.wide_pointer_offset,
                indirect: plan.indirect,
                copies: with alloc = self.alloc { append(&mut self.tables.unsize_copies, plan.copies) },
            });
        }
        self.tables.dynamic_receiver_plan(ty)
    }

    fn dyn_tail_offset<A: Allocator + Clone, S: Sink<A>>(
        &mut self, builder: &mut Builder<A, S>, ty: AirTy, vtable: Ssa,
    ) -> Result<Ssa, StageBError> {
        let chain = match self.tables.dyn_tails.iter().find(|row| row.0 == ty) {
            Some(&(_, chain)) => chain,
            None => {
                let chain = self.live.dyn_tail(ty)?;
                with alloc = self.alloc { self.tables.dyn_tails.push((ty, chain)); }
                chain
            }
        };
        Ok(crate::dyn_tail::tail_offset(builder, chain, vtable))
    }

    fn entry_abi(&mut self, conv: Conv) -> Result<CallAbi, StageBError> {
        let abi = self.live.entry_abi(conv)?;
        self.tables.entry_abi = Some(abi);
        Ok(abi)
    }

    fn callee_abi(&mut self, callee: CalleeId, conv: Conv) -> Result<CallAbi, StageBError> {
        let cached = &mut self.tables.callee_abis[callee.index()];
        if let Some(abi) = *cached {
            return Ok(abi);
        }
        let abi = self.live.callee_abi(callee, conv)?;
        *cached = Some(abi);
        Ok(abi)
    }

    fn call_pass(&mut self, ty: AirTy, tys: &PortableTys, abi: CallAbi) -> Result<CallPass, StageBError> {
        let cached = self.tables.call_passes.get_mut(ty.index()).ok_or(StageBError::Layout { ty })?;
        let cached = &mut cached[call_pass_column(abi)];
        if let Some(pass) = *cached {
            return Ok(pass);
        }
        let pass = self.live.call_pass(ty, tys, abi)?;
        *cached = Some(pass);
        Ok(pass)
    }

    fn needs_drop(&mut self, ty: AirTy, tys: &PortableTys) -> NeedsDrop {
        let Some(row) = self.tables.needs_drop.get_mut(ty.index()) else {
            return self.live.needs_drop(ty, tys);
        };
        *row.get_or_insert_with(|| self.live.needs_drop(ty, tys))
    }

    fn witness_for(&mut self, callee: CalleeId, tys: &PortableTys) -> WitnessPlan {
        let Some(row) = self.tables.witnesses.get_mut(callee.index()) else {
            return self.live.witness_for(callee, tys);
        };
        *row.get_or_insert_with(|| self.live.witness_for(callee, tys))
    }

    fn coroutine_layout(&mut self, ty: AirTy, tys: &PortableTys) -> Result<CoroutinePlan, StageBError> {
        self.live.coroutine_layout(ty, tys)
    }

    fn coroutine_tag(&mut self, ty: AirTy, tys: &PortableTys) -> Result<Option<(u32, Ty)>, StageBError> {
        if let Some(&(_, tag)) = self.tables.coroutine_tags.iter().find(|row| row.0 == ty) {
            return Ok(tag);
        }
        let tag = self.live.coroutine_tag(ty, tys)?;
        with alloc = self.alloc {
            self.tables.coroutine_tags.push((ty, tag));
        }
        Ok(tag)
    }

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        self.live.drop_state(statement)
    }

    fn drop_flags(&self) -> DropFlags<'_> {
        self.live.drop_flags()
    }

    fn drop_target(
        &mut self,
        ty: AirTy,
        context: Option<AirTy>,
        tys: &PortableTys,
    ) -> Result<DropTarget, StageBError> {
        if let Some(target) = self.tables.drop_target(ty, context) {
            return Ok(target);
        }
        let target = self.live.drop_target(ty, context, tys)?;
        with alloc = self.alloc {
            self.tables.drop_targets.push(((ty, context), target));
        }
        Ok(target)
    }

    fn assert_target(&mut self, statement: u32) -> Result<DropTarget, StageBError> {
        let target = self.live.assert_target(statement)?;
        with alloc = self.alloc {
            self.tables.assertion_targets.push((statement, target));
        }
        Ok(target)
    }

    fn box_drop_calls(&mut self, ty: AirTy) -> Result<&[BoxDropCall], StageBError> {
        if self.tables.box_drop_calls(ty).is_none() {
            let calls = self.live.box_drop_calls(ty)?;
            with alloc = self.alloc {
                let rows = append(&mut self.tables.box_drop_calls, calls);
                self.tables.box_drops.push((ty, rows));
            }
        }
        self.tables.box_drop_calls(ty).ok_or(StageBError::MissingDropTarget { ty })
    }
}

struct FrozenCx<'a, 'f> {
    tables: &'a ColdFactTables,
    drops: &'a DropAnalysis<Alloc<'f>>,
    location_layouts: &'a Layouts<Alloc<'f>>,
    entry_caps: UsingCapQuery,
    entry_attrs: FnAttrs,
    witness_params: u32,
    missing_fact: bool,
}

impl StageBLowerCx for FrozenCx<'_, '_> {
    fn untouched_drop_call(
        &mut self, ty: AirTy, projection: DropProjection,
    ) -> Result<Option<BoxDropCall>, StageBError> {
        self.tables.untouched_drop_call(ty, projection).ok_or(StageBError::MissingDropTarget { ty })
    }

    fn entry_attrs(&self) -> FnAttrs {
        self.entry_attrs
    }

    fn entry_tracks_caller(&self) -> bool {
        self.entry_caps.tracks_caller()
    }

    fn entry_witnesses(&self) -> u32 {
        self.witness_params
    }

    fn call_tracks_caller(&mut self, callee: CalleeId) -> Result<bool, StageBError> {
        self.tables.tracked_calls[callee.index()].ok_or(StageBError::Witness { callee })
    }

    fn caller_location_at<A: Allocator + Clone, S: Sink<A>>(
        &mut self,
        builder: &mut blaze_lir::Builder<A, S>,
        statement: u32,
    ) -> Result<blaze_lir::Value, StageBError> {
        let at = self.tables.locations.binary_search_by_key(&statement, |row| row.statement)
            .map_err(|_| caller_location_error(statement))?;
        let row = &self.tables.locations[at];
        let file = core::str::from_utf8(&self.tables.location_paths[row.file.clone()])
            .map_err(|_| caller_location_error(statement))?;
        let site = crate::CallerSite { file, item: row.item, offset: row.offset };
        crate::intrinsics::caller_location_at(builder, self.location_layouts, row.layout, site)
            .map_err(|_| caller_location_error(statement))
    }

    fn reify_function(&mut self, ty: AirTy) -> Result<u32, StageBError> {
        self.tables.reified_functions[ty.index()].ok_or(StageBError::Layout { ty })
    }

    fn unsize_plan(&mut self, from: AirTy, to: AirTy) -> Result<UnsizePlan<'_>, StageBError> {
        self.tables.unsize_plan(from, to).ok_or(StageBError::Layout { ty: to })
    }

    fn scalar_constant(&mut self, constant: ConstId) -> Result<u128, StageBError> {
        self.tables.scalar_constants.get(constant.index()).copied().flatten()
            .ok_or(StageBError::MissingScalarConstant { constant })
    }

    fn layout_of(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        self.tables.layout(ty)
    }

    fn storage_layout(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        self.tables.storage_layouts.get(ty.index()).copied().flatten().ok_or(StageBError::Layout { ty })
    }

    fn box_pointer_offset(&mut self, ty: AirTy) -> Result<u64, StageBError> {
        self.tables.box_pointer_offsets.get(ty.index()).copied().flatten().ok_or(StageBError::Layout { ty })
    }

    fn dynamic_receiver_plan(&mut self, ty: AirTy) -> Result<DynamicReceiverPlan<'_>, StageBError> {
        self.tables.dynamic_receiver_plan(ty)
    }

    fn dyn_tail_offset<A: Allocator + Clone, S: Sink<A>>(
        &mut self, builder: &mut Builder<A, S>, ty: AirTy, vtable: Ssa,
    ) -> Result<Ssa, StageBError> {
        let &(_, chain) = self.tables.dyn_tails.iter().find(|row| row.0 == ty).ok_or(StageBError::Layout { ty })?;
        Ok(crate::dyn_tail::tail_offset(builder, chain, vtable))
    }

    fn entry_abi(&mut self, _: Conv) -> Result<CallAbi, StageBError> {
        self.tables.entry_abi.ok_or(StageBError::Unsupported {
            statement: 0, operation: "entry calling convention missing from plan",
        })
    }

    fn callee_abi(&mut self, callee: CalleeId, _: Conv) -> Result<CallAbi, StageBError> {
        self.tables.callee_abis[callee.index()].ok_or(StageBError::Witness { callee })
    }

    fn call_pass(&mut self, ty: AirTy, _: &PortableTys, abi: CallAbi) -> Result<CallPass, StageBError> {
        self.tables.call_passes.get(ty.index()).and_then(|row| row[call_pass_column(abi)])
            .ok_or(StageBError::Layout { ty })
    }

    fn needs_drop(&mut self, ty: AirTy, _: &PortableTys) -> NeedsDrop {
        match self.tables.needs_drop.get(ty.index()).copied().flatten() {
            Some(needs) => needs,
            None => {
                self.missing_fact = true;
                NeedsDrop::MaybePoly
            }
        }
    }

    fn witness_for(&mut self, callee: CalleeId, _: &PortableTys) -> WitnessPlan {
        self.tables
            .witnesses
            .get(callee.index())
            .copied()
            .flatten()
            .unwrap_or(WitnessPlan::Unavailable)
    }

    fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
        Err(StageBError::CoroutineLayout)
    }

    fn coroutine_tag(&mut self, ty: AirTy, _: &PortableTys) -> Result<Option<(u32, Ty)>, StageBError> {
        match self.tables.coroutine_tags.iter().find(|row| row.0 == ty) {
            Some(&(_, tag)) => Ok(tag),
            None => {
                self.missing_fact = true;
                Err(StageBError::CoroutineLayout)
            }
        }
    }

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        self.drops.state(statement)
    }

    fn drop_flags(&self) -> DropFlags<'_> {
        self.drops.flags()
    }

    fn drop_target(
        &mut self,
        ty: AirTy,
        context: Option<AirTy>,
        _: &PortableTys,
    ) -> Result<DropTarget, StageBError> {
        self.tables.drop_target(ty, context).ok_or(StageBError::MissingDropTarget { ty })
    }

    fn assert_target(&mut self, statement: u32) -> Result<DropTarget, StageBError> {
        self.tables.assertion_target(statement).ok_or(StageBError::Unsupported {
            statement,
            operation: "assertion without a planned panic target",
        })
    }

    fn box_drop_calls(&mut self, ty: AirTy) -> Result<&[BoxDropCall], StageBError> {
        self.tables.box_drop_calls(ty).ok_or(StageBError::MissingDropTarget { ty })
    }
}

struct LowerCx<'b, 'g, 't, A: Allocator + Copy> {
    body: VerifiedAirBody<'b>,
    entry: Option<Instance>,
    owner: ItemKey,
    args: &'g [PTy],
    entry_caps: UsingCapQuery,
    witness_params: u32,
    ground_types: &'b [PTy],
    ground_to_air: crate::instance::PtyMap<AirTy, A>,
    array_literal_tys: Vec<AirTy, A>,
    air_refs: &'b [ItemKey],
    callees: &'b [CalleeTarget],
    layout_cx: LayoutCx<'g, 't>,
    layouts: Layouts<A>,
    drops: DropAnalysis<A>,
    adts: &'g dyn Adts,
    coroutine: Option<AirCoroutine>,
    coroutine_slots: Option<CoroutineSlotMap<'b>>,
    rest_cursors: Vec<(u32, u32), A>,
    local_slots: Vec<(u32, Local), A>,
    refs: Vec<Instance, A>,
    ref_slots: crate::instance::IndexSlots<A>,
    statics: Vec<ItemKey, A>,
    static_slots: crate::instance::IndexSlots<A>,
    thread_locals: Vec<ItemKey, A>,
    thread_local_slots: crate::instance::IndexSlots<A>,
    vtables: Vec<crate::vtable::VtableRef, A>,
    vtable_slots: crate::instance::IndexSlots<A>,
    field_types: Vec<PTy, A>,
    fields: Vec<FieldLayout, A>,
    variants: Vec<core::ops::Range<usize>, A>,
    tags: Vec<u128, A>,
    discriminants: Vec<u128, A>,
    unsize_copies: Vec<UnsizeCopy, A>,
    box_drop_calls: Vec<BoxDropCall, A>,
    failure: Option<BuildError>,
}

impl<'b, 'g, 't, A: Allocator + Copy> LowerCx<'b, 'g, 't, A> {
    fn new(
        air: &'b LoweredAir<A>,
        subst: &'g mut Subst<'_, 't>,
        adts: &'g dyn Adts,
        coroutine: Option<AirCoroutine>,
        coroutine_slots: Option<CoroutineSlotMap<'b>>,
        alloc: A,
    ) -> Result<Self, BuildError> {
        let body = air.body.verify().map_err(BuildError::AirBody)?;
        let scratch = subst.scratch;
        let entry_caps = match air.entry {
            Some(entry) if !air.using_caps.tracks_caller() => {
                match adts.using_caps(entry, subst.ground)? {
                    UsingCapQuery::Known(caps) if caps.tracks_caller() => {
                        UsingCapQuery::Known(air.using_caps.with_caller_location()?)
                    }
                    UsingCapQuery::Known(_) => UsingCapQuery::Known(air.using_caps),
                    UsingCapQuery::Unknown => UsingCapQuery::Unknown,
                }
            }
            _ => UsingCapQuery::Known(air.using_caps),
        };
        let mut layout_cx = LayoutCx { ground: subst.ground, facts: adts.facts(), scratch };
        let mut layouts = Layouts::new_in(alloc);
        let coroutine_state = coroutine
            .filter(|c| c.plan.do_machine.is_none())
            .map(|c| Local(c.plan.state_param + 1));
        let drops = air_drop::analyze_with_coroutine(
            body,
            &air.ground_types,
            &mut layouts,
            &mut layout_cx,
            adts,
            &[],
            coroutine_state,
            alloc,
        )?;
        let mut ground_to_air = crate::instance::PtyMap::new_in(alloc);
        // Populate in reverse so duplicate `PTy` entries preserve first-occurrence index
        // semantics (identical to `ground_types.iter().position(...)`).
        for (idx, &ty) in air.ground_types.iter().enumerate().rev() {
            ground_to_air.set(ty, AirTy(idx as u32));
        }
        let mut array_literal_tys = Vec::new_in(alloc);
        for stmt in body.view().statements {
            if let StmtKind::Assign {
                value: blaze_air::tys::Value::Aggregate {
                    kind: blaze_air::tys::AggregateKind::Array,
                    ty: array,
                    ..
                },
                ..
            } = stmt.kind
            {
                array_literal_tys.push(array);
            }
        }
        array_literal_tys.sort_unstable_by_key(|ty| ty.0);
        array_literal_tys.dedup();
        Ok(Self {
            body,
            entry: air.entry,
            owner: air.owner,
            args: subst.args,
            entry_caps,
            witness_params: air.using_caps.witness_count(),
            ground_types: &air.ground_types,
            ground_to_air,
            array_literal_tys,
            air_refs: &air.refs,
            callees: &air.callees,
            layout_cx,
            layouts,
            drops,
            adts,
            coroutine,
            coroutine_slots,
            rest_cursors: Vec::new_in(alloc),
            local_slots: Vec::new_in(alloc),
            refs: Vec::new_in(alloc),
            ref_slots: crate::instance::IndexSlots::new_in(alloc),
            statics: Vec::new_in(alloc),
            static_slots: crate::instance::IndexSlots::new_in(alloc),
            thread_locals: Vec::new_in(alloc),
            thread_local_slots: crate::instance::IndexSlots::new_in(alloc),
            vtables: Vec::new_in(alloc),
            vtable_slots: crate::instance::IndexSlots::new_in(alloc),
            field_types: Vec::new_in(alloc),
            fields: Vec::new_in(alloc),
            variants: Vec::new_in(alloc),
            tags: Vec::new_in(alloc),
            discriminants: Vec::new_in(alloc),
            unsize_copies: Vec::new_in(alloc),
            box_drop_calls: Vec::new_in(alloc),
            failure: None,
        })
    }

    fn stage_opts(&self) -> StageBOpts {
        StageBOpts {
            ptr_bits: u32::from(self.layouts.ptr_bytes()) * 8,
            conv: Conv::C,
            coroutine_ty: self.coroutine.map(|coroutine| coroutine.ty),
        }
    }

    fn ground_ty(&self, ty: AirTy) -> Option<PTy> {
        self.ground_types.get(ty.index()).copied()
    }

    fn caller_location_fact(
        &mut self, statement: u32,
    ) -> Result<(LayoutId, crate::CallerSite<'g>), StageBError> {
        let result = (|| {
            if self.entry_caps == UsingCapQuery::Unknown {
                return Err(BuildError::TrackCaller {
                    expr: None,
                    item: self.owner,
                    why: "the calling fn's own `#[track_caller]` is not known",
                    gap: None,
                });
            }
            let adts = self.adts;
            let row = self.body.view().statements[statement as usize];
            let site = match row.kind {
                StmtKind::DropPlace { .. } => {
                    let glue = adts.lang_fn("drop_in_place").ok_or(BuildError::NoLangFn {
                        expr: None, name: "drop_in_place",
                    })?;
                    adts.def_site(glue)
                }
                StmtKind::DropWith { .. } => adts.def_site(self.owner),
                _ => adts.caller_site_at(self.owner, row.span.lo),
            }.map_err(|gap| {
                BuildError::TrackCaller {
                    expr: None,
                    item: self.owner,
                    why: "the AIR statement has no source caller location",
                    gap: Some(gap),
                }
            })?;
            let adt = adts.location_adt().ok_or(BuildError::NoLangFn {
                expr: None,
                name: "panic_location",
            })?;
            let ty = self.layout_cx.ground.intern(PNode::Adt(adt, List::EMPTY)).map_err(|_| {
                BuildError::Malformed { what: "the caller location ground type table is full" }
            })?;
            let layout = self.layouts.of(ty, &mut self.layout_cx).map_err(crate::shims::layout_error)?;
            Ok((layout, site))
        })();
        result.map_err(|error| {
            self.failure = Some(error);
            caller_location_error(statement)
        })
    }

    fn emit_caller_location<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        statement: u32,
        layout: LayoutId,
        site: crate::CallerSite<'_>,
    ) -> Result<blaze_lir::Value, StageBError> {
        crate::intrinsics::caller_location_at(builder, &self.layouts, layout, site).map_err(|error| {
            self.failure = Some(match error {
                crate::intrinsics::IntrinsicError::Layout(error) => crate::shims::layout_error(error),
                crate::intrinsics::IntrinsicError::Shape { why, .. }
                | crate::intrinsics::IntrinsicError::Unsupported { why, .. } => BuildError::TrackCaller {
                    expr: None, item: self.owner, why, gap: None,
                },
            });
            caller_location_error(statement)
        })
    }

    fn layout_id(&mut self, ty: AirTy) -> Result<LayoutId, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
        self.layouts.of(ground, &mut self.layout_cx).map_err(|error| {
            self.failure = Some(crate::shims::layout_error(error));
            StageBError::Layout { ty }
        })
    }

    fn storage(&self, id: LayoutId, ty: AirTy) -> Result<TypeLayout<'static>, StageBError> {
        let row = self.layouts.get(id);
        let portable = self.body.tys().get(ty).ok_or(StageBError::Layout { ty })?;
        let (kind, stride) = match row.tail {
            Tail::Slice { stride } => {
                let metadata = if self.layouts.ptr_bytes() == 4 { Ty::I32 } else { Ty::I64 };
                (LayoutKind::Unsized { metadata }, stride)
            }
            Tail::Dyn => (LayoutKind::Unsized { metadata: Ty::PTR }, row.size),
            Tail::Sized => {
                let kind = match (row.fields, row.variants, row.scalar, row.pair) {
                    (Fields::Array { count, .. }, _, _, _) => LayoutKind::Array { count },
                    (Fields::Primitive, Variants::Single { .. }, Some(scalar), _) => {
                        let scalar = if portable == PortableTy::Bool { Ty::I1 }
                            else { crate::intrinsics::lir(scalar.prim).0 };
                        LayoutKind::Scalar(scalar)
                    }
                    (_, _, _, Some((_, metadata))) if matches!(portable,
                        PortableTy::SharedRef(_) | PortableTy::MutRef(_) | PortableTy::OutRef(_)
                        | PortableTy::RawConst(_) | PortableTy::RawMut(_)) =>
                    {
                        LayoutKind::WidePointer(crate::intrinsics::lir(metadata.prim).0)
                    }
                    _ => LayoutKind::Aggregate,
                };
                (kind, row.size)
            }
        };
        Ok(TypeLayout { size: row.size, align: row.align_bytes(), stride, kind, fields: &[] })
    }

    fn ground_box_pointer_offset(&mut self, ground: PTy, ty: AirTy) -> Result<u64, StageBError> {
        let bad = || StageBError::Layout { ty };
        let ground_types = self.layout_cx.ground.view();
        let PNode::Adt(item, _) = ground_types.node(ground).map_err(|_| bad())? else {
            return Err(bad());
        };
        if self.adts.lang_adt(LangItem::OwnedBox) != Some(item) {
            return Err(bad());
        }
        crate::shims::box_pointer_offset(ground, &mut self.layouts, &mut self.layout_cx, &mut self.field_types)
            .map_err(|error| {
                self.failure = Some(error);
                bad()
            })
    }

    fn dyn_tail(&mut self, ty: AirTy) -> Result<DynChain, StageBError> {
        let id = self.layout_id(ty)?;
        self.layouts.dyn_chain(id).ok_or(StageBError::Layout { ty })
    }

    fn item_abi(&self, item: ItemKey) -> Result<CallAbi, BuildError> {
        if item == crate::MONO_OUTLINE_ITEM {
            return Ok(CallAbi::rust(Conv::C));
        }
        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
        let variadic = self.adts.c_variadic(item);
        let nounwind = self.adts.nounwind(item) == Some(true);
        if variadic.is_some() && (abi != Abi::C || !nounwind) {
            return Err(BuildError::UnsupportedSig { what: "an unwinding or non-C variadic ABI" });
        }
        Ok(CallAbi {
            conv: abi.lir_conv(),
            c_abi: !matches!(abi, Abi::Rust | Abi::RustCall | Abi::RustCold),
            variadic,
            nounwind,
        })
    }

    fn pointer_abi(&self, value: Operand) -> Result<CallAbi, BuildError> {
        let ty = self.ground_ty(operand_ty(self.body.view(), value))
            .ok_or(BuildError::Malformed { what: "an AIR callee without a ground type" })?;
        let PNode::FnPtr(sig, header) = self.ground_node(ty)? else {
            return Err(BuildError::Malformed { what: "an indirect AIR callee without a function pointer type" });
        };
        let (abi, nounwind) = Abi::from_typeck(header.abi)
            .ok_or(BuildError::UnsupportedSig { what: "an unsupported AIR function pointer ABI" })?;
        let variadic = header.c_variadic.then(|| {
            sig.len.checked_sub(1).ok_or(BuildError::Malformed { what: "a function pointer without a result type" })
        }).transpose()?;
        if variadic.is_some() && (abi != Abi::C || !nounwind) {
            return Err(BuildError::UnsupportedSig { what: "an unwinding or non-C variadic function pointer" });
        }
        Ok(CallAbi {
            conv: abi.lir_conv(),
            c_abi: !matches!(abi, Abi::Rust | Abi::RustCall | Abi::RustCold),
            variadic,
            nounwind,
        })
    }

    fn reference(&mut self, instance: Instance) -> u32 {
        let hash = crate::instance::hash_instance(instance);
        if let Some(index) = self.ref_slots.find_by(&self.refs, hash, |&row| row == instance) {
            return index as u32;
        }
        let reference = self.refs.len();
        self.refs.push(instance);
        self.ref_slots.record_push(&self.refs, reference, hash, |&row| {
            crate::instance::hash_instance(row)
        });
        reference as u32
    }

    fn ground_node(&self, ty: PTy) -> Result<PNode, BuildError> {
        self.layout_cx.ground.view().node(ty).map_err(|_| BuildError::Malformed {
            what: "an AIR type outside the ground table",
        })
    }

    fn object_principal(&self, ty: PTy) -> Result<Option<(ItemKey, List)>, BuildError> {
        let PNode::Dynamic(predicates) = self.ground_node(ty)? else {
            return Ok(None);
        };
        let view = self.layout_cx.ground.view();
        let first = view.list(predicates).ok().and_then(|list| list.first()).copied()
            .ok_or(BuildError::Malformed { what: "a trait object without ground predicates" })?;
        Ok(match self.ground_node(first)? {
            PNode::ExTrait(item, args) => Some((item, args)),
            _ => None,
        })
    }

    fn vtable_shape(&self, principal: ItemKey) -> Result<crate::vtable::Shape<'g>, BuildError> {
        crate::vtable::Shape::of(principal, |t| self.adts.object_trait(t), self.layout_cx.scratch)
            .map_err(|error| BuildError::Vtable { at: None, error })
    }

    fn vtable_offset(&self, slot: u32) -> Result<i32, BuildError> {
        let word = u64::from(crate::vtable::HEADER_WORDS) + u64::from(slot);
        i32::try_from(word * u64::from(self.layouts.ptr_bytes())).map_err(|_| BuildError::Malformed {
            what: "an AIR trait-object vtable slot past 2^31 bytes",
        })
    }

    fn dynamic_method(&mut self, instance: Instance) -> Result<Option<WitnessPlan>, BuildError> {
        let view = self.layout_cx.ground.view();
        let Some(&receiver) = view.list(instance.args).map_err(|_| BuildError::Malformed {
            what: "an AIR callee with invalid type arguments",
        })?.first() else {
            return Ok(None);
        };
        let Some((principal, _)) = self.object_principal(receiver)? else {
            return Ok(None);
        };
        let shape = self.vtable_shape(principal)?;
        if let Some((slot, by_value)) = shape.slot_info(instance.item) {
            if self.adts.using_caps(instance, self.layout_cx.ground)?.tracks_caller() {
                return Err(BuildError::TrackCaller {
                    expr: None,
                    item: instance.item,
                    why: "dynamic dispatch of a tracked method requires a vtable shim",
                    gap: None,
                });
            }
            return Ok(Some(WitnessPlan::Dynamic { method_offset: self.vtable_offset(slot)?, by_value }));
        }
        let traits = shape.prefix.iter().copied().chain(shape.words.iter().filter_map(|word| {
            match *word {
                crate::vtable::Word::Super { trait_, .. } => Some(trait_),
                crate::vtable::Word::Method { .. } => None,
            }
        }));
        for trait_ in traits {
            let object = self.adts.object_trait(trait_).ok_or(BuildError::Vtable {
                at: None,
                error: crate::vtable::VtableError::NoTrait(trait_),
            })?;
            if object.methods.iter().any(|method| method.item == instance.item) {
                return Err(BuildError::UnsupportedSig {
                    what: "a trait-object method without a vtable slot",
                });
            }
        }
        Ok(None)
    }

    fn record_vtable(&mut self, table: crate::vtable::VtableRef) -> Result<u32, BuildError> {
        let hash = crate::instance::hash_vtable_ref(table);
        let place = self.vtable_slots.find_by(&self.vtables, hash, |row| *row == table);
        let index = u32::try_from(place.unwrap_or(self.vtables.len())).map_err(|_| BuildError::Malformed {
            what: "an AIR function with more than 2^32 vtable references",
        })?;
        if place.is_none() {
            let new_idx = self.vtables.len();
            self.vtables.push(table);
            self.vtable_slots.record_push(&self.vtables, new_idx, hash, |&row| {
                crate::instance::hash_vtable_ref(row)
            });
        }
        Ok(index)
    }

    fn unsize_metadata(&mut self, from: PTy, to: PTy) -> Result<UnsizeMetadata, BuildError> {
        use crate::vtable::{AUTO_ONLY_PRINCIPAL, Upcast, VtableRef};

        match (self.ground_node(from)?, self.ground_node(to)?) {
            (PNode::Array(_, len), PNode::Slice(_)) => {
                let PNode::ConstValue { bits, .. } = self.ground_node(len)? else {
                    return Err(BuildError::Malformed { what: "an array unsizing without a ground length" });
                };
                Ok(UnsizeMetadata::Length(bits))
            }
            (PNode::Dynamic(_), PNode::Dynamic(_)) => {
                let Some((target, _)) = self.object_principal(to)? else {
                    return Ok(UnsizeMetadata::Upcast(None));
                };
                let (source, _) = self.object_principal(from)?.ok_or(BuildError::UnsupportedSig {
                    what: "a trait-object upcast from an object with no principal",
                })?;
                let offset = if target == source {
                    None
                } else {
                    match self.vtable_shape(source)?.upcast(target) {
                        Some(Upcast::Prefix) => None,
                        Some(Upcast::Load(slot)) => Some(self.vtable_offset(slot)?),
                        None => return Err(BuildError::Malformed {
                            what: "a trait-object upcast to a non-supertrait",
                        }),
                    }
                };
                Ok(UnsizeMetadata::Upcast(offset))
            }
            (_, PNode::Dynamic(_)) => {
                let (principal, args) = self.object_principal(to)?.unwrap_or((AUTO_ONLY_PRINCIPAL, List::EMPTY));
                let place = self.record_vtable(VtableRef { concrete: from, principal, args, slot_mask: None })?;
                Ok(UnsizeMetadata::Vtable(place))
            }
            _ => Err(BuildError::UnsupportedSig { what: "an AIR unsizing without slice or trait-object metadata" }),
        }
    }

    fn ground_unsize_pointer(
        &mut self, mut from: PTy, mut to: PTy,
    ) -> Result<(u64, u64, PTy, PTy), BuildError> {
        let mut source_fields = Vec::new_in(self.layouts.alloc());
        let mut dest_fields = Vec::new_in(self.layouts.alloc());
        let mut source_pointer = 0u64;
        let mut dest_pointer = 0u64;
        let mut in_pointee = false;
        self.unsize_copies.clear();
        for _ in 0..32 {
            let source = self.ground_node(from)?;
            let dest = self.ground_node(to)?;
            match (source, dest) {
                (PNode::Ref(_, a) | PNode::Ptr(_, a) | PNode::OutRef(a),
                 PNode::Ref(_, b) | PNode::Ptr(_, b) | PNode::OutRef(b)) if !in_pointee => {
                    (from, to) = (a, b);
                    in_pointee = true;
                }
                (PNode::Pat(a, x), PNode::Pat(b, y)) if !in_pointee && x == y => {
                    (from, to) = (a, b);
                }
                (PNode::Adt(a, _), PNode::Adt(b, _)) if a == b => {
                    let adt = self.adts.adt(a).ok_or(BuildError::NoAdt { adt: a })?;
                    if adt.kind != AdtKind::Struct {
                        return Err(BuildError::UnsupportedSig { what: "an AIR unsizing through a non-struct ADT" });
                    }
                    source_fields.clear();
                    dest_fields.clear();
                    let layout_error = crate::shims::layout_error;
                    let source_id = self.layouts.of(from, &mut self.layout_cx).map_err(layout_error)?;
                    let dest_id = self.layouts.of(to, &mut self.layout_cx).map_err(layout_error)?;
                    self.layouts.field_types(from, &mut self.layout_cx, &mut source_fields).map_err(layout_error)?;
                    self.layouts.field_types(to, &mut self.layout_cx, &mut dest_fields).map_err(layout_error)?;
                    if source_fields.len() != dest_fields.len() {
                        return Err(BuildError::Malformed { what: "an AIR unsizing with unequal struct field counts" });
                    }
                    if in_pointee {
                        (from, to) = source_fields.last().copied().zip(dest_fields.last().copied())
                            .ok_or(BuildError::Malformed { what: "an AIR unsizing through a struct without a tail" })?;
                        continue;
                    }
                    let mut unsized_field = None;
                    for (n, (&source, &dest)) in source_fields.iter().zip(dest_fields.iter()).enumerate() {
                        let source_size = self.layouts.of(source, &mut self.layout_cx).map(|id| self.layouts.get(id).size).map_err(layout_error)?;
                        let dest_size = self.layouts.of(dest, &mut self.layout_cx).map(|id| self.layouts.get(id).size).map_err(layout_error)?;
                        if source_size == 0 && dest_size == 0 {
                            continue;
                        }
                        let missing = || BuildError::Malformed { what: "an AIR unsizing without a struct field offset" };
                        let source_offset = self.layouts.field_offset(source_id, n as u32).ok_or_else(missing)?;
                        let dest_offset = self.layouts.field_offset(dest_id, n as u32).ok_or_else(missing)?;
                        if source == dest {
                            self.unsize_copies.push(UnsizeCopy {
                                source: source_pointer + source_offset,
                                dest: dest_pointer + dest_offset,
                                size: source_size,
                            });
                        } else if unsized_field.replace((source, dest, source_offset, dest_offset)).is_some() {
                            return Err(BuildError::UnsupportedSig {
                                what: "an AIR unsizing that changes more than one nonzero struct field",
                            });
                        }
                    }
                    let (source, dest, source_offset, dest_offset) = unsized_field
                        .ok_or(BuildError::Malformed { what: "an AIR unsizing without a changing struct field" })?;
                    (from, to) = (source, dest);
                    source_pointer += source_offset;
                    dest_pointer += dest_offset;
                }
                _ if in_pointee => return Ok((source_pointer, dest_pointer, from, to)),
                _ => return Err(BuildError::UnsupportedSig { what: "an AIR unsizing without a pointer field" }),
            }
        }
        Err(BuildError::UnsupportedSig { what: "an AIR unsizing beyond the struct nesting limit" })
    }

    fn ground_unsize(
        &mut self, from: PTy, to: PTy,
    ) -> Result<(u64, u64, UnsizeMetadata), BuildError> {
        let (source, dest, from, to) = self.ground_unsize_pointer(from, to)?;
        Ok((source, dest, self.unsize_metadata(from, to)?))
    }

    fn dynamic_receiver_layout(&mut self, wide: PTy) -> Result<(u64, Option<IndirectReceiver>), BuildError> {
        let layout_error = crate::shims::layout_error;
        let id = self.layouts.of(wide, &mut self.layout_cx).map_err(layout_error)?;
        let abi_ty = self.layouts.get(id).call_ty;
        let (wide, item, args) = match (self.ground_node(wide)?, self.ground_node(abi_ty)?) {
            (PNode::Adt(item, args), _) if self.adts.lang_adt(LangItem::OwnedBox) == Some(item) =>
                (wide, item, args),
            (_, PNode::Adt(item, args)) if self.adts.lang_adt(LangItem::OwnedBox) == Some(item) =>
                (abi_ty, item, args),
            (_, PNode::Ref(..) | PNode::Ptr(..) | PNode::OutRef(_)) => return Ok((0, None)),
            _ => return Err(BuildError::UnsupportedSig { what: "a dynamic receiver without a pointer ABI" }),
        };
        let malformed = |what| BuildError::Malformed { what };
        let full = |_| malformed("the dynamic receiver's ground type table is full");
        let unit = self.layout_cx.ground.intern(PNode::Tuple(List::EMPTY)).map_err(full)?;
        let view = self.layout_cx.ground.view();
        let args = view.list(args).map_err(|_| malformed("a boxed dynamic receiver with invalid type arguments"))?;
        let mut thin_args = Vec::new_in(self.layouts.alloc());
        thin_args.extend_from_slice(args);
        let pointee = thin_args.first_mut().ok_or_else(|| malformed("a boxed dynamic receiver without its pointee"))?;
        if !matches!(self.ground_node(*pointee)?, PNode::Dynamic(_)) {
            return Err(malformed("a boxed dynamic receiver without a trait-object pointee"));
        }
        *pointee = unit;
        let args = self.layout_cx.ground.intern_list(&thin_args).map_err(full)?;
        let thin = self.layout_cx.ground.intern(PNode::Adt(item, args)).map_err(full)?;
        let id = self.layouts.of(thin, &mut self.layout_cx).map_err(layout_error)?;
        let layout = *self.layouts.get(id);
        let (source, dest, _, _) = self.ground_unsize_pointer(thin, wide)?;
        let pass = layout.rust_pass(self.layout_cx.ground.view())
            .map_err(|why| layout_error(crate::layout::LayoutError { ty: thin, why }))?;
        let indirect = match pass {
            crate::abi::Pass::Scalar { ty: Ty::PTR, .. } => None,
            crate::abi::Pass::Ref => Some(IndirectReceiver {
                size: u32::try_from(layout.size)
                    .map_err(|_| malformed("a boxed dynamic receiver larger than a stack slot"))?,
                align: layout.align,
                pointer_offset: source,
            }),
            _ => return Err(BuildError::UnsupportedSig { what: "a boxed dynamic receiver without a thin pointer ABI" }),
        };
        Ok((dest, indirect))
    }

    fn field_rows(
        &mut self,
        id: LayoutId,
        first: usize,
        count: usize,
        owner: AirTy,
    ) -> Result<(), StageBError> {
        let end = first.checked_add(count).ok_or(StageBError::Layout { ty: owner })?;
        let field_types =
            self.field_types.get(first..end).ok_or(StageBError::Layout { ty: owner })?;
        self.fields.reserve(field_types.len());
        for (index, &ty) in field_types.iter().enumerate() {
            let field = self.ground_to_air.get(ty);
            let offset = self
                .layouts
                .field_offset(id, index as u32)
                .ok_or(StageBError::Layout { ty: owner })?;
            let bit = self.layouts.field_bit_layout(id, index as u32).map(|span| {
                blaze_air::lower_stage_b::BitFieldLayout {
                    bit_offset: span.bit_offset,
                    bit_width: span.bit_width,
                    signed: span.signed,
                }
            });
            self.fields.push(FieldLayout { ty: field, offset, bit });
        }
        Ok(())
    }

    fn lang_target(&mut self, name: &'static str, args: List) -> Result<DropTarget, BuildError> {
        let item = self.adts.lang_fn(name).ok_or(BuildError::NoLangFn { expr: None, name })?;
        let instance = Instance { item, args };
        // The synthesized drop glue calls any tracked destructor with its own
        // definition site. Its own entry signature is always untracked.
        let tracks_caller = name != "drop_in_place"
            && self.adts.using_caps(instance, self.layout_cx.ground)?.tracks_caller();
        Ok(DropTarget { reference: self.reference(instance), conv: Conv::C, tracks_caller })
    }

    fn ground_needs_drop(&mut self, ty: PTy) -> Result<bool, BuildError> {
        crate::drop_facts::needs_drop(
            ty,
            self.layout_cx.ground,
            self.layout_cx.facts,
            self.adts.lang_adt(LangItem::ManuallyDrop),
            &mut |ty, ground| self.adts.drop_impl(ty, ground),
            self.layout_cx.scratch,
        ).map_err(crate::shims::needs_drop_error)
    }

    fn drop_in_place_target(&mut self, ty: PTy) -> Result<DropTarget, BuildError> {
        let args = self.layout_cx.ground.intern_list(&[ty]).map_err(|_| {
            BuildError::Malformed { what: "the drop_in_place argument table is full" }
        })?;
        self.lang_target("drop_in_place", args)
    }

    fn untouched_field(
        &mut self, id: LayoutId, projection: DropProjection,
    ) -> Result<(PTy, u64), BuildError> {
        let malformed = |what| BuildError::Malformed { what };
        let mut owner = self.layouts.get(id).ty;
        while let PNode::Pat(base, _) = self.ground_node(owner)? {
            owner = base;
        }
        let (id, index) = if let Some(variant) = projection.variant {
            let PNode::Adt(item, _) = self.ground_node(owner)? else {
                return Err(malformed("an untouched enum field without an ADT"));
            };
            let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
            let fields = adt.variants.get(variant as usize)
                .filter(|_| adt.kind == AdtKind::Enum)
                .ok_or_else(|| malformed("an untouched enum field without its variant"))?.fields;
            let index = fields.start.checked_add(projection.field)
                .filter(|_| projection.field < fields.len)
                .ok_or_else(|| malformed("an untouched field outside its enum variant"))?;
            let id = self.layouts.variant(id, variant)
                .ok_or_else(|| malformed("an untouched enum field without its variant layout"))?;
            (id, index)
        } else {
            let index = if matches!(self.layouts.get(id).fields, Fields::Array { .. }) {
                // field_types lists an array's element type once.
                0
            } else {
                projection.field
            };
            (id, index)
        };
        // Variant layout offsets are already relative to the enum base.
        let offset = self.layouts.field_offset(id, projection.field)
            .ok_or_else(|| malformed("an untouched field without a layout offset"))?;
        self.field_types.clear();
        self.layouts.field_types(owner, &mut self.layout_cx, &mut self.field_types)
            .map_err(crate::shims::layout_error)?;
        let field = self.field_types.get(index as usize).copied()
            .ok_or_else(|| malformed("an untouched field without a ground type"))?;
        Ok((field, offset))
    }
}

impl<A: Allocator + Copy> LowerCx<'_, '_, '_, A> {
    fn target_intrinsic<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut Builder<B, S>,
        target: Target,
        request: StageBIntrinsic<'_>,
    ) -> Result<IntrinsicResult, StageBError> {
        let refuse = |operation| StageBError::Unsupported { statement: request.statement, operation };
        let args = request.inputs;
        let scalar = |i| match args.get(i).copied() {
            Some((_, IntrinsicValue::Scalar(value))) => Ok(value),
            _ => Err(refuse("a target intrinsic without its scalar operand")),
        };
        let arity = |expected| {
            if args.len() == expected { Ok(()) } else { Err(refuse("a target intrinsic with the wrong number of operands")) }
        };
        let result_ty = || request.result.ok_or_else(|| refuse("a target intrinsic without its result type"));
        let value = match target {
            Target::Aarch64Isb | Target::Aarch64Dmb | Target::Aarch64Dsb | Target::Aarch64Hint => {
                arity(1)?;
                target::build(builder, target, scalar(0)?).map_err(|error| {
                    self.failure = Some(error);
                    refuse("target intrinsic immediate")
                })?;
                IntrinsicValue::None
            }
            Target::X86Pause => {
                arity(0)?;
                target::build_pause(builder);
                IntrinsicValue::None
            }
            Target::X86Xgetbv => {
                arity(1)?;
                let value = target::build_xgetbv(builder, scalar(0)?).map_err(|error| {
                    self.failure = Some(error);
                    refuse("xgetbv operand type")
                })?;
                IntrinsicValue::Scalar(value)
            }
            Target::Crc32(which) => {
                arity(2)?;
                let crc = scalar(0)?;
                let data = scalar(1)?;
                if builder.ty(crc) != which.crc_ty() || builder.ty(data) != which.data_ty() {
                    return Err(refuse("CRC32 operand types"));
                }
                IntrinsicValue::Scalar(target::crc32::build(builder, which, crc, data))
            }
            Target::X86Pshufb128 | Target::X86Pshufb256 => {
                arity(2)?;
                let bytes = if target == Target::X86Pshufb128 { 16 } else { 32 };
                let vector = Ty::vector(blaze_lir::Scalar::I8, bytes)
                    .ok_or_else(|| refuse("a pshufb vector width"))?;
                let a = self.load_target_vector(builder, args[0], vector)?;
                let b = self.load_target_vector(builder, args[1], vector)?;
                let value = target::build_x86_pshufb(builder, target, vector, a, b);
                self.store_target_vector(builder, result_ty()?, value)?
            }
            Target::Float(call) => {
                arity(call.func.arity())?;
                let elem = call.shape.elem();
                let op = call.func.op();
                let emit = |builder: &mut Builder<B, S>, values: &[Ssa]| match values {
                    &[a] => builder.unary(op, Flags::NONE, a),
                    &[a, b] => builder.binary(op, Flags::NONE, a, b),
                    &[a, b, c] => builder.ternary(op, Flags::NONE, a, b, c),
                    _ => unreachable!("float intrinsic arity checked"),
                };
                let mut operands = [Ssa(0); 3];
                if let Some(lanes) = call.shape.lanes() {
                    let stride = call.shape.stride();
                    let bytes = lanes * stride;
                    let mut addresses = [(Ssa(0), 0); 3];
                    for (&arg, address) in args.iter().zip(&mut addresses) {
                        *address = self.target_place(arg, bytes)?;
                    }
                    let (dest, align) = self.target_temp(builder, result_ty()?, bytes)?;
                    for lane in 0..lanes {
                        let offset = (lane * stride) as i32;
                        for (&(addr, align), value) in addresses[..args.len()].iter().zip(&mut operands) {
                            *value = builder.load(elem, Flags::NONE, addr, offset, MemAttrs::aligned(align.min(stride.trailing_zeros() as u8)));
                        }
                        let value = emit(builder, &operands[..args.len()]);
                        builder.store(Flags::NONE, value, dest, offset, MemAttrs::aligned(align.min(stride.trailing_zeros() as u8)));
                    }
                    IntrinsicValue::At(dest)
                } else {
                    for (i, operand) in operands[..args.len()].iter_mut().enumerate() {
                        *operand = scalar(i)?;
                        if builder.ty(*operand) != elem {
                            return Err(refuse("a target float intrinsic operand type"));
                        }
                    }
                    IntrinsicValue::Scalar(emit(builder, &operands[..args.len()]))
                }
            }
            Target::Neon(call) => {
                let shapes = call.operands();
                let count = if call.is_scalar() { 1 } else { shapes.len() };
                let max = call.shift_imm_max();
                arity(count + usize::from(max.is_some()))?;
                let mut operands = [Ssa(0); 6];
                if call.is_scalar() {
                    operands[0] = scalar(0)?;
                    if builder.ty(operands[0]) != Ty::I64 {
                        return Err(refuse("a scalar NEON intrinsic operand type"));
                    }
                } else {
                    for ((&arg, shape), operand) in args.iter().zip(shapes).zip(&mut operands) {
                        *operand = self.load_target_vector(builder, arg, shape.ty())?;
                    }
                }
                let shift = match max {
                    Some(max) => target::neon::shift_amount(builder, scalar(count)?, max).map_err(|e| refuse(e.why()))?,
                    None => 0,
                };
                let value = target::neon::build(builder, call, &operands[..count], shift)
                    .ok_or_else(|| refuse("a malformed NEON intrinsic"))?;
                if call.is_scalar() { IntrinsicValue::Scalar(value) } else { self.store_target_vector(builder, result_ty()?, value)? }
            }
            Target::Sha3(call) => {
                let count = call.vectors();
                arity(count + usize::from(call.takes_imm()))?;
                let mut operands = [Ssa(0); 3];
                for (&arg, operand) in args[..count].iter().zip(&mut operands) {
                    *operand = self.load_target_vector(builder, arg, call.shape().ty())?;
                }
                let rotate = if call.takes_imm() {
                    target::sha3::rotate_amount(builder, scalar(count)?).map_err(|e| refuse(e.why()))?
                } else { 0 };
                let value = target::sha3::build(builder, call, &operands[..count], rotate)
                    .ok_or_else(|| refuse("a malformed SHA3 intrinsic"))?;
                self.store_target_vector(builder, result_ty()?, value)?
            }
            Target::Sha2(call) => {
                let count = call.vectors();
                arity(count)?;
                let mut operands = [Ssa(0); 3];
                for (&arg, operand) in args.iter().zip(&mut operands) {
                    *operand = self.load_target_vector(builder, arg, call.shape().ty())?;
                }
                let value = target::sha2::build(builder, call, &operands[..count])
                    .ok_or_else(|| refuse("a malformed SHA2 intrinsic"))?;
                self.store_target_vector(builder, result_ty()?, value)?
            }
            Target::Pmull(which) => {
                arity(2)?;
                let (dest, align) = self.target_temp(builder, result_ty()?, 16)?;
                match which {
                    target::pmull::PmullFn::Pmull64 => {
                        let a = scalar(0)?;
                        let b = scalar(1)?;
                        if builder.ty(a) != Ty::I64 || builder.ty(b) != Ty::I64 {
                            return Err(refuse("pmull64 operand types"));
                        }
                        let (lo, hi) = target::pmull::build_pmull64(builder, a, b);
                        let attrs = MemAttrs::aligned(align.min(3));
                        builder.store(Flags::NONE, lo, dest, 0, attrs);
                        builder.store(Flags::NONE, hi, dest, 8, attrs);
                    }
                    target::pmull::PmullFn::PmullV8I16 => {
                        let (a, _) = self.target_place(args[0], 8)?;
                        let (b, _) = self.target_place(args[1], 8)?;
                        for lane in 0..8 {
                            let left = builder.load(Ty::I8, Flags::NONE, a, lane, MemAttrs::default());
                            let right = builder.load(Ty::I8, Flags::NONE, b, lane, MemAttrs::default());
                            let value = target::pmull::build_pmull8(builder, left, right);
                            builder.store(Flags::NONE, value, dest, lane * 2, MemAttrs::aligned(align.min(1)));
                        }
                    }
                }
                IntrinsicValue::At(dest)
            }
        };
        Ok(IntrinsicResult::Value(value))
    }

    fn target_place(&mut self, arg: (AirTy, IntrinsicValue), size: u64) -> Result<(Ssa, u8), StageBError> {
        let (ty, value) = arg;
        let id = self.layout_id(ty)?;
        let layout = self.layouts.get(id);
        match value {
            IntrinsicValue::At(addr) if layout.size == size => Ok((addr, layout.align)),
            _ => Err(StageBError::Layout { ty }),
        }
    }

    fn target_temp<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, ty: AirTy, size: u64,
    ) -> Result<(Ssa, u8), StageBError> {
        let id = self.layout_id(ty)?;
        let layout = self.layouts.get(id);
        if layout.size != size {
            return Err(StageBError::Layout { ty });
        }
        let size = u32::try_from(size).map_err(|_| StageBError::Layout { ty })?;
        let slot = builder.slot(size, layout.align, blaze_lir::func::SlotKind::Temp);
        Ok((builder.slot_addr(slot), layout.align))
    }

    fn load_target_vector<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, arg: (AirTy, IntrinsicValue), vector: Ty,
    ) -> Result<Ssa, StageBError> {
        let (addr, align) = self.target_place(arg, u64::from(vector.bits(builder.ptr_bits()) / 8))?;
        Ok(builder.load(vector, Flags::NONE, addr, 0, MemAttrs::aligned(align)))
    }

    fn store_target_vector<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, ty: AirTy, value: Ssa,
    ) -> Result<IntrinsicValue, StageBError> {
        let size = u64::from(builder.ty(value).bits(builder.ptr_bits()) / 8);
        let (addr, align) = self.target_temp(builder, ty, size)?;
        builder.store(Flags::NONE, value, addr, 0, MemAttrs::aligned(align));
        Ok(IntrinsicValue::At(addr))
    }
}

fn operand_ty(body: AirBodyView<'_>, operand: Operand) -> AirTy {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => body.places[place.index()].ty,
        Operand::Const(value) => body.consts[value.index()].ty,
    }
}

const CALL_PASS_COLUMNS: usize = 1 + Conv::ALL.len();

fn call_pass_column(abi: CallAbi) -> usize {
    // Rust pass classification only reads the layout. C classification also
    // reads the convention, including the distinction between C and AAPCS.
    if abi.c_abi { 1 + abi.conv as usize } else { 0 }
}

fn caller_location_error(statement: u32) -> StageBError {
    StageBError::Unsupported { statement, operation: "caller location" }
}

impl<A: Allocator + Copy> StageBLowerCx for LowerCx<'_, '_, '_, A> {
    fn entry_abi(&mut self, conv: Conv) -> Result<CallAbi, StageBError> {
        let Some(entry) = self.entry else { return Ok(CallAbi::rust(conv)) };
        self.item_abi(entry.item).map_err(|why| {
            self.failure = Some(why);
            StageBError::Unsupported { statement: 0, operation: "AIR entry calling convention" }
        })
    }

    fn callee_abi(&mut self, callee: CalleeId, conv: Conv) -> Result<CallAbi, StageBError> {
        let answer = match self.callees.get(callee.index()).copied() {
            Some(CalleeTarget::Direct(instance)) => self.item_abi(instance.item),
            Some(CalleeTarget::Indirect) => match self.body.view().callees[callee.index()] {
                Callee::Value(value) => self.pointer_abi(value),
                _ => Ok(CallAbi::rust(conv)),
            },
            Some(CalleeTarget::WitnessSlot { .. }) | None => Ok(CallAbi::rust(conv)),
        };
        answer.map_err(|why| {
            self.failure = Some(why);
            StageBError::Witness { callee }
        })
    }

    fn call_pass(&mut self, ty: AirTy, _: &PortableTys, abi: CallAbi) -> Result<CallPass, StageBError> {
        use crate::abi::Pass;

        let error = || StageBError::Layout { ty };
        let id = self.layout_id(ty)?;
        let layout = *self.layouts.get(id);
        let pass = if abi.c_abi {
            let alloc = *self.refs.allocator();
            crate::cabi::pass_of(&mut self.layouts, layout.ty, &mut self.layout_cx, alloc, abi.conv, None)
        } else {
            layout.rust_pass(self.layout_cx.ground.view())
                .map_err(|why| crate::shims::layout_error(crate::layout::LayoutError { ty: layout.ty, why }))
        };
        let pass = pass.map_err(|why| {
            self.failure = Some(why);
            error()
        })?;
        Ok(match pass {
            Pass::Ignore => CallPass::Ignore,
            Pass::Scalar { ty, ext, agg } => CallPass::Scalar { ty, ext, aggregate: agg },
            Pass::Wide { metadata } => CallPass::Wide(metadata),
            Pass::Ref => CallPass::Indirect,
            Pass::Memory { size, align } => CallPass::Memory { size, align },
            Pass::Words { size } if size <= 8 => CallPass::Word(size as u8),
            Pass::Words { size } => CallPass::Pair {
                first: Ty::I64, second: Ty::I64, second_offset: 8, last_bytes: Some((size - 8) as u8),
            },
            Pass::Hfa { ty, count } => CallPass::Hfa { ty, count, stride: Pass::hfa_elem_bytes(ty) as u8 },
        })
    }

    fn unsize_plan(&mut self, from: AirTy, to: AirTy) -> Result<UnsizePlan<'_>, StageBError> {
        let error = || StageBError::Layout { ty: to };
        let source = self.ground_ty(from).ok_or_else(error)?;
        let target = self.ground_ty(to).ok_or_else(error)?;
        let (source_pointer, dest_pointer, metadata) = self.ground_unsize(source, target).map_err(|why| {
            self.failure = Some(why);
            error()
        })?;
        Ok(UnsizePlan { source_pointer, dest_pointer, metadata, copies: &self.unsize_copies })
    }

    fn entry_attrs(&self) -> FnAttrs {
        self.entry.map_or(FnAttrs::default(), |entry| {
            let item = if entry.item == crate::MONO_OUTLINE_ITEM { self.owner } else { entry.item };
            self.adts.fn_attrs(item)
        })
    }

    fn entry_tracks_caller(&self) -> bool {
        self.entry_caps.tracks_caller()
    }

    fn entry_witnesses(&self) -> u32 {
        self.witness_params
    }

    fn call_tracks_caller(&mut self, callee: CalleeId) -> Result<bool, StageBError> {
        let CalleeTarget::Direct(instance) = self.callees[callee.index()] else { return Ok(false); };
        if self.adts.lang_fn("drop_in_place") == Some(instance.item) {
            return Ok(false);
        }
        self.adts.using_caps(instance, self.layout_cx.ground)
            .map(UsingCapQuery::tracks_caller)
            .map_err(|error| {
                self.failure = Some(error);
                StageBError::Witness { callee }
            })
    }

    fn caller_location_at<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        statement: u32,
    ) -> Result<blaze_lir::Value, StageBError> {
        let (layout, site) = self.caller_location_fact(statement)?;
        self.emit_caller_location(builder, statement, layout, site)
    }

    fn reify_function(&mut self, ty: AirTy) -> Result<u32, StageBError> {
        let bad = || StageBError::Layout { ty };
        let ground = self.ground_ty(ty).ok_or_else(bad)?;
        let node = self.layout_cx.ground.view().node(ground).map_err(|_| bad())?;
        let result = (|| {
            let instance = match node {
                PNode::FnDef(item, args) => self.reify_target(Instance { item, args })?,
                PNode::Closure { owner, ordinal, .. } => {
                    let facts = self.adts.facts().closure(owner, ordinal)
                        .ok_or(BuildError::ClosureOwnerUnchecked { owner, ordinal })?;
                    if !matches!(facts.types.node(facts.env), Ok(PNode::Tuple(fields)) if fields.len == 0) {
                        return Err(BuildError::UnsupportedSig {
                            what: "a closure with captures coerced to a fn pointer",
                        });
                    }
                    crate::instance::closure_method_instance(
                        ground, crate::FnTrait::FnOnce, self.layout_cx.ground,
                        self.adts, self.layout_cx.scratch,
                    )?
                }
                _ => return Err(BuildError::Malformed { what: "a function pointer coercion without a function or closure" }),
            };
            Ok(self.reference(instance))
        })();
        result.map_err(|error| {
            self.failure = Some(error);
            StageBError::Layout { ty }
        })
    }

    fn scalar_constant(&mut self, constant: ConstId) -> Result<u128, StageBError> {
        let missing = || StageBError::MissingScalarConstant { constant };
        let body = self.body;
        let row = *body.view().consts.get(constant.index()).ok_or_else(missing)?;
        if let ConstKind::Scalar { bits } = row.kind {
            return Ok(bits);
        }
        let id = self.layout_id(row.ty)?;
        let layout = self.storage(id, row.ty)?;
        if !const_data::scalar_layout(layout.size, layout.kind) || layout.size > 16 {
            return Err(missing());
        }
        self.evaluated_scalar(row, layout.size as usize).map_err(|error| {
            self.failure = Some(error);
            missing()
        })
    }

    fn constant_address<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut Builder<B, S>,
        constant: ConstId,
    ) -> Result<Ssa, StageBError> {
        let body = self.body.view();
        let missing = || StageBError::MissingConstantData { constant };
        let row = *body.consts.get(constant.index()).ok_or_else(missing)?;
        if let ConstKind::StaticAddr(id) = row.kind
            && body.refs.get(id.index()).ok_or_else(missing)?.flags
                & blaze_air::tys::ref_flags::IS_THREAD_LOCAL != 0
        {
            let item = *self.air_refs.get(id.index()).ok_or_else(missing)?;
            let hash = crate::instance::hash_item_key(item);
            let existing = self.thread_local_slots.find_by(&self.thread_locals, hash, |&key| key == item);
            let place = u32::try_from(existing.unwrap_or(self.thread_locals.len())).map_err(|_| missing())?;
            if existing.is_none() {
                let new_idx = self.thread_locals.len();
                self.thread_locals.push(item);
                self.thread_local_slots.record_push(&self.thread_locals, new_idx, hash, |&key| {
                    crate::instance::hash_item_key(key)
                });
            }
            let reference = builder.reference(RefKind::Tls, place);
            return Ok(builder.tls_addr(reference));
        }
        self.emit_const_address(builder, constant, row)
    }

    fn asm_vector_type(&mut self, ty: AirTy) -> Result<Ty, StageBError> {
        let error = || StageBError::Layout { ty };
        let ground = self.ground_ty(ty).ok_or_else(error)?;
        let lanes = self.layouts.lanes(ground, &mut self.layout_cx).map_err(|_| error())?
            .ok_or_else(error)?;
        let elem = crate::intrinsics::lir(lanes.elem).0.elem();
        Ty::vector(elem, u32::try_from(lanes.count).map_err(|_| error())?).ok_or_else(error)
    }

    fn inline_asm<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        asm: StageBAsm<'_>,
    ) -> Result<blaze_lir::Value, StageBError> {
        let StageBAsm { tables, descriptor, arch, inputs, outputs, statement, has_next, unwind } = asm;
        let unsupported = |operation| StageBError::Unsupported { statement, operation };
        let row = *tables
            .asms
            .get(descriptor as usize)
            .ok_or_else(|| unsupported("inline assembly without a descriptor"))?;
        if row.options & AsmRec::MAY_UNWIND != 0 || unwind != Unwind::Unreachable {
            return Err(unsupported("inline assembly with an unwind edge"));
        }
        if (row.options & AsmRec::NORETURN != 0) == has_next {
            return Err(unsupported("inline assembly with inconsistent noreturn control flow"));
        }
        let text = |first: u32, len: u32| {
            core::str::from_utf8(asm_rows(tables.asm_text, first, len)?).ok()
        };
        let template = asm_rows(tables.asm_pieces, row.pieces_first, row.pieces_len)
            .ok_or_else(|| unsupported("inline assembly template range"))?;
        let mut constants = Vec::new_in(self.layout_cx.scratch);
        for piece in template.iter().filter(|piece| piece.kind == ASM_CONST_PIECE) {
            let bits = self.scalar_constant(ConstId(piece.a))?;
            constants.push(asm_decimal(bits, piece.b).ok_or_else(|| unsupported("inline assembly constant format"))?);
        }
        let mut constants = constants.iter();
        let mut pieces = Vec::new_in(self.layout_cx.scratch);
        for &piece in template {
            pieces.push(match piece.kind {
                AsmPieceRec::TEXT => AsmPiece::Text(
                    text(piece.a, piece.b)
                        .ok_or_else(|| unsupported("inline assembly template text"))?,
                ),
                ASM_CONST_PIECE => {
                    let (bytes, start) = constants.next().ok_or_else(|| unsupported("inline assembly constant"))?;
                    AsmPiece::Text(core::str::from_utf8(&bytes[*start..])
                        .map_err(|_| unsupported("inline assembly constant text"))?)
                }
                AsmPieceRec::OPERAND if piece.a < row.operands_len => AsmPiece::Operand {
                    index: piece.a,
                    modifier: if piece.b == 0 {
                        None
                    } else {
                        Some(
                            char::from_u32(piece.b)
                                .ok_or_else(|| unsupported("inline assembly modifier"))?,
                        )
                    },
                },
                _ => return Err(unsupported("inline assembly template operand")),
            });
        }
        let mut operands = Vec::new_in(self.layout_cx.scratch);
        let mut members = Vec::new_in(self.layout_cx.scratch);
        let mut input_types = inputs.iter().map(|&value| builder.ty(value));
        let mut output_types = outputs.iter().copied();
        let x86_64 = arch == AsmArch::X86_64;
        for &operand in asm_rows(tables.asm_operands, row.operands_first, row.operands_len)
            .ok_or_else(|| unsupported("inline assembly operand descriptor range"))?
        {
            let kind = AsmOperandKind::from_byte(operand.kind)
                .filter(|kind| *kind != AsmOperandKind::Label)
                .ok_or_else(|| unsupported("inline assembly operand kind"))?;
            let reg_kind = match operand.class {
                0 => RegKind::Reg,
                1 => RegKind::Class,
                _ => return Err(unsupported("inline assembly register kind")),
            };
            let reg = text(operand.reg_first, operand.reg_len)
                .ok_or_else(|| unsupported("inline assembly register"))?;
            let input = if kind.takes() {
                Some(input_types.next().ok_or_else(|| unsupported("inline assembly input count"))?)
            } else { None };
            if kind.gives() {
                let dest = output_types.next().ok_or_else(|| unsupported("inline assembly output count"))?;
                let ty = match dest.or(input) {
                    Some(ty) => ty,
                    None => match crate::asm_discard::discarded(x86_64, reg, reg_kind) {
                        Some(crate::asm_discard::Discarded::Word) => Ty::I64,
                        Some(crate::asm_discard::Discarded::Vector) => Ty::vector(blaze_lir::Scalar::I64, 2)
                            .ok_or_else(|| unsupported("inline assembly discarded vector type"))?,
                        None => return Err(unsupported("inline assembly discarded register")),
                    },
                };
                members.push(ty);
            }
            operands.push(AsmOperand {
                kind,
                reg_kind,
                reg,
                aux: operand.aux,
            });
        }
        if input_types.next().is_some() || output_types.next().is_some() {
            return Err(unsupported("inline assembly operand count"));
        }
        for operand in operands.iter_mut().filter(|operand| operand.kind == AsmOperandKind::Sym) {
            let reference = tables.refs.get(operand.aux as usize)
                .ok_or_else(|| unsupported("inline assembly symbol reference"))?;
            let place = reference.place as usize;
            operand.aux = match RefKind::from_word(reference.kind) {
                Some(RefKind::Func) => {
                    let Some(CalleeTarget::Direct(instance)) = self.callees.get(place).copied() else {
                        return Err(unsupported("inline assembly function symbol"));
                    };
                    builder.reference(RefKind::Func, self.reference(instance)).0
                }
                Some(RefKind::Static) => {
                    return Err(unsupported("inline assembly `sym` targeting a static"));
                }
                _ => return Err(unsupported("inline assembly symbol kind")),
            };
        }
        let clobbers = text(row.clobbers_first, row.clobbers_len)
            .ok_or_else(|| unsupported("inline assembly clobber list"))?;
        let id = builder.asm_block(&pieces, &operands, row.options, clobbers);
        let ty = match members.as_slice() {
            [] => Ty::NONE,
            &[one] => one,
            many => builder.compound(many),
        };
        Ok(builder.asm(id, ty, inputs))
    }

    fn va_start<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        ty: AirTy,
        dest: Option<blaze_lir::Value>,
    ) -> Result<Option<blaze_lir::Value>, StageBError> {
        use blaze_lir::builder::{MemAttrs, Param, Variadic};
        let id = self.layout_id(ty)?;
        let layout = *self.layouts.get(id);
        match intrinsics::va_list_kind(layout) {
            Some(VaListKind::Ptr) => {
                let sig = builder.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
                let id = builder.intrinsic("blaze.va_start", sig);
                let value = builder.target_intrinsic(id, &[]);
                if let Some(dest) = dest {
                    builder.store(blaze_lir::Flags::NONE, value, dest, 0, MemAttrs::aligned(layout.align));
                    Ok(None)
                } else {
                    Ok(Some(value))
                }
            }
            Some(kind @ (VaListKind::Aapcs64 | VaListKind::SysV64)) => {
                let dest = dest.ok_or(StageBError::Layout { ty })?;
                let start = kind.place_start().ok_or(StageBError::Layout { ty })?;
                let sig = builder.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
                let id = builder.intrinsic(start, sig);
                builder.target_intrinsic(id, &[dest]);
                Ok(None)
            }
            None => Err(StageBError::Layout { ty }),
        }
    }

    fn intrinsic<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        request: StageBIntrinsic<'_>,
    ) -> Result<IntrinsicResult, StageBError> {
        let refuse = |operation| StageBError::Unsupported { statement: request.statement, operation };
        let body = self.body;
        let Callee::Intrinsic { item, args } = body.view().callees[request.callee.index()] else {
            return Err(refuse("an AIR intrinsic call without an intrinsic callee"));
        };
        let item = *self.air_refs.get(item.index()).ok_or_else(|| refuse("an AIR intrinsic without an item"))?;
        let which = match self.adts.intrinsic(item) {
            Some(crate::Intrinsic::Table(which)) => which,
            Some(crate::Intrinsic::Target(target)) => return self.target_intrinsic(builder, target, request),
            None => return Err(refuse("an AIR intrinsic without an intrinsic table entry")),
        };
        if which == Which::CallerLocation {
            let value = match request.inherited {
                Some(value) => value,
                None => self.caller_location_at(builder, request.statement)?,
            };
            return Ok(IntrinsicResult::Value(IntrinsicValue::Scalar(value)));
        }
        if which == Which::CatchUnwind {
            let unwind = self.adts.panic() != crate::Panic::Abort;
            if unwind && self.coroutine.is_some() {
                return Err(refuse("catch_unwind in a coroutine with unwind enabled"));
            }
            let result = request.result
                .ok_or_else(|| refuse("catch_unwind without a result type"))?;
            let result = match self.storage_layout(result, body.tys())?.kind {
                LayoutKind::Scalar(result @ (Ty::I1 | Ty::I32)) => result,
                _ => return Err(refuse("catch_unwind with an invalid result type")),
            };
            return request.catch_unwind(builder, unwind, result);
        }

        let mut type_args = body.tys().view().list(args)
            .ok_or_else(|| refuse("an AIR intrinsic's generic arguments past the type table"))?;
        let scratch = self.layout_cx.scratch;
        let mut generics = Vec::with_capacity_in(type_args.len(), scratch);
        let first = type_args.next();
        if let Some(check) = intrinsics::validity::Check::of(which) {
            let Some(ty) = first.filter(|_| type_args.len() == 0 && request.inputs.is_empty()) else {
                return Err(refuse("a validity assertion requires one type argument and no operands"));
            };
            let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
            let permitted = intrinsics::validity::permits(check, ground, &mut self.layouts, &mut self.layout_cx)
                .map_err(|error| {
                    self.failure = Some(crate::shims::layout_error(error));
                    StageBError::Layout { ty }
                })?;
            if permitted {
                return Ok(IntrinsicResult::Value(IntrinsicValue::None));
            }
            let names = self.adts.type_names().ok_or_else(|| refuse("a validity assertion without type names"))?;
            let name = crate::type_name::type_name_text(self.layout_cx.ground.view(), ground, names, self.layouts.alloc())
                .map_err(|error| refuse(error.what()))?;
            let (before, after) = check.message();
            let mut message = Vec::new_in(scratch);
            for part in [before, name.as_str(), after] {
                message.extend_from_slice(part.as_bytes());
            }
            let target = self.lang_target("panic_nounwind", List::EMPTY).map_err(|error| {
                self.failure = Some(error);
                refuse("a validity assertion without panic_nounwind")
            })?;
            let word = builder.usize_ty();
            let bytes = builder.ptr_bits() / 8;
            let align = bytes.trailing_zeros() as u8;
            let data = builder.data(&message, 0, &[]);
            let data = builder.data_addr(data);
            let len = builder.iconst(word, message.len() as u128);
            let slot = builder.slot(bytes * 2, align, blaze_lir::func::SlotKind::Temp);
            let arg = builder.slot_addr(slot);
            builder.store(Flags::NONE, data, arg, 0, MemAttrs::aligned(align));
            builder.store(Flags::NONE, len, arg, bytes as i32, MemAttrs::aligned(align));
            let mut values = [arg; 2];
            let count = if target.tracks_caller {
                values[1] = match request.inherited {
                    Some(value) => value,
                    None => self.caller_location_at(builder, request.statement)?,
                };
                2
            } else {
                1
            };
            let sig = builder.sig(target.conv, Variadic::No, &[Param::of(Ty::PTR); 2][..count], &[]);
            let reference = builder.reference(RefKind::Func, target.reference);
            builder.call(Flags::NONE, reference, sig, &values[..count]);
            builder.unreachable();
            return Ok(IntrinsicResult::Diverges);
        }
        for arg in first.into_iter().chain(type_args) {
            let ground = self.ground_ty(arg).ok_or(StageBError::Layout { ty: arg })?;
            let view = self.layout_cx.ground.view();
            let arg = match view.node(ground).map_err(|_| StageBError::Layout { ty: arg })? {
                PNode::ConstValue { ty, bits } => match view.node(ty).map_err(|_| StageBError::Layout { ty: arg })? {
                    PNode::Bool | PNode::Int(_) | PNode::Uint(_) | PNode::Char => GenericArg::Const(bits),
                    PNode::Adt(..) => {
                        let variant = u32::try_from(bits).map_err(|_| refuse("an intrinsic enum const argument beyond the variant table"))?;
                        let id = self.layouts.of(ty, &mut self.layout_cx).map_err(|error| {
                            self.failure = Some(crate::shims::layout_error(error));
                            StageBError::Layout { ty: arg }
                        })?;
                        let discriminant = self.layouts.discriminant(id, variant)
                            .ok_or_else(|| refuse("an intrinsic const argument without an enum discriminant"))?;
                        GenericArg::Const(discriminant as u128)
                    }
                    _ => return Err(refuse("an intrinsic const argument outside integers, bool, char and enums")),
                },
                PNode::ConstParam(_) => return Err(refuse("an ungrounded intrinsic const argument")),
                PNode::Foreign(item) if which == Which::NeedsDrop
                    && crate::vtable::witness_byval_param_index(item).is_some() =>
                {
                    return Err(refuse("needs_drop requires a concrete type"));
                }
                _ => GenericArg::Ty(ground),
            };
            generics.push(arg);
        }

        let mut args = Vec::with_capacity_in(request.inputs.len(), scratch);
        let mut va_list = VaListKind::Ptr;
        for (i, &(ty, value)) in request.inputs.iter().enumerate() {
            let layout = self.layout_id(ty)?;
            let layout = *self.layouts.get(layout);
            if i == 0 && which == Which::VaArg {
                let PNode::Ref(_, pointee) = self.layout_cx.ground.view().node(layout.ty)
                    .map_err(|_| StageBError::Layout { ty })? else {
                    return Err(refuse("a va_arg receiver other than &mut VaList"));
                };
                let id = self.layouts.of(pointee, &mut self.layout_cx).map_err(|error| {
                    self.failure = Some(crate::shims::layout_error(error));
                    StageBError::Layout { ty }
                })?;
                va_list = intrinsics::va_list_kind(*self.layouts.get(id))
                    .ok_or_else(|| refuse("an unsupported VaList layout"))?;
            }
            let arg = match value {
                IntrinsicValue::None => Arg::None,
                IntrinsicValue::Scalar(value) if builder.ty(value) == Ty::I1 => {
                    Arg::Scalar(intrinsics::resize_in(builder, value, Ty::I8, false))
                }
                IntrinsicValue::Scalar(value) => Arg::Scalar(value),
                IntrinsicValue::At(address) => match layout.scalar {
                    Some(scalar) => Arg::Scalar(builder.load(
                        intrinsics::lir(scalar.prim).0, blaze_lir::Flags::NONE, address, 0,
                        blaze_lir::builder::MemAttrs::aligned(layout.align),
                    )),
                    None => Arg::Place(address),
                },
            };
            args.push(arg);
        }

        let ret = match request.result {
            Some(ty) => self.ground_ty(ty).ok_or(StageBError::Layout { ty })?,
            None => self.layout_cx.ground.intern(if request.diverges { PNode::Never } else { PNode::Tuple(List::EMPTY) })
                .map_err(|_| refuse("an intrinsic result outside the ground type table"))?,
        };
        let call = Call { which, generics: &generics, args: &args, ret, site: None };
        let answer = match (which, first) {
            (Which::NeedsDrop, Some(ty)) => match self.needs_drop(ty, body.tys()) {
                NeedsDrop::Yes | NeedsDrop::DropWithBumpElidable => true,
                NeedsDrop::No => false,
                NeedsDrop::MaybePoly => return Err(refuse("needs_drop requires a concrete type")),
            },
            _ => false,
        };
        let adts = self.adts;
        let mut cx = IntrinsicCx {
            layouts: &mut self.layouts,
            cx: &mut self.layout_cx,
            needs_drop: &|_| answer,
            ub_checks: adts.ub_checks(),
            overflow_checks: adts.overflow_checks(),
            va_list,
        };
        let out = intrinsics::build(builder, &call, &mut cx).map_err(|error| match error {
            IntrinsicError::Shape { why, .. } | IntrinsicError::Unsupported { why, .. } => refuse(why),
            IntrinsicError::Layout(error) => {
                self.failure = Some(crate::shims::layout_error(error));
                refuse("intrinsic layout")
            }
        })?;
        Ok(match out {
            Out::None => IntrinsicResult::Value(IntrinsicValue::None),
            Out::Scalar(value) => IntrinsicResult::Value(IntrinsicValue::Scalar(value)),
            Out::At(addr) => IntrinsicResult::Value(IntrinsicValue::At(addr)),
            Out::Diverges => IntrinsicResult::Diverges,
            Out::Pair(a, b) => {
                let ty = request.result.ok_or_else(|| refuse("an intrinsic pair without a result type"))?;
                let id = self.layout_id(ty)?;
                let first = self.layouts.field_offset(id, 0).ok_or(StageBError::Layout { ty })?;
                let second = self.layouts.field_offset(id, 1).ok_or(StageBError::Layout { ty })?;
                IntrinsicResult::Pair([(first, a), (second, b)])
            }
        })
    }

    fn storage_layout(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        let id = self.layout_id(ty)?;
        self.storage(id, ty)
    }

    fn box_pointer_offset(&mut self, ty: AirTy) -> Result<u64, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
        self.ground_box_pointer_offset(ground, ty)
    }

    fn dynamic_receiver_plan(&mut self, ty: AirTy) -> Result<DynamicReceiverPlan<'_>, StageBError> {
        let error = || StageBError::Layout { ty };
        let ground = self.ground_ty(ty).ok_or_else(error)?;
        let (wide_pointer_offset, indirect) = self.dynamic_receiver_layout(ground).map_err(|why| {
            self.failure = Some(why);
            error()
        })?;
        let copies = if indirect.is_some() { self.unsize_copies.as_slice() } else { &[] };
        Ok(DynamicReceiverPlan { wide_pointer_offset, indirect, copies })
    }

    fn dyn_tail_offset<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, ty: AirTy, vtable: Ssa,
    ) -> Result<Ssa, StageBError> {
        Ok(crate::dyn_tail::tail_offset(builder, self.dyn_tail(ty)?, vtable))
    }

    fn layout_of(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        let id = self.layout_id(ty)?;
        let row = *self.layouts.get(id);
        let storage = self.storage(id, ty)?;
        let portable = self.body.tys().get(ty).ok_or(StageBError::Layout { ty })?;
        if matches!(storage.kind, LayoutKind::WidePointer(_))
            || matches!(portable, PortableTy::Slice(_) | PortableTy::Str | PortableTy::DynTrait(_))
        {
            return Ok(storage);
        }
        self.fields.clear();
        self.field_types.clear();
        self.variants.clear();
        self.tags.clear();
        self.discriminants.clear();
        let mut field_owner = row.ty;
        let adts = self.adts;
        let enum_decl = loop {
            match self.ground_node(field_owner) {
                Ok(PNode::Pat(base, _)) => field_owner = base,
                Ok(PNode::Adt(item, _)) => break adts.adt(item).filter(|adt| adt.kind == AdtKind::Enum),
                _ => break None,
            }
        };
        let kind = match row.variants {
            Variants::Multiple { tag, tag_offset, encoding, count, .. } => {
                if encoding == TagEncoding::TbiTopByte {
                    return Err(StageBError::Layout { ty });
                }
                self.layouts
                    .field_types(field_owner, &mut self.layout_cx, &mut self.field_types)
                    .map_err(|error| {
                        self.failure = Some(crate::shims::layout_error(error));
                        StageBError::Layout { ty }
                    })?;
                let mut first = 0;
                for variant in 0..count {
                    let variant_id =
                        self.layouts.variant(id, variant).ok_or(StageBError::Layout { ty })?;
                    let len = match self.layouts.get(variant_id).fields {
                        Fields::Struct { len, .. } => len,
                        Fields::Primitive => 0,
                        _ => return Err(StageBError::Layout { ty }),
                    };
                    let field_start = match enum_decl {
                        Some(adt) => adt.variants.get(variant as usize)
                            .ok_or(StageBError::Layout { ty })?.fields.start as usize,
                        None => first,
                    };
                    let start = self.fields.len();
                    self.field_rows(variant_id, field_start, len as usize, ty)?;
                    self.variants.push(start..self.fields.len());
                    first += len as usize;
                    let logical =
                        self.layouts.discriminant(id, variant).ok_or(StageBError::Layout { ty })?;
                    self.discriminants.push(logical as u128);
                    let bits = match (encoding, self.layouts.tag_write(id, variant)) {
                        (_, Some(write)) => write.value,
                        // The data variant and absent variants outside the niche interval have no tag.
                        (TagEncoding::Niche { .. }, None) => 0,
                        _ => return Err(StageBError::Layout { ty }),
                    };
                    self.tags.push(bits);
                }
                let (tag_ty, signed) = crate::intrinsics::lir(tag.prim);
                let tag = match encoding {
                    TagEncoding::Direct => EnumTag::Explicit {
                        offset: tag_offset,
                        ty: tag_ty,
                        signed,
                        values: &self.tags,
                    },
                    TagEncoding::Niche { untagged, first, last, .. } => EnumTag::Niche {
                        offset: tag_offset,
                        ty: tag_ty,
                        data_variant: untagged,
                        first_tagged: first,
                        last_tagged: last,
                        values: &self.tags,
                        discriminants: &self.discriminants,
                    },
                    TagEncoding::TbiTopByte => return Err(StageBError::Layout { ty }),
                };
                LayoutKind::FlatEnum { tag, variants: &self.variants }
            }
            Variants::Single { index } => {
                match row.fields {
                    Fields::Primitive => {}
                    Fields::Array { elem, stride, count } => {
                        // Only array literals need one field row per element.
                        if self.array_literal_tys.binary_search_by_key(&ty.0, |t| t.0).is_ok() {
                            let elem = self.layouts.get(elem).ty;
                            let field = self.ground_to_air.get(elem);
                            if let Ok(reserve) = usize::try_from(count) {
                                self.fields.reserve(reserve);
                            }
                            for index in 0..count {
                                self.fields.push(FieldLayout::byte(field, index * stride));
                            }
                        }
                    }
                    Fields::Struct { len, .. } | Fields::Union { count: len } if !matches!(
                        portable,
                        PortableTy::SharedRef(_)
                            | PortableTy::MutRef(_)
                            | PortableTy::OutRef(_)
                            | PortableTy::RawConst(_)
                            | PortableTy::RawMut(_)
                    ) => {
                        self.layouts
                            .field_types(field_owner, &mut self.layout_cx, &mut self.field_types)
                            .map_err(|error| {
                                self.failure = Some(crate::shims::layout_error(error));
                                StageBError::Layout { ty }
                            })?;
                        let field_start = match enum_decl {
                            Some(adt) => adt.variants.get(index as usize)
                                .ok_or(StageBError::Layout { ty })?.fields.start as usize,
                            None if matches!(portable, PortableTy::Union(_)) => index as usize,
                            None => 0,
                        };
                        self.field_rows(id, field_start, len as usize, ty)?;
                    }
                    Fields::Struct { .. } | Fields::Union { .. } => {}
                }
                match self.layouts.discriminant(id, index) {
                    Some(discriminant) => LayoutKind::FlatEnum {
                        tag: EnumTag::Single { variant: index, discriminant: discriminant as u128 },
                        variants: &[],
                    },
                    None => storage.kind,
                }
            }
        };
        Ok(TypeLayout { kind, fields: &self.fields, ..storage })
    }

    fn needs_drop(&mut self, ty: AirTy, _: &PortableTys) -> NeedsDrop {
        let Some(ground) = self.ground_ty(ty) else {
            self.failure =
                Some(BuildError::Malformed { what: "a drop without an AIR ground type" });
            return NeedsDrop::MaybePoly;
        };
        match self.ground_needs_drop(ground) {
            Ok(true) => NeedsDrop::Yes,
            Ok(false) => NeedsDrop::No,
            Err(error) => {
                self.failure = Some(error);
                NeedsDrop::MaybePoly
            }
        }
    }

    fn witness_for(&mut self, callee: CalleeId, _: &PortableTys) -> WitnessPlan {
        match self.callees.get(callee.index()).copied() {
            Some(CalleeTarget::Direct(instance)) => {
                match self.dynamic_method(instance) {
                    Ok(Some(plan)) => return plan,
                    Ok(None) => {}
                    Err(error) => {
                        self.failure = Some(error);
                        return WitnessPlan::Unavailable;
                    }
                }
                WitnessPlan::Monomorphic {
                    reference: self.reference(instance),
                    pass_witnesses: false,
                    conv: Conv::C,
                }
            }
            Some(CalleeTarget::Indirect) => WitnessPlan::Indirect { conv: Conv::C },
            Some(CalleeTarget::WitnessSlot { slot, .. }) => {
                match crate::vtable::PolyWitness::method_offset(slot) {
                    Ok(offset) => WitnessPlan::ErasedMethod {
                        method_offset: offset as u32,
                        conv: Conv::C,
                    },
                    Err(error) => {
                        self.failure = Some(error);
                        WitnessPlan::Unavailable
                    }
                }
            }
            None => WitnessPlan::Unavailable,
        }
    }

    fn coroutine_layout(
        &mut self,
        ty: AirTy,
        _: &PortableTys,
    ) -> Result<CoroutinePlan, StageBError> {
        self.coroutine
            .filter(|row| row.ty == ty)
            .map(|row| row.plan)
            .ok_or(StageBError::CoroutineLayout)
    }

    fn coroutine_tag(
        &mut self,
        ty: AirTy,
        _: &PortableTys,
    ) -> Result<Option<(u32, Ty)>, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
        let view = self.layout_cx.ground.view();
        let Some(of) = crate::coroutine_of(view, ground) else {
            return Ok(None);
        };
        let args = view.list(of.owner_args).map_err(|_| StageBError::Layout { ty })?;
        match self.adts.facts().coroutine_state(of.owner, of.ordinal, args, view) {
            Ok(Some(state)) => Ok(Some((state.tag_offset, state.tag_ty))),
            Ok(None) => {
                self.failure = Some(BuildError::UnsupportedSig {
                    what: "a coroutine whose state the world did not answer",
                });
                Err(StageBError::CoroutineLayout)
            }
            Err(missing) => {
                self.failure = Some(crate::shims::layout_error(crate::layout::LayoutError {
                    ty: ground,
                    why: crate::layout::Refusal::Missing(missing),
                }));
                Err(StageBError::CoroutineLayout)
            }
        }
    }

    fn coroutine_slot_offset(&mut self, local: Local) -> Option<u32> {
        self.coroutine_slots?.local_offsets.get(local.index()).copied().flatten()
    }

    fn coroutine_drop_flag_offset(&mut self, place: PlaceId) -> Option<u32> {
        let slots = self.coroutine_slots?;
        if let Some(offset) = slots.flag_offsets.get(place.index()).copied().flatten() {
            return Some(offset);
        }
        let base = slots.rest_bases.get(place.index()).copied().flatten()?;
        if let Some((_, next)) = self.rest_cursors.iter_mut().find(|row| row.0 == base) {
            if *next >= crate::coroutine_state::REST_BYTES {
                return None;
            }
            let offset = base + *next;
            *next += 1;
            Some(offset)
        } else {
            self.rest_cursors.push((base, 1));
            Some(base)
        }
    }

    fn note_local_slot(&mut self, local: Local, slot: SlotId) {
        self.local_slots.push((slot.0, local));
    }

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        if self.coroutine.is_some_and(|coroutine| {
            self.body
                .view()
                .blocks
                .get(coroutine.plan.unresumed.index())
                .is_some_and(|block| block.stmts.range().contains(&(statement as usize)))
        }) {
            // This entry is reached by the external cancellation dispatcher before body entry.
            // Its state pointer refers to the initialized argument/upvar prefix.
            return Ok(DropState::Init);
        }
        self.drops.state(statement)
    }

    fn drop_flags(&self) -> DropFlags<'_> {
        self.drops.flags()
    }

    fn drop_target(
        &mut self,
        ty: AirTy,
        context: Option<AirTy>,
        _: &PortableTys,
    ) -> Result<DropTarget, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::MissingDropTarget { ty })?;
        if let Some(context) = context {
            let context_ground =
                self.ground_ty(context).ok_or(StageBError::MissingDropTarget { ty })?;
            let target = self.adts.drop_with_impl(ground, context_ground, self.layout_cx.ground)
                .and_then(|instance| {
                    let abi = self.item_abi(instance.item)?;
                    if abi.c_abi || abi.variadic.is_some() {
                        return Err(BuildError::UnsupportedSig { what: "a non-Rust DropWith implementation" });
                    }
                    let tracks_caller = self.adts.using_caps(instance, self.layout_cx.ground)?.tracks_caller();
                    Ok(DropTarget { reference: self.reference(instance), conv: abi.conv, tracks_caller })
                });
            return target.map_err(|error| {
                self.failure = Some(error);
                StageBError::MissingDropTarget { ty }
            });
        }
        self.drop_in_place_target(ground).map_err(|error| {
            self.failure = Some(error);
            StageBError::MissingDropTarget { ty }
        })
    }

    fn untouched_drop_call(
        &mut self, ty: AirTy, projection: DropProjection,
    ) -> Result<Option<BoxDropCall>, StageBError> {
        let id = self.layout_id(ty)?;
        let result = (|| {
            let (field, offset) = self.untouched_field(id, projection)?;
            if !self.ground_needs_drop(field)? {
                return Ok(None);
            }
            let target = self.drop_in_place_target(field)?;
            Ok(Some(BoxDropCall { offset, target }))
        })();
        result.map_err(|error| {
            self.failure = Some(error);
            StageBError::MissingDropTarget { ty }
        })
    }

    fn box_drop_calls(&mut self, ty: AirTy) -> Result<&[BoxDropCall], StageBError> {
        let bad = || StageBError::MissingDropTarget { ty };
        let ground = self.ground_ty(ty).ok_or_else(bad)?;
        let result = (|| {
            self.box_drop_calls.clear();
            if let Some(item) = self.adts.drop_impl(ground, self.layout_cx.ground)? {
                let args = self.layout_cx.ground.intern_list(&[ground]).map_err(|_| {
                    BuildError::Malformed { what: "the shallow Box drop argument table is full" }
                })?;
                let instance = Instance { item, args };
                let tracks_caller =
                    self.adts.using_caps(instance, self.layout_cx.ground)?.tracks_caller();
                let target = DropTarget {
                    reference: self.reference(instance), conv: Conv::C, tracks_caller,
                };
                self.box_drop_calls.push(BoxDropCall { offset: 0, target });
            }
            let id = self.layouts.of(ground, &mut self.layout_cx).map_err(crate::shims::layout_error)?;
            let mut fields = Vec::new_in(*self.refs.allocator());
            self.layouts.field_types(ground, &mut self.layout_cx, &mut fields)
                .map_err(crate::shims::layout_error)?;
            for (index, &field) in fields.iter().enumerate() {
                if !self.ground_needs_drop(field)? {
                    continue;
                }
                let offset = self.layouts.field_offset(id, index as u32).ok_or(
                    BuildError::Malformed { what: "a shallow Box drop field without an offset" }
                )?;
                let target = self.drop_in_place_target(field)?;
                self.box_drop_calls.push(BoxDropCall { offset, target });
            }
            Ok(())
        })();
        result.map_err(|error| {
            self.failure = Some(error);
            bad()
        })?;
        Ok(&self.box_drop_calls)
    }

    fn assert_target(&mut self, statement: u32) -> Result<DropTarget, StageBError> {
        let bad = StageBError::Unsupported { statement, operation: "AIR assertion panic target" };
        let StmtKind::Assert { kind, .. } = self.body.view().statements[statement as usize].kind
        else {
            return Err(bad);
        };
        let name = match kind {
            AssertKind::Bounds => "panic_bounds_check",
            AssertKind::DivisionByZero => PanicConst::DivByZero.lang(),
            AssertKind::RemainderByZero => PanicConst::RemByZero.lang(),
            AssertKind::OverflowNeg => PanicConst::NegOverflow.lang(),
            AssertKind::Overflow(op) => match op {
                BinOp::Add => PanicConst::AddOverflow,
                BinOp::Sub => PanicConst::SubOverflow,
                BinOp::Mul => PanicConst::MulOverflow,
                BinOp::Div => PanicConst::DivOverflow,
                BinOp::Rem => PanicConst::RemOverflow,
                BinOp::Shl => PanicConst::ShlOverflow,
                BinOp::Shr => PanicConst::ShrOverflow,
                _ => return Err(bad),
            }
            .lang(),
            _ => return Err(bad),
        };
        let args =
            self.layout_cx.ground.intern_list(&[]).map_err(|_| StageBError::Unsupported {
                statement,
                operation: "AIR assertion generic argument table",
            })?;
        self.lang_target(name, args).map_err(|error| {
            self.failure = Some(error);
            bad
        })
    }
}

fn asm_decimal(bits: u128, format: u32) -> Option<([u8; 40], usize)> {
    let width = format & 0xff;
    if !matches!(width, 8 | 16 | 32 | 64 | 128) || format >> 8 > 1 {
        return None;
    }
    let mask = u128::MAX >> (128 - width);
    let bits = bits & mask;
    let negative = format >> 8 == 1 && (bits >> (width - 1)) & 1 != 0;
    let mut magnitude = if negative { bits.wrapping_neg() & mask } else { bits };
    let mut bytes = [0; 40];
    let mut start = bytes.len();
    loop {
        start -= 1;
        bytes[start] = b'0' + (magnitude % 10) as u8;
        magnitude /= 10;
        if magnitude == 0 {
            break;
        }
    }
    if negative {
        start -= 1;
        bytes[start] = b'-';
    }
    Some((bytes, start))
}

fn asm_rows<T>(rows: &[T], first: u32, len: u32) -> Option<&[T]> {
    let end = first.checked_add(len)?;
    rows.get(first as usize..end as usize)
}
