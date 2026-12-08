//! Ground layout and reference resolution for verified AIR lowering.

use core::alloc::Allocator;
use core::ops::Range;

use blaze_air::lower_stage_b::{
    CallPass, CoroutinePlan, DropState, DropTarget, EnumTag, FieldLayout, LayoutKind, NeedsDrop, StageBAsm,
    StageBError, StageBLowerCx, StageBOpts, TypeLayout, VerifiedStageB, WitnessPlan,
    lower_do_machine_to_lir_with_allocator, lower_stage_a_to_b_with_allocator,
};
use blaze_air::sink_bridge::{
    AirDirectPlan, DirectIselOpts, DirectIselOut, Names, SinkBridgeError,
    plan_stage_a_cold_direct_isel, select_stage_a_cold_direct_isel,
};
use blaze_air::tys::{
    AirBodyView, AirTy, AssertKind, BinOp, Callee, CalleeId, ConstId, ConstKind, LocalKind, Operand, PortableTy,
    PortableTys, Proj, StmtKind, Unwind, VerifiedAirBody,
};
use blaze_lir::builder::{AsmOperand, AsmPiece, RegKind, Sink};
use blaze_lir::func::{AsmOperandKind, AsmPieceRec, AsmRec, Conv, Ext, RefKind};
use blaze_lir::{Ty, VerifiedFunc};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith};
use blaze_typeck::{ItemKey, LangItem, PNode, PTy};

use crate::air_drop::{self, DropAnalysis};
use crate::air_lower::LoweredAir;
use crate::guarded::{Guarded, guard};
use crate::layout::{Fields, LayoutCx, LayoutId, Layouts, TagEncoding, Tail, Variants};
use crate::{Abi, Adts, BuildError, Built, FnTrait, Instance, List, PanicConst, Subst};

/// A split plan for AIR whose entry ABI includes a coroutine state pointer.
#[derive(Clone, Copy, Debug)]
pub struct AirCoroutine {
    pub ty: AirTy,
    pub plan: CoroutinePlan,
}

/// A verified target function and its function reference directory.
pub struct AirStageB<A: Allocator> {
    pub lir: VerifiedStageB<A>,
    pub refs: Vec<Instance, A>,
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
    let mut cx = LowerCx::new(air, subst, adts, coroutine, alloc)?;
    cx.check_boundary()?;
    materialize_air_stage_b(cx, alloc, scratch)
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
    let view = lir.view();
    for reference in view.refs {
        let limit = match RefKind::from_raw(reference.kind) {
            Some(RefKind::Func) => cx.refs.len(),
            Some(RefKind::Data) => view.datas.len(),
            _ => 0,
        };
        if reference.place as usize >= limit {
            return Err(BuildError::Malformed {
                what: "an AIR reference without a resolved directory row",
            });
        }
    }
    Ok(AirStageB { lir, refs: cx.refs })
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
    drops: DropAnalysis<Alloc<'a>>,
    tables: Guarded<'a, ColdFactTables>,
    opts: StageBOpts,
    plan: AirDirectPlan<'a>,
}

impl PreparedAirStageB<'_> {
    pub fn refs(&self) -> &[Instance] {
        &self.refs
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
        let mut cx = FrozenCx { tables: &self.tables.0, drops: &self.drops, missing_fact: false };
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
    let mut cx = LowerCx::new(&air.0, subst, adts, None, alloc)?;
    cx.check_boundary()?;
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
    let LowerCx { refs, drops, .. } = cx;
    Ok(ColdAirStageB::Direct(PreparedAirStageB { air, refs, drops, tables, opts, plan }))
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
    let mut cx = LowerCx::new(air, subst, adts, Some(coroutine), alloc)?;
    cx.check_boundary()?;
    let body = cx.body;
    let opts = cx.stage_opts();
    let result = lower_do_machine_to_lir_with_allocator(&body, &mut cx, opts, alloc, scratch);
    if let Some(error) = cx.failure {
        return Err(error);
    }
    let (func, shape) = result.map_err(BuildError::AirStageB)?;
    if !cx.refs.is_empty() {
        return Err(BuildError::UnsupportedSig {
            what: "a .do machine with function references at the pre-split API",
        });
    }
    Ok((func.into_func(), shape))
}

pub(crate) fn build_from_stage_b<A: Allocator + Copy>(
    func: VerifiedFunc<A>,
    refs: Vec<Instance, A>,
    alloc: A,
) -> Built<A> {
    Built {
        func,
        refs,
        statics: Vec::new_in(alloc),
        thread_locals: Vec::new_in(alloc),
        vtables: Vec::new_in(alloc),
        traps: Vec::new_in(alloc),
        copy_insts: 0,
    }
}

type FieldRows = Range<usize>;

enum CachedTag {
    Explicit { offset: u64, ty: Ty, signed: bool, values: Range<usize> },
    Niche {
        offset: u64,
        ty: Ty,
        data_variant: u32,
        values: Range<usize>,
        discriminants: Range<usize>,
    },
}

enum CachedLayoutKind {
    Scalar(Ty),
    Aggregate,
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

/// Arena-owned layout and target facts, indexed by AIR identities. Layout
/// ranges borrow the flat columns; no operand or instruction data lives here.
#[blaze::linear]
struct ColdFactTables {
    layouts: CapVec<Option<CachedLayout>>,
    call_passes: CapVec<Option<CallPass>>,
    fields: CapVec<FieldLayout>,
    variants: CapVec<FieldRows>,
    tag_values: CapVec<u128>,
    needs_drop: CapVec<Option<NeedsDrop>>,
    witnesses: CapVec<Option<WitnessPlan>>,
    scalar_constants: CapVec<Option<u128>>,
    drop_targets: CapVec<((AirTy, Option<AirTy>), DropTarget)>,
    assertion_targets: CapVec<(u32, DropTarget)>,
}

impl ColdFactTables {
    fn new(types: usize, callees: usize, consts: usize) -> Self using alloc: Alloc<'_> {
        let mut layouts = CapVec::with_capacity(types);
        layouts.extend_from_iter(core::iter::repeat_with(|| None).take(types));
        Self {
            layouts,
            call_passes: CapVec::from_elem(None, types),
            fields: CapVec::new(),
            variants: CapVec::new(),
            tag_values: CapVec::new(),
            needs_drop: CapVec::from_elem(None, types),
            witnesses: CapVec::from_elem(None, callees),
            scalar_constants: CapVec::from_elem(None, consts),
            drop_targets: CapVec::new(),
            assertion_targets: CapVec::new(),
        }
    }

    fn save_layout(&mut self, ty: AirTy, layout: TypeLayout<'_>) using alloc: Alloc<'_> {
        let mut fields = append(&mut self.fields, layout.fields);
        let kind = match layout.kind {
            LayoutKind::Scalar(scalar) => CachedLayoutKind::Scalar(scalar),
            LayoutKind::Aggregate => CachedLayoutKind::Aggregate,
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
            EnumTag::Explicit { offset, ty, signed, values } => CachedTag::Explicit {
                offset,
                ty,
                signed,
                values: append(&mut self.tag_values, values),
            },
            EnumTag::Niche { offset, ty, data_variant, values, discriminants } => CachedTag::Niche {
                offset,
                ty,
                data_variant,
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
            CachedLayoutKind::Aggregate => LayoutKind::Aggregate,
            CachedLayoutKind::Closure { entry_offset } => {
                LayoutKind::Closure { entry_offset: *entry_offset }
            }
            CachedLayoutKind::Enum { tag, variants } => {
                let tag = match tag {
                    CachedTag::Explicit { offset, ty, signed, values } => EnumTag::Explicit {
                        offset: *offset,
                        ty: *ty,
                        signed: *signed,
                        values: &self.tag_values[values.clone()],
                    },
                    CachedTag::Niche { offset, ty, data_variant, values, discriminants } => EnumTag::Niche {
                        offset: *offset,
                        ty: *ty,
                        data_variant: *data_variant,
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

    fn assertion_target(&self, statement: u32) -> Option<DropTarget> {
        let at = self.assertion_targets.binary_search_by_key(&statement, |row| row.0).ok()?;
        Some(self.assertion_targets[at].1)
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
        self.call_passes.drop_with(alloc);
        self.fields.drop_with(alloc);
        self.variants.drop_with(alloc);
        self.tag_values.drop_with(alloc);
        self.needs_drop.drop_with(alloc);
        self.witnesses.drop_with(alloc);
        self.scalar_constants.drop_with(alloc);
        self.drop_targets.drop_with(alloc);
        self.assertion_targets.drop_with(alloc);
    }
}

struct PlanningCx<'p, 'b, 'g, 't, 'a> {
    live: &'p mut LowerCx<'b, 'g, 't, Alloc<'a>>,
    tables: &'p mut ColdFactTables,
    alloc: Alloc<'a>,
}

impl StageBLowerCx for PlanningCx<'_, '_, '_, '_, '_> {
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

    fn call_pass(&mut self, ty: AirTy, tys: &PortableTys) -> Result<CallPass, StageBError> {
        let cached = self.tables.call_passes.get_mut(ty.index()).ok_or(StageBError::Layout { ty })?;
        if let Some(pass) = *cached {
            return Ok(pass);
        }
        let pass = self.live.call_pass(ty, tys)?;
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

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        self.live.drop_state(statement)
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

    fn inline_asm<A: Allocator + Clone, S: Sink<A>>(
        &mut self,
        builder: &mut blaze_lir::Builder<A, S>,
        asm: StageBAsm<'_>,
    ) -> Result<(), StageBError> {
        self.live.inline_asm(builder, asm)
    }
}

struct FrozenCx<'a, 'f> {
    tables: &'a ColdFactTables,
    drops: &'a DropAnalysis<Alloc<'f>>,
    missing_fact: bool,
}

impl StageBLowerCx for FrozenCx<'_, '_> {
    fn scalar_constant(&mut self, constant: ConstId) -> Result<u128, StageBError> {
        self.tables.scalar_constants.get(constant.index()).copied().flatten()
            .ok_or(StageBError::MissingScalarConstant { constant })
    }

    fn layout_of(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        self.tables.layout(ty)
    }

    fn call_pass(&mut self, ty: AirTy, _: &PortableTys) -> Result<CallPass, StageBError> {
        self.tables.call_passes.get(ty.index()).copied().flatten().ok_or(StageBError::Layout { ty })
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

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        self.drops.state(statement)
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
}

struct LowerCx<'b, 'g, 't, A: Allocator + Copy> {
    body: VerifiedAirBody<'b>,
    entry: Option<Instance>,
    ground_types: &'b [PTy],
    air_refs: &'b [ItemKey],
    callees: &'b [Option<Instance>],
    layout_cx: LayoutCx<'g, 't>,
    layouts: Layouts<A>,
    drops: DropAnalysis<A>,
    adts: &'g dyn Adts,
    coroutine: Option<AirCoroutine>,
    refs: Vec<Instance, A>,
    field_types: Vec<PTy, A>,
    fields: Vec<FieldLayout, A>,
    variants: Vec<core::ops::Range<usize>, A>,
    tags: Vec<u128, A>,
    discriminants: Vec<u128, A>,
    failure: Option<BuildError>,
}

impl<'b, 'g, 't, A: Allocator + Copy> LowerCx<'b, 'g, 't, A> {
    fn new(
        air: &'b LoweredAir<A>,
        subst: &'g mut Subst<'_, 't>,
        adts: &'g dyn Adts,
        coroutine: Option<AirCoroutine>,
        alloc: A,
    ) -> Result<Self, BuildError> {
        let body = air.body.verify().map_err(BuildError::AirBody)?;
        let drops = air_drop::analyze(body, alloc)?;
        let scratch = subst.scratch;
        Ok(Self {
            body,
            entry: air.entry,
            ground_types: &air.ground_types,
            air_refs: &air.refs,
            callees: &air.callees,
            layout_cx: LayoutCx { ground: subst.ground, facts: adts.facts(), scratch },
            layouts: Layouts::new_in(alloc),
            drops,
            adts,
            coroutine,
            refs: Vec::new_in(alloc),
            field_types: Vec::new_in(alloc),
            fields: Vec::new_in(alloc),
            variants: Vec::new_in(alloc),
            tags: Vec::new_in(alloc),
            discriminants: Vec::new_in(alloc),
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

    fn layout_id(&mut self, ty: AirTy) -> Result<LayoutId, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
        self.layouts.of(ground, &mut self.layout_cx).map_err(|error| {
            self.failure = Some(crate::shims::layout_error(error));
            StageBError::Layout { ty }
        })
    }

    fn require_pass(&mut self, ty: AirTy) -> Result<(), BuildError> {
        let id = self
            .layout_id(ty)
            .map_err(|error| self.failure.take().unwrap_or(BuildError::AirStageB(error)))?;
        let layout = self.layouts.get(id);
        match layout.rust_pass(self.layout_cx.ground.view()) {
            Ok(crate::abi::Pass::Ignore) => Ok(()),
            Ok(crate::abi::Pass::Scalar { ext: Ext::None, agg: false, .. })
                if self.body.tys().get(ty) != Some(PortableTy::Bool) =>
            {
                Ok(())
            }
            _ => Err(BuildError::UnsupportedSig {
                what: "an AIR ABI value requiring a nontrivial call layout",
            }),
        }
    }

    fn check_boundary(&mut self) -> Result<(), BuildError> {
        if let Some(entry) = self.entry {
            let abi = self.adts.abi(entry.item).ok_or(BuildError::NoAbi { item: entry.item })?;
            // Stage B uses the C register convention for fixed scalars. Each
            // argument and the return type must still pass require_pass below.
            if !matches!(abi, Abi::Rust | Abi::C)
                || self.adts.c_variadic(entry.item).is_some()
                || self.adts.track_caller(entry, self.layout_cx.ground)? == Some(true)
            {
                return Err(BuildError::UnsupportedSig {
                    what: "an AIR function outside the fixed scalar entry ABI",
                });
            }
        }
        let view = self.body.view();
        for place in view.places {
            let (Some(Proj::Deref | Proj::DerefBox), Some(parent)) =
                (place.projection, place.parent)
            else {
                continue;
            };
            let ty = view.places[parent.index()].ty;
            let id = self
                .layout_id(ty)
                .map_err(|error| self.failure.take().unwrap_or(BuildError::AirStageB(error)))?;
            let layout = self.layouts.get(id);
            if layout.fields != Fields::Primitive
                || !layout
                    .scalar
                    .is_some_and(|scalar| matches!(scalar.prim, crate::layout::Prim::Ptr))
            {
                return Err(BuildError::UnsupportedSig {
                    what: "an AIR dereference without a thin scalar pointer representation",
                });
            }
        }
        let is_machine =
            self.coroutine.is_some_and(|coroutine| coroutine.plan.do_machine.is_some());
        for local in view.locals {
            if matches!(local.kind, LocalKind::Param(_))
                || !is_machine && local.kind == LocalKind::Return
            {
                self.require_pass(local.ty)?;
            }
        }
        for (statement, row) in view.statements.iter().enumerate() {
            if matches!(row.kind, StmtKind::Intrinsic { .. }) {
                return Err(BuildError::AirStageB(StageBError::Unsupported {
                    statement: statement as u32,
                    operation: "AIR intrinsic emission",
                }));
            }
            let StmtKind::CallPoly { callee, args, using_args, witness_args, dest, .. } = row.kind
            else {
                continue;
            };
            if !witness_args.is_empty() || !using_args.is_empty() {
                return Err(BuildError::UnsupportedSig {
                    what: "AIR calls with hidden witness or using arguments",
                });
            }
            if matches!(view.callees[callee.index()], Callee::Intrinsic { .. }) {
                return Err(BuildError::AirStageB(StageBError::Unsupported {
                    statement: statement as u32,
                    operation: "AIR intrinsic with using arguments",
                }));
            }
            if let Some(instance) = self.callees.get(callee.index()).copied().flatten() {
                self.require_direct_abi(instance)?;
            } else if let Callee::Value(value) = view.callees[callee.index()] {
                let ty = self
                    .ground_ty(operand_ty(view, value))
                    .ok_or(BuildError::Malformed { what: "an AIR callee without a ground type" })?;
                let node = self.layout_cx.ground.view().node(ty).map_err(|_| {
                    BuildError::Malformed { what: "an AIR callee type outside the ground table" }
                })?;
                if !matches!(node, PNode::FnPtr(_, header)
                    if header.abi == blaze_typeck::FnPtrHeader::RUST.abi && !header.c_variadic)
                {
                    return Err(BuildError::UnsupportedSig {
                        what: "an indirect AIR call outside the fixed Rust ABI",
                    });
                }
            }
            for &operand in &view.operands[args.range()] {
                self.require_pass(operand_ty(view, operand))?;
            }
            if let Some(place) = dest {
                self.require_pass(view.places[place.index()].ty)?;
            }
        }
        Ok(())
    }

    fn require_direct_abi(&mut self, instance: Instance) -> Result<(), BuildError> {
        let item = instance.item;
        if item == crate::MONO_OUTLINE_ITEM {
            return Ok(());
        }
        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
        let ground = self.layout_cx.ground.view();
        let self_ty = ground
            .list(instance.args)
            .map_err(|_| BuildError::Malformed {
                what: "an AIR callee with invalid type arguments",
            })?
            .first()
            .copied();
        let closure = self_ty.is_some_and(|ty| crate::closure_of(ground, ty).is_some());
        let closure_entry = abi == Abi::RustCall
            && closure
            && [FnTrait::Fn, FnTrait::FnMut, FnTrait::FnOnce]
                .into_iter()
                .any(|which| self.adts.fn_trait_method(which) == Some(item));
        if self_ty.is_some_and(|ty| matches!(ground.node(ty), Ok(PNode::Dynamic(_)))) {
            return Err(BuildError::UnsupportedSig {
                what: "a dynamic AIR call without a vtable dispatch plan",
            });
        }
        if (!matches!(abi, Abi::Rust | Abi::C) && !closure_entry)
            || self.adts.c_variadic(item).is_some()
            || self.adts.track_caller(instance, self.layout_cx.ground)? == Some(true)
        {
            return Err(BuildError::UnsupportedSig {
                what: "an AIR call outside the fixed scalar ABI",
            });
        }
        Ok(())
    }

    fn reference(&mut self, instance: Instance) -> u32 {
        if let Some(index) = self.refs.iter().position(|&row| row == instance) {
            return index as u32;
        }
        let reference = self.refs.len() as u32;
        self.refs.push(instance);
        reference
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
        for (index, &ty) in field_types.iter().enumerate() {
            let field = self
                .ground_types
                .iter()
                .position(|&row| row == ty)
                .ok_or(StageBError::Layout { ty: owner })?;
            let offset = self
                .layouts
                .field_offset(id, index as u32)
                .ok_or(StageBError::Layout { ty: owner })?;
            self.fields.push(FieldLayout { ty: AirTy(field as u32), offset });
        }
        Ok(())
    }

    fn lang_target(&mut self, name: &'static str, args: List) -> Result<DropTarget, BuildError> {
        let item = self.adts.lang_fn(name).ok_or(BuildError::NoLangFn { expr: None, name })?;
        let instance = Instance { item, args };
        if self.adts.track_caller(instance, self.layout_cx.ground)? == Some(true) {
            return Err(BuildError::TrackCaller {
                expr: None,
                item,
                why: "the AIR panic or drop target requires a caller location",
                gap: None,
            });
        }
        Ok(DropTarget { reference: self.reference(instance), conv: Conv::C })
    }
}

fn operand_ty(body: AirBodyView<'_>, operand: Operand) -> AirTy {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => body.places[place.index()].ty,
        Operand::Const(value) => body.consts[value.index()].ty,
    }
}

impl<A: Allocator + Copy> StageBLowerCx for LowerCx<'_, '_, '_, A> {
    fn scalar_constant(&mut self, constant: ConstId) -> Result<u128, StageBError> {
        let missing = StageBError::MissingScalarConstant { constant };
        let body = self.body;
        let row = body.view().consts.get(constant.index()).ok_or(missing)?;
        let ConstKind::Item { item, args } = row.kind else {
            return Err(StageBError::MissingScalarConstant { constant });
        };
        let key = *self.air_refs.get(item.index())
            .ok_or(StageBError::MissingScalarConstant { constant })?;
        let layout = self.layout_of(row.ty, body.tys())?;
        if !matches!(layout.kind, LayoutKind::Scalar(scalar) if !scalar.is_ptr() && !scalar.is_none())
            || layout.size > 16
        {
            return Err(StageBError::MissingScalarConstant { constant });
        }
        let size = layout.size as usize;
        let types = body.tys().view();
        let args = types.list(args).ok_or(StageBError::MissingScalarConstant { constant })?;
        let mut ground = Vec::new_in(self.refs.allocator().clone());
        for arg in args {
            ground.push(self.ground_ty(arg).ok_or(StageBError::MissingScalarConstant { constant })?);
        }
        let Some(record) = self.adts.const_record(key, &ground) else {
            self.failure = Some(BuildError::MissingRecord { item: key });
            return Err(StageBError::MissingScalarConstant { constant });
        };
        record.check().map_err(|_| StageBError::MissingScalarConstant { constant })?;
        let alloc = record.alloc(0).ok_or(StageBError::MissingScalarConstant { constant })?;
        let bytes = alloc.bytes.get(..size).filter(|_| alloc.relocs.is_empty())
            .ok_or(StageBError::MissingScalarConstant { constant })?;
        let mut bits = [0; 16];
        bits[..size].copy_from_slice(bytes);
        Ok(u128::from_le_bytes(bits))
    }

    fn inline_asm<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        asm: StageBAsm<'_>,
    ) -> Result<(), StageBError> {
        let StageBAsm { tables, descriptor, inputs, statement, has_next, unwind } = asm;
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
        let mut pieces = Vec::new_in(self.layout_cx.scratch);
        for &piece in asm_rows(tables.asm_pieces, row.pieces_first, row.pieces_len)
            .ok_or_else(|| unsupported("inline assembly template range"))?
        {
            pieces.push(match piece.kind {
                AsmPieceRec::TEXT => AsmPiece::Text(
                    text(piece.a, piece.b)
                        .ok_or_else(|| unsupported("inline assembly template text"))?,
                ),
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
        for &operand in asm_rows(tables.asm_operands, row.operands_first, row.operands_len)
            .ok_or_else(|| unsupported("inline assembly operand descriptor range"))?
        {
            if operand.kind != AsmOperandKind::In as u8 || operand.class > 1 {
                return Err(unsupported("inline assembly operand other than a register input"));
            }
            operands.push(AsmOperand {
                kind: AsmOperandKind::In,
                reg_kind: if operand.class == 0 { RegKind::Reg } else { RegKind::Class },
                reg: text(operand.reg_first, operand.reg_len)
                    .ok_or_else(|| unsupported("inline assembly register"))?,
                aux: operand.aux,
            });
        }
        if operands.len() != inputs.len() {
            return Err(unsupported("inline assembly operand count"));
        }
        let clobbers = text(row.clobbers_first, row.clobbers_len)
            .ok_or_else(|| unsupported("inline assembly clobber list"))?;
        let id = builder.asm_block(&pieces, &operands, row.options, clobbers);
        builder.asm(id, Ty::NONE, inputs);
        Ok(())
    }

    fn layout_of(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        let id = self.layout_id(ty)?;
        let row = *self.layouts.get(id);
        if row.tail != Tail::Sized {
            return Err(StageBError::Layout { ty });
        }
        self.fields.clear();
        self.field_types.clear();
        self.variants.clear();
        self.tags.clear();
        self.discriminants.clear();
        let align = row.align_bytes();
        let portable = self.body.tys().get(ty).ok_or(StageBError::Layout { ty })?;
        let kind = match row.variants {
            Variants::Multiple { tag, tag_offset, encoding, count, .. } => {
                if encoding == TagEncoding::TbiTopByte {
                    return Err(StageBError::Layout { ty });
                }
                self.layouts
                    .field_types(row.ty, &mut self.layout_cx, &mut self.field_types)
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
                    let start = self.fields.len();
                    self.field_rows(variant_id, first, len as usize, ty)?;
                    self.variants.push(start..self.fields.len());
                    first += len as usize;
                    let logical =
                        self.layouts.discriminant(id, variant).ok_or(StageBError::Layout { ty })?;
                    self.discriminants.push(logical as u128);
                    let bits = match (encoding, self.layouts.tag_write(id, variant)) {
                        (_, Some(write)) => write.value,
                        (TagEncoding::Niche { untagged, .. }, None) if variant == untagged => 0,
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
                    TagEncoding::Niche { untagged, .. } => EnumTag::Niche {
                        offset: tag_offset,
                        ty: tag_ty,
                        data_variant: untagged,
                        values: &self.tags,
                        discriminants: &self.discriminants,
                    },
                    TagEncoding::TbiTopByte => return Err(StageBError::Layout { ty }),
                };
                LayoutKind::FlatEnum { tag, variants: &self.variants }
            }
            Variants::Single { .. } => match row.fields {
                Fields::Primitive => match row.scalar {
                    Some(_) if portable == PortableTy::Bool => LayoutKind::Scalar(Ty::I1),
                    Some(scalar) => LayoutKind::Scalar(crate::intrinsics::lir(scalar.prim).0),
                    None => LayoutKind::Aggregate,
                },
                Fields::Array { elem, stride, count } => {
                    let elem = self.layouts.get(elem).ty;
                    let Some(field) = self.ground_types.iter().position(|&ty| ty == elem) else {
                        return Err(StageBError::Layout { ty });
                    };
                    let count = usize::try_from(count).map_err(|_| StageBError::Layout { ty })?;
                    // Index address calculation only needs the element stride. Expand rows only
                    // for arrays which are built by a literal in this body.
                    if self.body.view().statements.iter().any(|stmt| matches!(
                        stmt.kind,
                        StmtKind::Assign { value: blaze_air::tys::Value::Aggregate {
                            kind: blaze_air::tys::AggregateKind::Array, ty: array, .. }, .. } if array == ty
                    )) {
                        for index in 0..count {
                            self.fields.push(FieldLayout { ty: AirTy(field as u32), offset: (index as u64) * stride });
                        }
                    }
                    LayoutKind::Aggregate
                }
                Fields::Struct { len, .. } | Fields::Union { count: len } => {
                    if !matches!(
                        portable,
                        PortableTy::SharedRef(_)
                            | PortableTy::MutRef(_)
                            | PortableTy::OutRef(_)
                            | PortableTy::RawConst(_)
                            | PortableTy::RawMut(_)
                    ) {
                        self.layouts
                            .field_types(row.ty, &mut self.layout_cx, &mut self.field_types)
                            .map_err(|error| {
                                self.failure = Some(crate::shims::layout_error(error));
                                StageBError::Layout { ty }
                            })?;
                        self.field_rows(id, 0, len as usize, ty)?;
                    }
                    LayoutKind::Aggregate
                }
            },
        };
        Ok(TypeLayout { size: row.size, align, stride: row.size, kind, fields: &self.fields })
    }

    fn needs_drop(&mut self, ty: AirTy, _: &PortableTys) -> NeedsDrop {
        let Some(ground) = self.ground_ty(ty) else {
            self.failure =
                Some(BuildError::Malformed { what: "a drop without an AIR ground type" });
            return NeedsDrop::MaybePoly;
        };
        match crate::drop_facts::needs_drop(
            ground,
            self.layout_cx.ground,
            self.layout_cx.facts,
            self.adts.lang_adt(LangItem::ManuallyDrop),
            &mut |ty, ground| self.adts.drop_impl(ty, ground),
            self.layout_cx.scratch,
        ) {
            Ok(true) => NeedsDrop::Yes,
            Ok(false) => NeedsDrop::No,
            Err(error) => {
                self.failure = Some(crate::shims::needs_drop_error(error));
                NeedsDrop::MaybePoly
            }
        }
    }

    fn witness_for(&mut self, callee: CalleeId, _: &PortableTys) -> WitnessPlan {
        if let Some(instance) = self.callees.get(callee.index()).copied().flatten() {
            WitnessPlan::Monomorphic {
                reference: self.reference(instance),
                pass_witnesses: false,
                conv: Conv::C,
            }
        } else {
            match self.body.view().callees[callee.index()] {
                Callee::Value(_) => WitnessPlan::Indirect { conv: Conv::C },
                Callee::WitnessMethod { method, .. } => {
                    match crate::vtable::PolyWitness::method_offset(method) {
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
                _ => WitnessPlan::Unavailable,
            }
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

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        if self.coroutine.is_some_and(|coroutine| {
            coroutine.plan.do_machine.is_some()
                && self
                    .body
                    .view()
                    .blocks
                    .get(coroutine.plan.unresumed.index())
                    .is_some_and(|block| block.stmts.range().contains(&(statement as usize)))
        }) {
            // This entry is reached by the external cancellation dispatcher before body entry.
            // Its state pointer refers to the initialized argument prefix.
            return Ok(DropState::Init);
        }
        self.drops.state(statement)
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
            let target = self
                .require_pass(ty)
                .and_then(|()| self.require_pass(context))
                .and_then(|()| {
                    self.adts.drop_with_impl(ground, context_ground, self.layout_cx.ground)
                })
                .and_then(|instance| {
                    self.require_direct_abi(instance)?;
                    Ok(DropTarget { reference: self.reference(instance), conv: Conv::C })
                });
            return target.map_err(|error| {
                self.failure = Some(error);
                StageBError::MissingDropTarget { ty }
            });
        }
        let args = self
            .layout_cx
            .ground
            .intern_list(&[ground])
            .map_err(|_| StageBError::MissingDropTarget { ty })?;
        self.lang_target("drop_in_place", args).map_err(|error| {
            self.failure = Some(error);
            StageBError::MissingDropTarget { ty }
        })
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

fn asm_rows<T>(rows: &[T], first: u32, len: u32) -> Option<&[T]> {
    let end = first.checked_add(len)?;
    rows.get(first as usize..end as usize)
}
