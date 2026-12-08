//! Lower checked Rust AIR to verified, target-layout LIR.
#![blaze::sans_io]

use core::alloc::Allocator;

use crate::tys::{
    AggregateKind, AirBodyView, AirTy, BinOp, Block as AirBlock, BlockKind as AirBlockKind, Callee, CalleeId,
    CastKind, ConstId, ConstKind, Local, LocalKind, Operand, PlaceId, PortableTy, PortableTys, Proj, Range,
    Span, StmtKind, SuspendKind, UnOp, Unwind, Value, VerifiedAirBody,
};
use blaze_format::SpanRef;
use blaze_lir::builder::{FuncSink, LirSink, MemAttrs, Param, Sink, To, Variadic};
use blaze_lir::coroutine::{self, Shape, StateLayout};
use blaze_lir::coroutine_machine::{self, MachineShape};
use blaze_lir::func::{Conv, LirTablesView, RefId, RefKind, SlotId, SlotKind};
use blaze_lir::{
    Block, BlockKind, BuildError, Builder, Flags, IntCond, Op, Ty, Value as Ssa, Verified,
    VerifiedFunc, VerifyError, View,
};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldLayout {
    pub ty: AirTy,
    pub offset: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnumTag<'a> {
    Explicit {
        offset: u64,
        ty: Ty,
        signed: bool,
        /// Physical and logical discriminants by variant index.
        values: &'a [u128],
    },
    Niche {
        offset: u64,
        ty: Ty,
        data_variant: u32,
        /// Physical encodings for the alternatives. The data variant's row is ignored.
        values: &'a [u128],
        /// Rust discriminants, including that of the data variant.
        discriminants: &'a [u128],
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EnumLayout<'a> {
    pub tag: EnumTag<'a>,
    /// Variant field layouts use offsets relative to the complete enum.
    pub variants: &'a [&'a [FieldLayout]],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutKind<'a> {
    Scalar(Ty),
    Aggregate,
    Enum(EnumLayout<'a>),
    /// Enum variant fields in a flat caller-owned table.
    FlatEnum { tag: EnumTag<'a>, variants: &'a [core::ops::Range<usize>] },
    /// The entry pointer and captures have independently specified offsets.
    Closure { entry_offset: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeLayout<'a> {
    pub size: u64,
    pub align: u64,
    pub stride: u64,
    pub kind: LayoutKind<'a>,
    pub fields: &'a [FieldLayout],
}

impl<'a> TypeLayout<'a> {
    fn enum_tag(self) -> Option<EnumTag<'a>> {
        match self.kind {
            LayoutKind::Enum(layout) => Some(layout.tag),
            LayoutKind::FlatEnum { tag, .. } => Some(tag),
            _ => None,
        }
    }

    fn variant_fields(self, index: u32) -> Option<&'a [FieldLayout]> {
        match self.kind {
            LayoutKind::Enum(layout) => layout.variants.get(index as usize).copied(),
            LayoutKind::FlatEnum { variants, .. } => self.fields.get(variants.get(index as usize)?.clone()),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NeedsDrop {
    No,
    Yes,
    DropWithBumpElidable,
    MaybePoly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VariantDrop<'a> {
    pub discriminant: u128,
    pub fields: &'a [PlaceId],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropState<'a> {
    Uninit,
    Init,
    Maybe(Local),
    /// Initialized places in declaration order.
    Partial(&'a [PlaceId]),
    Enum {
        tag_place: PlaceId,
        variants: &'a [VariantDrop<'a>],
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessPlan {
    Shared {
        table_arg: u32,
        /// Byte offset of the method in the VWT. The hidden table argument is retained.
        method_offset: u32,
        conv: Conv,
    },
    Monomorphic {
        reference: u32,
        /// Whether the specialized entry still uses the hidden witness operands.
        pass_witnesses: bool,
        conv: Conv,
    },
    /// An erased entry reads the method through its hidden witness parameter.
    ErasedMethod { method_offset: u32, conv: Conv },
    Indirect { conv: Conv },
    Unavailable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoroutinePlan {
    pub state_param: u32,
    pub prefix_size: u32,
    pub prefix_align: u8,
    pub unresumed: AirBlock,
    /// The one-shot machine ABI, with state/answer/out pointer parameters.
    pub do_machine: Option<DoMachineAbi>,
    /// Scalar encoding of `Poll::Pending` for await bodies.
    pub pending_bits: u128,
    /// Layout expected by the consumer that allocates the coroutine state.
    pub expected_tag: Option<(u32, Ty)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DoMachineAbi {
    pub grace_max_steps: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DropTarget {
    pub reference: u32,
    pub conv: Conv,
}

pub struct StageBAsm<'a> {
    pub tables: LirTablesView<'a>,
    pub descriptor: u32,
    pub inputs: &'a [Ssa],
    pub statement: u32,
    pub has_next: bool,
    pub unwind: Unwind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallPass {
    Ignore,
    Scalar(Ty),
    Wide(Ty),
    Indirect,
}

/// Item-relative, target-specific facts supplied by the compiler's caller.
/// Reference numbers are places in the caller's described reference directory.
pub trait StageBLowerCx {
    /// Evaluated bits of a symbolic scalar constant in the current body.
    fn scalar_constant(&mut self, constant: ConstId) -> Result<u128, StageBError> {
        Err(StageBError::MissingScalarConstant { constant })
    }

    fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError>;
    fn call_pass(&mut self, ty: AirTy, tys: &PortableTys) -> Result<CallPass, StageBError> {
        let layout = self.layout_of(ty, tys)?;
        match layout.kind {
            _ if layout.size == 0 => Ok(CallPass::Ignore),
            LayoutKind::Scalar(scalar) => Ok(CallPass::Scalar(scalar)),
            _ => Err(StageBError::Layout { ty }),
        }
    }
    fn needs_drop(&mut self, ty: AirTy, tys: &PortableTys) -> NeedsDrop;
    fn witness_for(&mut self, callee: CalleeId, tys: &PortableTys) -> WitnessPlan;
    fn coroutine_layout(
        &mut self,
        coro_ty: AirTy,
        tys: &PortableTys,
    ) -> Result<CoroutinePlan, StageBError>;

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        Err(StageBError::MissingDropState { statement })
    }

    fn drop_target(
        &mut self,
        ty: AirTy,
        _context: Option<AirTy>,
        _tys: &PortableTys,
    ) -> Result<DropTarget, StageBError> {
        Err(StageBError::MissingDropTarget { ty })
    }

    fn assert_target(&mut self, statement: u32) -> Result<DropTarget, StageBError> {
        Err(StageBError::Unsupported { statement, operation: "panic target" })
    }

    fn noalias(&mut self, _local: Local) -> bool {
        false
    }

    fn span_ref(&mut self, _span: Span) -> Option<SpanRef> {
        None
    }

    /// Emit the target's inline assembly descriptor with the evaluated register inputs.
    fn inline_asm<A: Allocator + Clone, S: Sink<A>>(
        &mut self,
        _builder: &mut Builder<A, S>,
        asm: StageBAsm<'_>,
    ) -> Result<(), StageBError> {
        Err(StageBError::Unsupported { statement: asm.statement, operation: "inline assembly" })
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StageBStats {
    pub elided_bump_drops: u32,
    pub ssa_promoted_locals: u32,
    pub address_taken_locals: u32,
    pub shared_witness_calls: u32,
    pub specialized_calls: u32,
    pub suspends: u32,
    pub verified_func_materializations: u32,
    pub func_sink_op_block_allocs: u32,
}

#[derive(Debug)]
pub enum StageBError {
    MissingScalarConstant { constant: ConstId },
    MissingDropState { statement: u32 },
    MissingDropTarget { ty: AirTy },
    Layout { ty: AirTy },
    Place { place: PlaceId },
    Unsupported { statement: u32, operation: &'static str },
    Witness { callee: CalleeId },
    Coroutine(coroutine::CoroutineError),
    Machine(coroutine_machine::MachineError),
    CoroutineLayout,
    Build(BuildError),
    Verify(VerifyError),
}

impl core::fmt::Display for StageBError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl core::error::Error for StageBError {}

/// A sealed machine-level function and, for a coroutine, its drop glue and state layout.
pub struct VerifiedStageB<A: Allocator> {
    func: VerifiedFunc<A>,
    coroutine: Option<(VerifiedFunc<A>, StateLayout<A>)>,
    stats: StageBStats,
}

impl<A: Allocator> VerifiedStageB<A> {
    pub fn verified(&self) -> Verified<'_> {
        self.func.verified()
    }

    pub fn view(&self) -> View<'_> {
        self.func.view()
    }

    pub fn drop_glue(&self) -> Option<Verified<'_>> {
        self.coroutine.as_ref().map(|(glue, _)| glue.verified())
    }

    pub fn state_layout(&self) -> Option<&StateLayout<A>> {
        self.coroutine.as_ref().map(|(_, layout)| layout)
    }

    pub fn stats(&self) -> StageBStats {
        self.stats
    }

    pub fn into_parts(self) -> (VerifiedFunc<A>, Option<(VerifiedFunc<A>, StateLayout<A>)>) {
        // Keep `A` concrete under bootstrap compilers that do not propagate transitive Drop through `VerifiedStageB<A>`.
        let _ = core::any::type_name::<A>();
        (self.func, self.coroutine)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct StageBOpts {
    pub ptr_bits: u32,
    pub conv: Conv,
    pub coroutine_ty: Option<AirTy>,
}

#[derive(Clone, Copy, Default)]
struct LocalState {
    slot: Option<SlotId>,
    value: Option<Ssa>,
    param: Option<Ssa>,
    ty: Option<Ty>,
    address_taken: bool,
}

#[derive(Clone, Copy)]
struct LocalLayout {
    size: u64,
    align: u64,
    ty: Option<Ty>,
}

#[derive(Clone, Copy)]
struct Blocks {
    entry: Block,
    body: Block,
}

fn scratch<'a, T>(
    value: Vec<T>,
    alloc: Alloc<'a>,
) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + 'a> {
    LinearGuard::new(value, move |v| v.drop_with(alloc))
}

/// Emits the checked statement stream once. Layout and address classification
/// precede emission. LIR's verifier seals the resulting SSA, including edges.
pub fn lower_stage_a_to_b<'a>(
    body: &VerifiedAirBody<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
) -> Result<VerifiedStageB<Alloc<'a>>, StageBError>
using alloc: Alloc<'a> {
    lower_stage_a_to_b_with_allocator(body, cx, opts, alloc, alloc)
}

pub fn lower_stage_a_to_b_with_allocator<A: Allocator + Copy>(
    body: &VerifiedAirBody<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    output: A,
    scratch: Alloc<'_>,
) -> Result<VerifiedStageB<A>, StageBError> {
    let PreparedStageB { builder, coroutine, mut stats } = with alloc = scratch {
        emit_stage_a(body, cx, opts, Builder::with_sink(opts.ptr_bits, output, FuncSink::new_in(output)))
    }?;
    let func = finish_verified(builder)?;
    stats.verified_func_materializations += 1;
    if let Some((shape, plan)) = coroutine {
        let (poll, drop, layout) = if let Some(machine) = plan.do_machine {
            let machine = coroutine_machine::split_machine(func.view(), MachineShape {
                state_param: shape.state_param,
                prefix_size: shape.prefix_size,
                prefix_align: shape.prefix_align,
                unresumed: shape.unresumed,
                grace_max_steps: machine.grace_max_steps,
            }, output).map_err(StageBError::Machine)?;
            (machine.step, machine.on_cancel, machine.layout)
        } else {
            let split = coroutine::split(func.view(), shape, output).map_err(StageBError::Coroutine)?;
            (split.poll, split.drop, split.layout)
        };
        if let Some((offset, ty)) = plan.expected_tag {
            if layout.tag_offset != offset || layout.tag_ty != ty {
                return Err(StageBError::CoroutineLayout);
            }
        }
        let func = VerifiedFunc::new(poll).map_err(StageBError::Verify)?;
        let glue = VerifiedFunc::new(drop).map_err(StageBError::Verify)?;
        stats.verified_func_materializations += 2;
        seal(&func)?;
        seal(&glue)?;
        Ok(VerifiedStageB { func, coroutine: Some((glue, layout)), stats })
    } else {
        seal(&func)?;
        Ok(VerifiedStageB { func, coroutine: None, stats })
    }
}

struct PreparedStageB<A: Allocator + Clone, S: Sink<A>> {
    builder: Builder<A, S>,
    coroutine: Option<(Shape, CoroutinePlan)>,
    stats: StageBStats,
}

fn emit_stage_a<A: Allocator + Clone, S: Sink<A>>(
    body: &VerifiedAirBody<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    mut builder: Builder<A, S>,
) -> Result<PreparedStageB<A, S>, StageBError>
using alloc: Alloc<'_> {
    if !matches!(opts.ptr_bits, 32 | 64) {
        return Err(StageBError::Unsupported { statement: 0, operation: "pointer width" });
    }
    let view = body.view();
    let tys = body.tys();
    let mut locals = scratch(Vec::from_elem(LocalState::default(), view.locals.len()), alloc);
    for row in view.statements {
        let address = match row.kind {
            StmtKind::BorrowPlace { place, .. }
            | StmtKind::Assign { value: Value::RawAddress { place, .. }, .. } => Some(place),
            StmtKind::DropPlace { place, .. }
                if cx.needs_drop(view.places[place.0 as usize].ty, tys) != NeedsDrop::No => Some(place),
            StmtKind::DropWith { place, is_bump_alloc, needs_drop, .. } => {
                let needs = cx.needs_drop(view.places[place.0 as usize].ty, tys);
                (!is_bump_alloc || needs_drop || !matches!(needs, NeedsDrop::No | NeedsDrop::DropWithBumpElidable))
                    .then_some(place)
            }
            _ => None,
        };
        if let Some(mut place) = address {
            loop {
                let row = view.places[place.index()];
                if matches!(row.projection, Some(Proj::Deref | Proj::DerefBox)) {
                    break;
                }
                if let Some(parent) = row.parent {
                    place = parent;
                } else {
                    locals[row.local.index()].address_taken = true;
                    break;
                }
            }
        }
    }
    let plan = opts.coroutine_ty.map(|ty| cx.coroutine_layout(ty, tys)).transpose()?;
    let has_landing = view.blocks.iter().any(|block| block.kind != AirBlockKind::Normal);
    let mut blocks = scratch(Vec::with_capacity(view.blocks.len()), alloc);
    for block in view.blocks {
        let kind = match block.kind {
            AirBlockKind::Normal => BlockKind::Normal,
            AirBlockKind::Cleanup => BlockKind::Cleanup,
            AirBlockKind::Catch => BlockKind::Catch,
            AirBlockKind::Terminate => BlockKind::Terminate,
        };
        let entry = builder.create_block(kind);
        let body = if kind.is_landing() { builder.create_block(BlockKind::Normal) } else { entry };
        blocks.push(Blocks { entry, body });
    }
    let mut lower = Lower {
        view,
        tys,
        cx,
        builder,
        locals: locals.as_mut_slice(),
        blocks: blocks.as_slice(),
        stats: StageBStats::default(),
        opts,
        plan,
        exception: None,
        return_address: None,
        terminate: None,
        unresumed_lir: None,
        statement: 0,
    };
    lower.emit(has_landing)?;
    let mut stats = lower.stats;
    stats.func_sink_op_block_allocs = lower.builder.sink().allocated_op_block_columns();
    let coroutine_shape = match plan {
        Some(plan) => Some((Shape {
            state_param: plan.state_param,
            prefix_size: plan.prefix_size,
            prefix_align: plan.prefix_align,
            unresumed: lower.unresumed_lir.ok_or(StageBError::CoroutineLayout)?,
        }, plan)),
        None => None,
    };
    Ok(PreparedStageB { builder: lower.builder, coroutine: coroutine_shape, stats })
}

fn finish_verified<A: Allocator + Clone>(
    builder: Builder<A, FuncSink<A>>,
) -> Result<VerifiedFunc<A>, StageBError> {
    let func = builder.finish_sink().map_err(StageBError::Build)?;
    VerifiedFunc::new(func).map_err(|error| StageBError::Build(BuildError::Verify(error)))
}

/// Drive a code sink from Stage A without allocating a columnar LIR function.
/// The consumer checks the machine-level constraints it requires.
pub fn lower_stage_a_to_sink_in<'a, O, S: LirSink<Alloc<'a>, Out = O> + Sink<Alloc<'a>, State = S>>(
    body: &VerifiedAirBody<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    sink: S,
    alloc: Alloc<'a>,
) -> Result<(O, StageBStats), StageBError> {
    if opts.coroutine_ty.is_some() || body.view().statements.iter().any(|row| {
        matches!(row.kind, StmtKind::Suspend { .. } | StmtKind::Cancelled)
    }) {
        return Err(StageBError::CoroutineLayout);
    }
    let PreparedStageB { builder, stats, .. } = with alloc = alloc {
        emit_stage_a(body, cx, opts, Builder::with_sink(opts.ptr_bits, alloc, sink))
    }?;
    Ok((builder.finish_sink().map_err(StageBError::Build)?, stats))
}

/// Explicit allocator entry for callers that already own the Stage B output arena.
pub fn lower_stage_a_to_b_in<'a>(
    body: &VerifiedAirBody<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    alloc: Alloc<'a>,
) -> Result<VerifiedStageB<Alloc<'a>>, StageBError> {
    with alloc = alloc { lower_stage_a_to_b(body, cx, opts) }
}

/// Lower a .do body for a caller that supplies the machine splitter's state budget.
pub fn lower_do_machine_to_lir_with_allocator<A: Allocator + Copy>(
    body: &VerifiedAirBody<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    output: A,
    scratch: Alloc<'_>,
) -> Result<(VerifiedFunc<A>, MachineShape), StageBError> {
    with alloc = scratch {
        let PreparedStageB { builder, coroutine, .. } =
            emit_stage_a(body, cx, opts, Builder::with_sink(opts.ptr_bits, output, FuncSink::new_in(output)))?;
        let func = finish_verified(builder)?;
        let (shape, plan) = coroutine.ok_or(StageBError::CoroutineLayout)?;
        let machine = plan.do_machine.ok_or(StageBError::CoroutineLayout)?;
        Ok((func, MachineShape {
            state_param: shape.state_param,
            prefix_size: shape.prefix_size,
            prefix_align: shape.prefix_align,
            unresumed: shape.unresumed,
            grace_max_steps: machine.grace_max_steps,
        }))
    }
}

fn seal(func: &VerifiedFunc<impl Allocator>) -> Result<(), StageBError> {
    // AIR uses 0x80 for source operations. LIR is a separate opcode space:
    // only its pre-split coroutine operations need an additional stage check.
    if let Some(statement) = func.view().ops.iter().position(|&op| {
        matches!(Op::from_byte(op), Some(Op::Suspend | Op::Cancelled))
    }) {
        return Err(StageBError::Unsupported {
            statement: statement as u32,
            operation: "unsplit coroutine",
        });
    }
    Ok(())
}

struct Lower<'a, 'b, A: Allocator + Clone, C, S: Sink<A>> {
    view: AirBodyView<'b>,
    tys: &'b PortableTys,
    cx: &'a mut C,
    builder: Builder<A, S>,
    locals: &'a mut [LocalState],
    blocks: &'a [Blocks],
    stats: StageBStats,
    opts: StageBOpts,
    plan: Option<CoroutinePlan>,
    exception: Option<SlotId>,
    return_address: Option<Ssa>,
    terminate: Option<Block>,
    unresumed_lir: Option<Block>,
    statement: u32,
}

fn align_log(align: u64) -> Option<u8> {
    align.is_power_of_two().then_some(align.trailing_zeros() as u8)
}

fn index_range(range: Range) -> core::ops::Range<usize> {
    range.start as usize..range.end as usize
}

const ZST: Ssa = Ssa(u32::MAX);
const DO_STATUS_ASK: u128 = 0;
const DO_STATUS_DONE: u128 = 1;

impl<A: Allocator + Clone, C: StageBLowerCx, S: Sink<A>> Lower<'_, '_, A, C, S> {
    fn unsupported(&self, operation: &'static str) -> StageBError {
        StageBError::Unsupported { statement: self.statement, operation }
    }

    fn block(&self, block: AirBlock) -> Result<Blocks, StageBError> {
        if block.0 == 0 {
            return Err(self.unsupported("branch to function entry"));
        }
        self.blocks.get(block.0 as usize).copied().ok_or_else(|| self.unsupported("block target"))
    }

    fn local_layout(&mut self, ty: AirTy) -> Result<LocalLayout, StageBError> {
        let layout = self.cx.layout_of(ty, self.tys)?;
        if align_log(layout.align).is_none() {
            return Err(StageBError::Layout { ty });
        }
        let lir = match layout.kind {
            LayoutKind::Scalar(scalar) => Some(scalar),
            _ if layout.size == 0 => Some(Ty::NONE),
            _ => None,
        };
        Ok(LocalLayout { size: layout.size, align: layout.align, ty: lir })
    }

    fn emit(&mut self, has_landing: bool) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let mut params = scratch(Vec::new(), alloc);
        let mut arguments = scratch(Vec::new(), alloc);
        let mut returns = scratch(Vec::new(), alloc);
        let do_machine = self.plan.is_some_and(|plan| plan.do_machine.is_some());
        let return_pass = if do_machine {
            CallPass::Ignore
        } else if let Some(local) = self.view.locals.iter().find(|row| row.kind == LocalKind::Return) {
            self.cx.call_pass(local.ty, self.tys)?
        } else {
            CallPass::Ignore
        };
        match return_pass {
            CallPass::Ignore => {}
            CallPass::Scalar(ty) => returns.push(Param::of(ty)),
            CallPass::Wide(metadata) => returns.extend_from_slice(&[Param::of(Ty::PTR), Param::of(metadata)]),
            CallPass::Indirect => params.push(Param::of(Ty::PTR)),
        }
        let mut throw_storage = has_landing;
        if self.view.statements.iter().any(|row| matches!(
            row.kind,
            StmtKind::DropPlace { unwind: Unwind::Cleanup(_), .. }
                | StmtKind::DropWith { unwind: Unwind::Cleanup(_), .. }
        )) {
            throw_storage = true;
        }
        if throw_storage {
            let size = self.opts.ptr_bits / 8;
            self.exception = Some(self.builder.slot(size, size.trailing_zeros() as u8, SlotKind::Temp));
        }
        for (index, local) in self.view.locals.iter().copied().enumerate() {
            let layout = self.local_layout(local.ty)?;
            let state = &mut self.locals[index];
            state.ty = layout.ty;
            // Landing blocks accept only the exception pointer. Future poll
            // boundaries leave live locals to the coroutine slot splitter.
            // One-shot .do machines pass scalar locals through SSA instead.
            let machine_pointer = do_machine && matches!(local.kind, LocalKind::Param(0..=2));
            if machine_pointer && state.address_taken {
                return Err(StageBError::CoroutineLayout);
            }
            if state.address_taken || layout.ty.is_none()
                || ((throw_storage || (self.plan.is_some() && !do_machine)) && layout.size != 0 && !machine_pointer)
            {
                let size = u32::try_from(layout.size).map_err(|_| StageBError::Layout { ty: local.ty })?;
                let kind = if matches!(local.kind, LocalKind::Var(_)) { SlotKind::Named } else { SlotKind::Temp };
                state.slot = Some(self.builder.slot(size.max(1), layout.align.trailing_zeros() as u8, kind));
                self.stats.address_taken_locals += u32::from(state.address_taken);
            } else if layout.ty.is_some_and(|ty| !ty.is_none()) {
                self.stats.ssa_promoted_locals += 1;
            }
            if matches!(local.kind, LocalKind::Param(_)) {
                let pass = self.cx.call_pass(local.ty, self.tys)?;
                let id = Local(index as u32);
                let ty = match pass {
                    CallPass::Ignore => continue,
                    CallPass::Scalar(ty) => ty,
                    CallPass::Wide(_) | CallPass::Indirect => Ty::PTR,
                };
                let mut param = Param::of(ty);
                if ty.is_ptr() && self.cx.noalias(id) {
                    param.facts.bits |= blaze_lir::func::ParamFactsRec::NOALIAS;
                }
                params.push(param);
                if let CallPass::Wide(metadata) = pass {
                    params.push(Param::of(metadata));
                }
                arguments.push((id, pass));
            }
        }
        if do_machine {
            if self.plan.is_none_or(|plan| plan.state_param != 0)
                || params.len() != 3 || params.iter().any(|param| param.ty != Ty::PTR)
            {
                return Err(StageBError::CoroutineLayout);
            }
            returns.extend_from_slice(&[Param::of(Ty::I64), Param::of(Ty::I64)]);
        }
        let sig = self.builder.sig(self.opts.conv, Variadic::No, &params, &returns);
        self.builder.set_signature(sig);
        for (i, row) in self.view.blocks.iter().copied().enumerate() {
            let block = self.blocks[i];
            if self.plan.is_some_and(|plan| plan.unresumed.0 as usize == i) {
                if block.entry != block.body {
                    return Err(StageBError::CoroutineLayout);
                }
                self.unresumed_lir = Some(self.builder.next_block_ordinal());
            }
            self.builder.begin(block.entry);
            if block.entry != block.body {
                let exception = self.builder.param(Ty::PTR);
                let slot = self.exception.ok_or_else(|| self.unsupported("missing exception slot"))?;
                let addr = self.builder.slot_addr(slot);
                self.builder.store(Flags::NONE, exception, addr, 0, MemAttrs::default());
                self.builder.jump((block.body, &[]));
                self.builder.begin(block.body);
            }
            if i == 0 {
                if return_pass == CallPass::Indirect {
                    self.return_address = Some(self.builder.param(Ty::PTR));
                }
                // Emit all block parameters before any instructions in the entry.
                let mut received = scratch(Vec::with_capacity(arguments.len()), alloc);
                for &(_, pass) in arguments.iter() {
                    let words = match pass {
                        CallPass::Scalar(ty) => [self.builder.param(ty), ZST],
                        CallPass::Indirect => [self.builder.param(Ty::PTR), ZST],
                        CallPass::Wide(metadata) => [self.builder.param(Ty::PTR), self.builder.param(metadata)],
                        CallPass::Ignore => return Err(self.unsupported("ignored function parameter")),
                    };
                    received.push(words);
                }
                for (&(local, pass), &words) in arguments.iter().zip(received.iter()) {
                    self.locals[local.index()].param = Some(words[0]);
                    let place = self.root(local)?;
                    if let CallPass::Wide(_) = pass {
                        let address = self.address(place)?;
                        self.write_wide(address, words);
                    } else {
                        self.write(place, words[0])?;
                    }
                }
                for state in self.locals.iter_mut() {
                    if let Some(ty) = state.ty {
                        if !ty.is_none() && state.slot.is_none() && state.value.is_none() {
                            state.value = Some(self.builder.uninit(ty));
                        }
                    }
                }
            } else {
                for state in self.locals.iter_mut() {
                    state.value = match state.ty {
                        _ if do_machine && state.param.is_some() => state.param,
                        Some(ty) if !ty.is_none() && state.slot.is_none() => Some(self.builder.param(ty)),
                        _ => None,
                    };
                }
            }
            for index in index_range(row.stmts) {
                self.statement = index as u32;
                let row = self.view.statements[index];
                self.builder.set_loc(self.cx.span_ref(row.span));
                self.emit_statement(row.kind, return_pass)?;
            }
        }
        if let Some(block) = self.terminate {
            self.builder.begin(block);
            self.builder.param(Ty::PTR);
            self.builder.trap(0xfe12);
        }
        Ok(())
    }

    fn slot_address(&mut self, local: Local) -> Option<Ssa> {
        let slot = self.locals[local.0 as usize].slot?;
        Some(self.builder.slot_addr(slot))
    }

    fn add_offset(&mut self, address: Ssa, offset: u64) -> Ssa {
        if offset == 0 {
            return address;
        }
        let offset = self.builder.iconst(self.builder.usize_ty(), u128::from(offset));
        self.builder.ptr_add(Flags::NONE, address, offset)
    }

    fn read_wide(&mut self, address: Ssa, metadata: Ty) -> [Ssa; 2] {
        let data = self.builder.load(Ty::PTR, Flags::NONE, address, 0, MemAttrs::default());
        let offset = (self.opts.ptr_bits / 8) as i32;
        let meta = self.builder.load(metadata, Flags::NONE, address, offset, MemAttrs::default());
        [data, meta]
    }

    fn write_wide(&mut self, address: Ssa, [data, metadata]: [Ssa; 2]) {
        self.builder.store(Flags::NONE, data, address, 0, MemAttrs::default());
        let offset = (self.opts.ptr_bits / 8) as i32;
        self.builder.store(Flags::NONE, metadata, address, offset, MemAttrs::default());
    }

    fn copy_aggregate(&mut self, dest: Ssa, source: Ssa, size: u64) {
        let size = self.builder.iconst(self.builder.usize_ty(), u128::from(size));
        self.builder.bulk(Op::Memmove, Flags::NONE, dest, source, size, MemAttrs::default());
    }

    fn root(&self, local: Local) -> Result<PlaceId, StageBError> {
        self.view.places.iter().position(|place| place.local == local && place.parent.is_none())
            .map(|index| PlaceId(index as u32))
            .ok_or_else(|| self.unsupported("local root place"))
    }

    fn slice_words(&mut self, place: PlaceId) -> Result<[Ssa; 2], StageBError> {
        let address = self.address(place)?;
        Ok(self.read_wide(address, self.builder.usize_ty()))
    }

    fn indexed_address(&mut self, data: Ssa, index: Ssa, stride: u64) -> Ssa {
        let scale = self.builder.iconst(self.builder.usize_ty(), u128::from(stride));
        let offset = self.builder.binary(Op::Mul, Flags::NONE, index, scale);
        self.builder.ptr_add(Flags::NONE, data, offset)
    }

    fn from_end(&mut self, len: Ssa, offset: u32) -> Ssa {
        let offset = self.builder.iconst(self.builder.usize_ty(), u128::from(offset));
        self.builder.binary(Op::Sub, Flags::NONE, len, offset)
    }

    fn address(&mut self, id: PlaceId) -> Result<Ssa, StageBError> {
        let place = self.view.places[id.0 as usize];
        let Some(parent) = place.parent else {
            return self.slot_address(place.local).ok_or(StageBError::Place { place: id });
        };
        let parent_ty = self.view.places[parent.0 as usize].ty;
        let projection = place.projection.ok_or(StageBError::Place { place: id })?;
        match projection {
            Proj::Deref | Proj::DerefBox => self.read(parent),
            Proj::Downcast(_) => self.address(parent),
            Proj::Field(index) => {
                let parent_row = self.view.places[parent.0 as usize];
                let (base_ty, variant) = match parent_row.projection {
                    Some(Proj::Downcast(variant)) => {
                        let base = parent_row.parent.ok_or(StageBError::Place { place: id })?;
                        (self.view.places[base.0 as usize].ty, Some(variant))
                    }
                    _ => (parent_ty, None),
                };
                let layout = self.cx.layout_of(base_ty, self.tys)?;
                let fields = match (layout.enum_tag(), variant) {
                    (Some(_), Some(variant)) => layout.variant_fields(variant)
                        .ok_or(StageBError::Layout { ty: base_ty })?,
                    (Some(_), None) => return Err(StageBError::Place { place: id }),
                    (None, _) => layout.fields,
                };
                let offset = fields.get(index as usize).filter(|field| field.ty == place.ty)
                    .ok_or(StageBError::Place { place: id })?.offset;
                let address = self.address(parent)?;
                Ok(self.add_offset(address, offset))
            }
            Proj::Index(local) => {
                let base = match self.tys.get(parent_ty) {
                    Some(PortableTy::Slice(_)) => self.slice_words(parent)?[0],
                    _ => self.address(parent)?,
                };
                let index = self.read(self.root(local)?)?;
                let stride = self.cx.layout_of(place.ty, self.tys)?.stride;
                Ok(self.indexed_address(base, index, stride))
            }
            Proj::ConstIndex { offset, from_end, .. } => {
                let stride = self.cx.layout_of(place.ty, self.tys)?.stride;
                match self.tys.get(parent_ty) {
                    Some(PortableTy::Array(_, len)) => {
                        let index = if from_end {
                            len.checked_sub(u64::from(offset)).ok_or(StageBError::Place { place: id })?
                        } else {
                            u64::from(offset)
                        };
                        let base = self.address(parent)?;
                        let offset = stride.checked_mul(index).ok_or(StageBError::Place { place: id })?;
                        Ok(self.add_offset(base, offset))
                    }
                    Some(PortableTy::Slice(_)) => {
                        let [data, len] = self.slice_words(parent)?;
                        if from_end {
                            let index = self.from_end(len, offset);
                            Ok(self.indexed_address(data, index, stride))
                        } else {
                            let offset = stride.checked_mul(u64::from(offset))
                                .ok_or(StageBError::Place { place: id })?;
                            Ok(self.add_offset(data, offset))
                        }
                    }
                    _ => Err(StageBError::Place { place: id }),
                }
            }
            Proj::Subslice { from, to, from_end } => {
                let word_ty = self.builder.usize_ty();
                match self.tys.get(parent_ty) {
                    Some(PortableTy::Array(elem, len)) => {
                        let end = if from_end { len.checked_sub(u64::from(to)) } else { Some(u64::from(to)) };
                        let count = end.filter(|end| *end <= len).and_then(|end| end.checked_sub(u64::from(from)))
                            .ok_or(StageBError::Place { place: id })?;
                        if self.tys.get(place.ty) != Some(PortableTy::Array(elem, count)) {
                            return Err(StageBError::Place { place: id });
                        }
                        let stride = self.cx.layout_of(elem, self.tys)?.stride;
                        let offset = stride.checked_mul(u64::from(from))
                            .ok_or(StageBError::Place { place: id })?;
                        let base = self.address(parent)?;
                        Ok(self.add_offset(base, offset))
                    }
                    Some(PortableTy::Slice(elem)) if self.tys.get(place.ty) == Some(PortableTy::Slice(elem)) => {
                        let stride = self.cx.layout_of(elem, self.tys)?.stride;
                        let offset = stride.checked_mul(u64::from(from))
                            .ok_or(StageBError::Place { place: id })?;
                        let [data, len] = self.slice_words(parent)?;
                        let data = self.add_offset(data, offset);
                        let len = if from_end {
                            let fixed = from.checked_add(to).ok_or(StageBError::Place { place: id })?;
                            self.from_end(len, fixed)
                        } else {
                            let count = to.checked_sub(from).ok_or(StageBError::Place { place: id })?;
                            self.builder.iconst(word_ty, u128::from(count))
                        };
                        // Unsized slice places use the address of their data/length pair.
                        // Construct a fresh pair so the parent metadata is left intact.
                        let word_bytes = self.opts.ptr_bits / 8;
                        let slot = self.builder.slot(2 * word_bytes, word_bytes.trailing_zeros() as u8, SlotKind::Temp);
                        let address = self.builder.slot_addr(slot);
                        self.write_wide(address, [data, len]);
                        Ok(address)
                    }
                    _ => Err(StageBError::Place { place: id }),
                }
            }
            _ => Err(self.unsupported("multi-field projection")),
        }
    }

    fn read(&mut self, place: PlaceId) -> Result<Ssa, StageBError> {
        let row = self.view.places[place.0 as usize];
        let layout = self.local_layout(row.ty)?;
        match layout.ty {
            Some(Ty::NONE) => Ok(ZST),
            Some(ty) => {
                let state = self.locals[row.local.0 as usize];
                if row.parent.is_none() && state.slot.is_none() {
                    return state.value.ok_or(StageBError::Place { place });
                }
                let addr = self.address(place)?;
                Ok(self.builder.load(ty, Flags::NONE, addr, 0, MemAttrs::default()))
            }
            None => self.address(place),
        }
    }

    fn write(&mut self, place: PlaceId, value: Ssa) -> Result<(), StageBError> {
        let row = self.view.places[place.0 as usize];
        let layout = self.local_layout(row.ty)?;
        if layout.ty == Some(Ty::NONE) {
            return Ok(());
        }
        if value == ZST || layout.ty.is_some_and(|ty| self.builder.ty(value) != ty) {
            return Err(StageBError::Place { place });
        }
        let state = &mut self.locals[row.local.0 as usize];
        if row.parent.is_none() && state.slot.is_none() {
            state.value = Some(value);
            return Ok(());
        }
        let addr = self.address(place)?;
        if layout.ty.is_some() {
            self.builder.store(Flags::NONE, value, addr, 0, MemAttrs::default());
        } else {
            self.copy_aggregate(addr, value, layout.size);
        }
        Ok(())
    }

    fn operand_ty(&self, operand: Operand) -> AirTy {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.view.places[place.0 as usize].ty,
            Operand::Const(id) => self.view.consts[id.0 as usize].ty,
        }
    }

    fn operand(&mut self, operand: Operand) -> Result<Ssa, StageBError> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.read(place),
            Operand::Const(id) => {
                let row = self.view.consts[id.0 as usize];
                match row.kind {
                    ConstKind::Scalar { bits } => self.constant(row.ty, bits),
                    ConstKind::Item { .. } => {
                        let bits = self.cx.scalar_constant(id)?;
                        self.constant(row.ty, bits)
                    }
                    ConstKind::Bytes(bytes) | ConstKind::CStr(bytes)
                        if self.local_layout(row.ty)?.ty == Some(Ty::PTR) =>
                    {
                        let data = self.builder.data(&self.view.data[index_range(bytes)], 0, &[]);
                        Ok(self.builder.data_addr(data))
                    }
                    _ => Err(self.unsupported("relocatable constant")),
                }
            }
        }
    }

    fn constant(&mut self, ty: AirTy, bits: u128) -> Result<Ssa, StageBError> {
        match self.local_layout(ty)?.ty {
            Some(Ty::NONE) => Ok(ZST),
            Some(ty) if ty.is_int() => Ok(self.builder.iconst(ty, bits)),
            Some(ty) if ty.is_float() => Ok(self.builder.fconst(ty, bits)),
            Some(ty) if ty.is_ptr() && bits == 0 => Ok(self.builder.null()),
            _ => Err(StageBError::Layout { ty }),
        }
    }

    fn edge_args(&self, args: &mut Vec<Ssa>) using alloc: Alloc<'_> {
        args.clear();
        args.extend_from_iter(self.locals.iter().filter_map(|state| {
            if state.slot.is_none() && !(self.plan.is_some() && state.param.is_some()) {
                state.value
            } else {
                None
            }
        }));
    }

    fn jump(&mut self, target: AirBlock) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let target = self.block(target)?.body;
        let mut args = scratch(Vec::new(), alloc);
        self.edge_args(&mut args);
        self.builder.jump((target, &args));
        Ok(())
    }

    fn machine_pointer(&self, ordinal: u32) -> Result<Ssa, StageBError> {
        let index = self.view.locals.iter().position(|row| row.kind == LocalKind::Param(ordinal));
        index.and_then(|index| self.locals[index].param).ok_or(StageBError::CoroutineLayout)
    }

    fn write_machine_out(&mut self, value: Ssa, ty: AirTy) -> Result<(), StageBError> {
        let out = self.machine_pointer(2)?;
        self.write_field(out, FieldLayout { ty, offset: 0 }, value)
    }

    fn unwind_block(&mut self, unwind: Unwind) -> Result<Option<Block>, StageBError> {
        match unwind {
            Unwind::Cleanup(block) => Ok(Some(self.block(block)?.entry)),
            Unwind::Continue | Unwind::Unreachable => Ok(None),
            Unwind::Terminate => {
                if let Some(block) = self.terminate {
                    return Ok(Some(block));
                }
                let block = self.builder.create_block(BlockKind::Terminate);
                self.terminate = Some(block);
                Ok(Some(block))
            }
        }
    }

    fn signed(&self, mut ty: AirTy) -> bool {
        while let Some(PortableTy::Pattern { base, .. }) = self.tys.get(ty) {
            ty = base;
        }
        matches!(self.tys.get(ty), Some(
            PortableTy::I8 | PortableTy::I16 | PortableTy::I32
            | PortableTy::I64 | PortableTy::I128 | PortableTy::Isize
        ))
    }

    fn binary(&mut self, op: BinOp, lhs: Operand, rhs: Operand) -> Result<Ssa, StageBError> {
        let signed = self.signed(self.operand_ty(lhs));
        let lhs = self.operand(lhs)?;
        let rhs = self.operand(rhs)?;
        if lhs == ZST || rhs == ZST {
            return Err(self.unsupported("zero-sized binary operand"));
        }
        let ty = self.builder.ty(lhs);
        if ty.is_float() {
            let op = match op {
                BinOp::Add => Op::Fadd, BinOp::Sub => Op::Fsub, BinOp::Mul => Op::Fmul,
                BinOp::Div => Op::Fdiv, BinOp::Rem => Op::Frem,
                _ => return Err(self.unsupported("floating binary operation")),
            };
            return Ok(self.builder.binary(op, Flags::NONE, lhs, rhs));
        }
        let cond = match op {
            BinOp::Eq => Some(IntCond::Eq),
            BinOp::Ne => Some(IntCond::Ne),
            BinOp::Lt => Some(if signed { IntCond::Slt } else { IntCond::Ult }),
            BinOp::Le => Some(if signed { IntCond::Sle } else { IntCond::Ule }),
            BinOp::Gt => Some(if signed { IntCond::Sgt } else { IntCond::Ugt }),
            BinOp::Ge => Some(if signed { IntCond::Sge } else { IntCond::Uge }),
            _ => None,
        };
        if let Some(cond) = cond {
            return Ok(self.builder.icmp(cond, lhs, rhs));
        }
        let op = match op {
            BinOp::Add => Op::Add, BinOp::Sub => Op::Sub, BinOp::Mul => Op::Mul,
            BinOp::Div => if signed { Op::Sdiv } else { Op::Udiv },
            BinOp::Rem => if signed { Op::Srem } else { Op::Urem },
            BinOp::BitXor => Op::Xor, BinOp::BitAnd => Op::And, BinOp::BitOr => Op::Or,
            BinOp::Shl => Op::Shl,
            BinOp::Shr => if signed { Op::Ashr } else { Op::Lshr },
            _ => return Err(self.unsupported("binary operation")),
        };
        Ok(self.builder.binary(op, Flags::NONE, lhs, rhs))
    }

    fn write_field(&mut self, address: Ssa, field: FieldLayout, value: Ssa) -> Result<(), StageBError> {
        let layout = self.local_layout(field.ty)?;
        if layout.size == 0 {
            return Ok(());
        }
        let addr = self.add_offset(address, field.offset);
        match layout.ty {
            Some(ty) if value != ZST && self.builder.ty(value) == ty => {
                self.builder.store(Flags::NONE, value, addr, 0, MemAttrs::default());
            }
            None if value != ZST && self.builder.ty(value).is_ptr() => {
                let size = self.builder.iconst(self.builder.usize_ty(), u128::from(layout.size));
                self.builder.bulk(Op::Memmove, Flags::NONE, addr, value, size, MemAttrs::default());
            }
            _ => return Err(StageBError::Layout { ty: field.ty }),
        }
        Ok(())
    }

    fn tag_bits(&mut self, ty: Ty, bits: u128) -> Result<Ssa, StageBError> {
        if ty.is_int() {
            Ok(self.builder.iconst(ty, bits))
        } else if ty.is_ptr() && bits == 0 {
            Ok(self.builder.null())
        } else {
            Err(self.unsupported("enum tag representation"))
        }
    }

    fn set_tag(&mut self, place: PlaceId, variant: u32) -> Result<(), StageBError> {
        let air_ty = self.view.places[place.0 as usize].ty;
        let layout = self.cx.layout_of(air_ty, self.tys)?;
        let tag = layout.enum_tag().ok_or(StageBError::Layout { ty: air_ty })?;
        let (offset, ty, values) = match tag {
            EnumTag::Explicit { offset, ty, values, .. } => (offset, ty, values),
            EnumTag::Niche { data_variant, .. } if data_variant == variant => return Ok(()),
            EnumTag::Niche { offset, ty, values, .. } => (offset, ty, values),
        };
        let bits = *values.get(variant as usize).ok_or(StageBError::Layout { ty: air_ty })?;
        let addr = self.address(place)?;
        let addr = self.add_offset(addr, offset);
        let value = self.tag_bits(ty, bits)?;
        self.builder.store(Flags::NONE, value, addr, 0, MemAttrs::default());
        Ok(())
    }

    fn discriminant(&mut self, place: PlaceId, result: Ty) -> Result<Ssa, StageBError> using alloc: Alloc<'_> {
        let air_ty = self.view.places[place.0 as usize].ty;
        let addr = self.address(place)?;
        let layout = self.cx.layout_of(air_ty, self.tys)?;
        let tag = layout.enum_tag().ok_or(StageBError::Layout { ty: air_ty })?;
        let (offset, tag_ty, signed, table) = match tag {
            EnumTag::Explicit { offset, ty, signed, .. } => (offset, ty, signed, None),
            EnumTag::Niche { offset, ty, data_variant, values, discriminants } => {
                if values.len() != discriminants.len() || data_variant as usize >= values.len() {
                    return Err(StageBError::Layout { ty: air_ty });
                }
                let default = discriminants[data_variant as usize];
                let mut comparisons = scratch(Vec::with_capacity(values.len().saturating_sub(1)), alloc);
                for (i, (&physical, &logical)) in values.iter().zip(discriminants).enumerate() {
                    if i != data_variant as usize {
                        comparisons.push((physical, logical));
                    }
                }
                (offset, ty, false, Some((default, comparisons)))
            }
        };
        let addr = self.add_offset(addr, offset);
        let bits = self.builder.load(tag_ty, Flags::NONE, addr, 0, MemAttrs::default());
        if let Some((default, table)) = table {
            let mut value = self.tag_bits(result, default)?;
            for &(physical, logical) in table.iter() {
                let pattern = self.tag_bits(tag_ty, physical)?;
                let equal = self.builder.icmp(IntCond::Eq, bits, pattern);
                let logical = self.tag_bits(result, logical)?;
                value = self.builder.select(Flags::NONE, equal, logical, value);
            }
            return Ok(value);
        }
        if tag_ty == result {
            return Ok(bits);
        }
        if !tag_ty.is_int() || !result.is_int() {
            return Err(StageBError::Layout { ty: air_ty });
        }
        let op = if tag_ty.bits(self.opts.ptr_bits) < result.bits(self.opts.ptr_bits) {
            if signed { Op::Sext } else { Op::Zext }
        } else {
            Op::Trunc
        };
        Ok(self.builder.convert(op, Flags::NONE, result, bits))
    }

    fn aggregate(
        &mut self, dest: PlaceId, kind: AggregateKind, ty: AirTy, operands: Range,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let layout = self.cx.layout_of(ty, self.tys)?;
        if layout.size == 0 {
            return Ok(());
        }
        let variant = match (layout.enum_tag(), kind) {
            (Some(_), AggregateKind::Adt(variant)) => Some((
                variant,
                layout.variant_fields(variant).ok_or(StageBError::Layout { ty })?,
            )),
            _ => None,
        };
        let variant_index = variant.map(|(variant, _)| variant);
        let fields = scratch(Vec::from_slice(variant.map_or(layout.fields, |(_, fields)| fields)), alloc);
        let operands = &self.view.operands[index_range(operands)];
        if fields.len() != operands.len() {
            return Err(StageBError::Layout { ty });
        }
        let mut values = scratch(Vec::with_capacity(operands.len()), alloc);
        for &operand in operands {
            values.push(self.capture_value(operand)?);
        }
        let addr = self.address(dest)?;
        for (&field, &value) in fields.iter().zip(values.iter()) {
            self.write_field(addr, field, value)?;
        }
        if let Some(variant) = variant_index {
            self.set_tag(dest, variant)?;
        }
        Ok(())
    }

    fn capture_value(&mut self, operand: Operand) -> Result<Ssa, StageBError> {
        let ty = self.operand_ty(operand);
        let value = self.operand(operand)?;
        let layout = self.local_layout(ty)?;
        if layout.ty.is_some() {
            return Ok(value);
        }
        // An aggregate operand is represented by its address. Snapshot it
        // before any destination field is written so overlapping operands
        // (for example swapping tuple fields) retain assignment semantics.
        let size = u32::try_from(layout.size).map_err(|_| StageBError::Layout { ty })?;
        let slot = self.builder.slot(size, layout.align.trailing_zeros() as u8, SlotKind::Temp);
        let address = self.builder.slot_addr(slot);
        let len = self.builder.iconst(self.builder.usize_ty(), u128::from(size));
        self.builder.bulk(Op::Memcpy, Flags::NONE, address, value, len, MemAttrs::default());
        Ok(address)
    }

    fn assign(&mut self, dest: PlaceId, value: Value) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let ty = self.view.places[dest.0 as usize].ty;
        let value = match value {
            Value::Use(operand) => self.operand(operand)?,
            Value::RawAddress { place, .. } => self.address(place)?,
            Value::Binary { op, lhs, rhs } => self.binary(op, lhs, rhs)?,
            Value::Unary { op, operand } => {
                let value = self.operand(operand)?;
                if value == ZST {
                    return Err(self.unsupported("zero-sized unary operand"));
                }
                let op = match op {
                    UnOp::Not => Op::Not,
                    UnOp::Neg if self.builder.ty(value).is_float() => Op::Fneg,
                    UnOp::Neg => Op::Neg,
                    _ => return Err(self.unsupported("pointer metadata")),
                };
                self.builder.unary(op, Flags::NONE, value)
            }
            Value::Cast { kind, operand, ty } => {
                let from_air = self.operand_ty(operand);
                let operand = self.operand(operand)?;
                if operand == ZST {
                    return Err(self.unsupported("zero-sized cast"));
                }
                let from = self.builder.ty(operand);
                let to = self.local_layout(ty)?.ty.ok_or(StageBError::Layout { ty })?;
                let op = match kind {
                    CastKind::IntToInt if from == to => return self.write(dest, operand),
                    CastKind::IntToInt if from.bits(self.opts.ptr_bits) > to.bits(self.opts.ptr_bits) => Op::Trunc,
                    CastKind::IntToInt if self.signed(from_air) => Op::Sext,
                    CastKind::IntToInt => Op::Zext,
                    CastKind::IntToFloat if self.signed(from_air) => Op::SitoFp,
                    CastKind::IntToFloat => Op::UitoFp,
                    CastKind::FloatToInt if self.signed(ty) => Op::FptoSi,
                    CastKind::FloatToInt => Op::FptoUi,
                    CastKind::FloatToFloat if from == to => return self.write(dest, operand),
                    CastKind::FloatToFloat if from.bits(self.opts.ptr_bits) > to.bits(self.opts.ptr_bits) => Op::Fptrunc,
                    CastKind::FloatToFloat => Op::Fpext,
                    CastKind::ExposeAddr => Op::Expose,
                    CastKind::FromExposedAddr => Op::FromExposed,
                    CastKind::Transmute if from == to => return self.write(dest, operand),
                    CastKind::Transmute => Op::Bitcast,
                    CastKind::PtrToPtr | CastKind::FnPtrToPtr | CastKind::UnsafeFnPointer
                    | CastKind::MutToConstPointer | CastKind::ArrayToPointer if from == to => {
                        return self.write(dest, operand);
                    }
                    _ => return Err(self.unsupported("unsupported cast ABI")),
                };
                self.builder.convert(op, Flags::NONE, to, operand)
            }
            Value::Aggregate { kind, ty, operands } => return self.aggregate(dest, kind, ty, operands),
            Value::Discriminant(place) => {
                let result = self.local_layout(ty)?.ty.ok_or(StageBError::Layout { ty })?;
                self.discriminant(place, result)?
            }
            Value::Len(place) => match self.tys.get(self.view.places[place.0 as usize].ty) {
                Some(PortableTy::Array(_, count)) => self.constant(ty, u128::from(count))?,
                Some(PortableTy::Slice(_) | PortableTy::Str) => self.slice_words(place)?[1],
                _ => return Err(self.unsupported("length of a non-array or slice place")),
            },
            Value::SizeOf(of) => {
                let size = self.cx.layout_of(of, self.tys)?.size;
                self.constant(ty, u128::from(size))?
            }
            Value::AlignOf(of) => {
                let align = self.cx.layout_of(of, self.tys)?.align;
                self.constant(ty, u128::from(align))?
            }
            _ => return Err(self.unsupported("value representation")),
        };
        self.write(dest, value)
    }

    fn make_closure(
        &mut self, dest: PlaceId, callee: CalleeId, captures: Range,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let ty = self.view.places[dest.0 as usize].ty;
        let layout = self.cx.layout_of(ty, self.tys)?;
        let LayoutKind::Closure { entry_offset } = layout.kind else {
            return Err(StageBError::Layout { ty });
        };
        let fields = scratch(Vec::from_slice(layout.fields), alloc);
        let captures = &self.view.operands[index_range(captures)];
        if captures.len() != fields.len() {
            return Err(StageBError::Layout { ty });
        }
        let WitnessPlan::Monomorphic { reference, .. } = self.cx.witness_for(callee, self.tys) else {
            return Err(StageBError::Witness { callee });
        };
        let mut values = scratch(Vec::with_capacity(captures.len()), alloc);
        for &operand in captures {
            values.push(self.capture_value(operand)?);
        }
        let reference = self.builder.reference(RefKind::Func, reference);
        let entry = self.builder.func_addr(reference);
        let addr = self.address(dest)?;
        let entry_addr = self.add_offset(addr, entry_offset);
        self.builder.store(Flags::NONE, entry, entry_addr, 0, MemAttrs::default());
        for (&field, &value) in fields.iter().zip(values.iter()) {
            self.write_field(addr, field, value)?;
        }
        Ok(())
    }

    fn call_target(
        &mut self,
        target: Target,
        conv: Conv,
        args: &[Ssa],
        returns: &[Param],
        unwind: Option<Block>,
    ) -> Ssa using alloc: Alloc<'_> {
        let mut params = scratch(Vec::with_capacity(args.len()), alloc);
        params.extend_from_iter(args.iter().map(|&value| Param::of(self.builder.ty(value))));
        let sig = self.builder.sig(conv, Variadic::No, &params, returns);
        if let Some(unwind) = unwind {
            let next = self.builder.create_block(BlockKind::Normal);
            let value = match target {
                Target::Direct(callee) => self.builder.invoke(Flags::NONE, callee, sig, args, next, unwind),
                Target::Indirect(callee) => self.builder.invoke_indirect(Flags::NONE, callee, sig, args, next, unwind),
            };
            self.builder.begin(next);
            value
        } else {
            match target {
                Target::Direct(callee) => self.builder.call(Flags::NONE, callee, sig, args),
                Target::Indirect(callee) => self.builder.call_indirect(Flags::NONE, callee, sig, args),
            }
        }
    }

    fn call_poly(
        &mut self, callee: CalleeId, witness_args: Range, using_args: Range, args: Range,
        dest: Option<PlaceId>, next: Option<AirBlock>, unwind: Unwind,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let plan = self.cx.witness_for(callee, self.tys);
        let mut arguments = scratch(Vec::new(), alloc);
        let witnesses = &self.view.operands[index_range(witness_args)];
        let (target, conv) = match plan {
            WitnessPlan::Monomorphic { reference, pass_witnesses, conv } => {
                self.stats.specialized_calls += 1;
                if pass_witnesses {
                    for &arg in witnesses {
                        let value = self.operand(arg)?;
                        if value != ZST { arguments.push(value); }
                    }
                }
                (Target::Direct(self.builder.reference(RefKind::Func, reference)), conv)
            }
            WitnessPlan::Shared { table_arg, method_offset, conv } => {
                let table_arg = witnesses.get(table_arg as usize).copied()
                    .ok_or(StageBError::Witness { callee })?;
                for &arg in witnesses {
                    let value = self.operand(arg)?;
                    if value != ZST { arguments.push(value); }
                }
                let table = self.operand(table_arg)?;
                if table == ZST || !self.builder.ty(table).is_ptr() {
                    return Err(StageBError::Witness { callee });
                }
                let address = self.add_offset(table, u64::from(method_offset));
                let method = self.builder.load(Ty::PTR, Flags::NONE, address, 0, MemAttrs::default());
                self.stats.shared_witness_calls += 1;
                (Target::Indirect(method), conv)
            }
            WitnessPlan::Indirect { conv } => {
                let Callee::Value(value) = self.view.callees[callee.0 as usize] else {
                    return Err(StageBError::Witness { callee });
                };
                let value = self.operand(value)?;
                if value == ZST || !self.builder.ty(value).is_ptr() {
                    return Err(StageBError::Witness { callee });
                }
                (Target::Indirect(value), conv)
            }
            WitnessPlan::ErasedMethod { method_offset, conv } => {
                let Callee::WitnessMethod { witness, .. } = self.view.callees[callee.index()] else {
                    return Err(StageBError::Witness { callee });
                };
                let table = self.operand(witness)?;
                if table == ZST || !self.builder.ty(table).is_ptr() {
                    return Err(StageBError::Witness { callee });
                }
                let address = self.add_offset(table, u64::from(method_offset));
                let method = self.builder.load(Ty::PTR, Flags::NONE, address, 0, MemAttrs::default());
                self.stats.shared_witness_calls += 1;
                (Target::Indirect(method), conv)
            }
            WitnessPlan::Unavailable => return Err(StageBError::Witness { callee }),
        };
        for &arg in self.view.operands[index_range(using_args)].iter()
            .chain(&self.view.operands[index_range(args)])
        {
            let ty = self.operand_ty(arg);
            match self.cx.call_pass(ty, self.tys)? {
                CallPass::Ignore => {}
                CallPass::Scalar(_) => arguments.push(self.operand(arg)?),
                CallPass::Indirect => arguments.push(self.capture_value(arg)?),
                CallPass::Wide(metadata) => {
                    let address = self.operand(arg)?;
                    arguments.extend_from_slice(&self.read_wide(address, metadata));
                }
            }
        }
        let ty = dest.map(|place| self.view.places[place.index()].ty);
        let pass = match ty {
            Some(ty) => self.cx.call_pass(ty, self.tys)?,
            None => CallPass::Ignore,
        };
        let mut returns = scratch(Vec::new(), alloc);
        let mut indirect = None;
        match pass {
            CallPass::Ignore => {}
            CallPass::Scalar(ty) => returns.push(Param::of(ty)),
            CallPass::Wide(metadata) => returns.extend_from_slice(&[Param::of(Ty::PTR), Param::of(metadata)]),
            CallPass::Indirect => {
                let ty = ty.ok_or_else(|| self.unsupported("missing indirect result type"))?;
                let layout = self.local_layout(ty)?;
                let size = u32::try_from(layout.size).map_err(|_| StageBError::Layout { ty })?;
                let slot = self.builder.slot(size, layout.align.trailing_zeros() as u8, SlotKind::Temp);
                let address = self.builder.slot_addr(slot);
                arguments.insert_shift(0, address);
                indirect = Some(address);
            }
        }
        let unwind = self.unwind_block(unwind)?;
        let value = self.call_target(target, conv, &arguments, &returns, unwind);
        if let Some(dest) = dest {
            match pass {
                CallPass::Ignore => {}
                CallPass::Scalar(_) => self.write(dest, value)?,
                CallPass::Indirect => self.write(dest, indirect.ok_or_else(|| self.unsupported("missing indirect result"))?)?,
                CallPass::Wide(_) => {
                    let words = [self.builder.project(value, 0), self.builder.project(value, 1)];
                    let address = self.address(dest)?;
                    self.write_wide(address, words);
                }
            }
        }
        if let Some(next) = next {
            self.jump(next)?;
        } else {
            self.builder.unreachable();
        }
        Ok(())
    }

    fn drop_one(
        &mut self, place: PlaceId, context: Option<Local>, unwind: Option<Block>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let ty = self.view.places[place.0 as usize].ty;
        if context.is_none() && self.cx.needs_drop(ty, self.tys) == NeedsDrop::No {
            return Ok(());
        }
        let context_ty = context.map(|local| self.view.locals[local.0 as usize].ty);
        let target = self.cx.drop_target(ty, context_ty, self.tys)?;
        let reference = self.builder.reference(RefKind::Func, target.reference);
        let (args, count) = self.drop_arguments(place, context)?;
        self.call_target(Target::Direct(reference), target.conv, &args[..count], &[], unwind);
        Ok(())
    }

    fn drop_arguments(
        &mut self, place: PlaceId, context: Option<Local>,
    ) -> Result<([Ssa; 2], usize), StageBError> {
        let Some(context) = context else {
            return Ok(([self.address(place)?, ZST], 1));
        };
        // DropWith consumes self. A value passed as a scalar must be loaded,
        // and either zero-sized argument takes no machine argument slot.
        let value = self.read(place)?;
        let context = self.read(self.root(context)?)?;
        if value == ZST {
            Ok(([context, ZST], usize::from(context != ZST)))
        } else {
            Ok(([value, context], 1 + usize::from(context != ZST)))
        }
    }

    fn drop_chain(
        &mut self, places: &[PlaceId], context: Option<Local>, unwind: Unwind,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let normal_unwind = self.unwind_block(unwind)?;
        // A panic after one of several field drops must still drop the
        // remaining fields. Shared suffixes keep each field's cleanup code
        // present once regardless of how many preceding drops can panic.
        if places.len() < 2 || matches!(unwind, Unwind::Unreachable | Unwind::Terminate) {
            for &place in places.iter().rev() {
                self.drop_one(place, context, normal_unwind)?;
            }
            return Ok(());
        }
        let mut suffix = scratch(Vec::with_capacity(places.len() - 1), alloc);
        for _ in 1..places.len() {
            suffix.push((
                self.builder.create_block(BlockKind::Cleanup),
                self.builder.create_block(BlockKind::Normal),
            ));
        }
        for (i, &place) in places.iter().enumerate().rev() {
            let handler = if i == 0 { normal_unwind } else { Some(suffix[i - 1].0) };
            self.drop_one(place, context, handler)?;
        }
        let continue_ = self.builder.create_block(BlockKind::Normal);
        self.builder.jump((continue_, &[]));
        let double_panic = self.unwind_block(Unwind::Terminate)?;
        for (i, &(landing, body)) in suffix.iter().enumerate().rev() {
            self.builder.begin(landing);
            let raised = self.builder.param(Ty::PTR);
            self.builder.jump((body, &[raised]));
            self.builder.begin(body);
            let raised = self.builder.param(Ty::PTR);
            self.drop_one(places[i], context, double_panic)?;
            if i != 0 {
                self.builder.jump((suffix[i - 1].1, &[raised]));
            } else if let Unwind::Cleanup(target) = unwind {
                let slot = self.exception.ok_or_else(|| self.unsupported("partial drop unwind storage"))?;
                let addr = self.builder.slot_addr(slot);
                self.builder.store(Flags::NONE, raised, addr, 0, MemAttrs::default());
                self.builder.jump((self.block(target)?.body, &[]));
            } else {
                self.builder.resume(raised);
            }
        }
        self.builder.begin(continue_);
        Ok(())
    }

    fn resume_exception(&mut self) -> Result<(), StageBError> {
        let slot = self.exception.ok_or_else(|| self.unsupported("resume without a landing"))?;
        let addr = self.builder.slot_addr(slot);
        let exception = self.builder.load(Ty::PTR, Flags::NONE, addr, 0, MemAttrs::default());
        self.builder.resume(exception);
        Ok(())
    }

    fn drop_place(
        &mut self, place: PlaceId, context: Option<Local>, bump: bool, declared_drop: bool,
        next: AirBlock, unwind: Unwind,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let ty = self.view.places[place.0 as usize].ty;
        let needs = self.cx.needs_drop(ty, self.tys);
        if context.is_some() && bump && !declared_drop
            && matches!(needs, NeedsDrop::No | NeedsDrop::DropWithBumpElidable)
        {
            self.stats.elided_bump_drops += 1;
            return self.jump(next);
        }
        if context.is_none() && needs == NeedsDrop::No {
            return self.jump(next);
        }
        let mut fields = scratch(Vec::new(), alloc);
        let mut variants = scratch(Vec::new(), alloc);
        let (flag, tag_place) = match self.cx.drop_state(self.statement)? {
            DropState::Uninit => return self.jump(next),
            DropState::Init => { fields.push(place); (None, None) }
            DropState::Maybe(flag) => { fields.push(place); (Some(flag), None) }
            DropState::Partial(places) => { fields.extend_from_slice(places); (None, None) }
            DropState::Enum { tag_place, variants: rows } => {
                for row in rows {
                    let start = fields.len();
                    fields.extend_from_slice(row.fields);
                    variants.push((row.discriminant, start..fields.len()));
                }
                (None, Some(tag_place))
            }
        };
        if let Some(flag) = flag {
            if !matches!(
                self.view.locals.get(flag.0 as usize).map(|local| local.kind),
                Some(LocalKind::DropFlag(_))
            ) {
                return Err(self.unsupported("drop flag local"));
            }
            let flag_place = self.root(flag)?;
            let condition = self.read(flag_place)?;
            let clear = self.builder.iconst(Ty::I1, 0);
            // Both branches leave the place uninitialized, including the edge
            // to a destructor's unwind target.
            self.write(flag_place, clear)?;
            let drop = self.builder.create_block(BlockKind::Normal);
            let mut args = scratch(Vec::new(), alloc);
            self.edge_args(&mut args);
            self.builder.br(Flags::NONE, condition, (drop, &[]), (self.block(next)?.body, &args));
            self.builder.begin(drop);
        }
        if let Some(&bad) = fields.iter().find(|field| field.0 as usize >= self.view.places.len()) {
            return Err(StageBError::Place { place: bad });
        }
        if let Some(tag_place) = tag_place {
            if tag_place.0 as usize >= self.view.places.len() {
                return Err(StageBError::Place { place: tag_place });
            }
            let tag = self.discriminant(tag_place, Ty::I128)?;
            let mut cases = scratch(Vec::with_capacity(variants.len()), alloc);
            for &(discriminant, _) in variants.iter() {
                cases.push((discriminant, (self.builder.create_block(BlockKind::Normal), &[][..])));
            }
            let mut args = scratch(Vec::new(), alloc);
            self.edge_args(&mut args);
            self.builder.switch(tag, (self.block(next)?.body, &args), &cases);
            for ((_, (block, _)), (_, range)) in cases.iter().zip(variants.iter()) {
                self.builder.begin(*block);
                self.drop_chain(&fields[range.clone()], context, unwind)?;
                self.jump(next)?;
            }
            Ok(())
        } else {
            self.drop_chain(&fields, context, unwind)?;
            self.jump(next)
        }
    }

    fn assertion(&mut self, cond: Operand, expected: bool, args: Range, next: AirBlock, unwind: Unwind)
        -> Result<(), StageBError> using alloc: Alloc<'_> {
        let condition = self.operand(cond)?;
        let fail = self.builder.create_block(BlockKind::Cold);
        let mut values = scratch(Vec::new(), alloc);
        self.edge_args(&mut values);
        let passed = (self.block(next)?.body, values.as_slice());
        let failed = (fail, &[][..]);
        let (yes, no) = if expected { (passed, failed) } else { (failed, passed) };
        self.builder.br(Flags::NONE, condition, yes, no);
        self.builder.begin(fail);
        let mut inputs = scratch(Vec::new(), alloc);
        for &operand in &self.view.operands[index_range(args)] {
            let value = self.operand(operand)?;
            if value != ZST { inputs.push(value); }
        }
        let target = self.cx.assert_target(self.statement)?;
        let reference = self.builder.reference(RefKind::Func, target.reference);
        let unwind = self.unwind_block(unwind)?;
        self.call_target(Target::Direct(reference), target.conv, &inputs, &[], unwind);
        self.builder.unreachable();
        Ok(())
    }

    fn inline_asm(&mut self, asm: u32, operands: Range, next: Option<AirBlock>, unwind: Unwind)
        -> Result<(), StageBError> using alloc: Alloc<'_> {
        let arguments = &self.view.operands[index_range(operands)];
        let mut inputs = scratch(Vec::with_capacity(arguments.len()), alloc);
        for &arg in arguments {
            let value = self.operand(arg)?;
            if value == ZST || self.local_layout(self.operand_ty(arg))?.ty.is_none() {
                return Err(self.unsupported("inline assembly input without a scalar register value"));
            }
            inputs.push(value);
        }
        self.cx.inline_asm(&mut self.builder, StageBAsm {
            tables: self.view.lir,
            descriptor: asm,
            inputs: &inputs,
            statement: self.statement,
            has_next: next.is_some(),
            unwind,
        })?;
        if let Some(next) = next {
            self.jump(next)?;
        } else {
            self.builder.unreachable();
        }
        Ok(())
    }

    fn emit_statement(&mut self, stmt: StmtKind, return_pass: CallPass) -> Result<(), StageBError> using alloc: Alloc<'_> {
        match stmt {
            StmtKind::Assign { dest, value } => self.assign(dest, value)?,
            StmtKind::BorrowPlace { dest, place, .. } => {
                let addr = self.address(place)?;
                self.write(dest, addr)?;
            }
            StmtKind::LoadPlace { dest, place } | StmtKind::MovePlace { dest, place } => {
                let value = self.read(place)?;
                self.write(dest, value)?;
            }
            StmtKind::StorePlace { place, value } => {
                let value = self.operand(value)?;
                self.write(place, value)?;
            }
            StmtKind::StorageLive(local) => {
                if let Some(slot) = self.locals[local.0 as usize].slot {
                    self.builder.slot_live(slot);
                }
            }
            StmtKind::StorageDead(local) => {
                if let Some(slot) = self.locals[local.0 as usize].slot {
                    self.builder.slot_dead(slot);
                }
            }
            StmtKind::DropPlace { place, next, unwind } => self.drop_place(place, None, false, false, next, unwind)?,
            StmtKind::DropWith { place, ctx, is_bump_alloc, needs_drop, next, unwind } => {
                self.drop_place(place, Some(ctx), is_bump_alloc, needs_drop, next, unwind)?;
            }
            StmtKind::CallPoly { callee, witness_args, using_args, args, dest, next, unwind } => {
                self.call_poly(callee, witness_args, using_args, args, dest, next, unwind)?;
            }
            StmtKind::Intrinsic { callee, args, dest, next, unwind } => {
                self.call_poly(callee, Range { start: 0, end: 0 }, Range { start: 0, end: 0 }, args, dest, next, unwind)?;
            }
            StmtKind::MakeClosure { dest, callee, captures, .. } => self.make_closure(dest, callee, captures)?,
            StmtKind::InlineAsm { asm, operands, next, unwind } => self.inline_asm(asm, operands, next, unwind)?,
            StmtKind::SetDiscriminant { place, variant } => self.set_tag(place, variant)?,
            StmtKind::Goto(target) => self.jump(target)?,
            StmtKind::SwitchInt { on, cases, otherwise } => {
                let on = self.operand(on)?;
                let mut args = scratch(Vec::new(), alloc);
                self.edge_args(&mut args);
                let mut choices: LinearGuard<Vec<(u128, To<'_>)>, _> = scratch(Vec::new(), alloc);
                for case in &self.view.cases[index_range(cases)] {
                    choices.push((case.value, (self.block(case.target)?.body, &args)));
                }
                self.builder.switch(on, (self.block(otherwise)?.body, &args), &choices);
            }
            StmtKind::Return => {
                if self.plan.is_some_and(|plan| plan.do_machine.is_some()) {
                    let ret = self.root(Local(0))?;
                    let value = self.read(ret)?;
                    self.write_machine_out(value, self.view.places[ret.0 as usize].ty)?;
                    let status = self.builder.iconst(Ty::I64, DO_STATUS_DONE);
                    let point = self.builder.iconst(Ty::I64, 0);
                    self.builder.ret(&[status, point]);
                } else if return_pass == CallPass::Ignore {
                    self.builder.ret(&[]);
                } else {
                    let index = self.view.locals.iter().position(|local| local.kind == LocalKind::Return)
                        .ok_or_else(|| self.unsupported("missing return local"))?;
                    let place = self.root(Local(index as u32))?;
                    let result = self.read(place)?;
                    match return_pass {
                        CallPass::Ignore => unreachable!(),
                        CallPass::Scalar(_) => self.builder.ret(&[result]),
                        CallPass::Wide(metadata) => {
                            let words = self.read_wide(result, metadata);
                            self.builder.ret(&words);
                        }
                        CallPass::Indirect => {
                            let address = self.return_address.ok_or_else(|| self.unsupported("missing result pointer"))?;
                            let size = self.local_layout(self.view.places[place.index()].ty)?.size;
                            self.copy_aggregate(address, result, size);
                            self.builder.ret(&[]);
                        }
                    }
                }
            }
            StmtKind::Assert { cond, expected, msg, next, unwind, .. } => self.assertion(cond, expected, msg, next, unwind)?,
            StmtKind::RefineCheck { cond, next, unwind } => {
                self.assertion(cond, true, Range { start: 0, end: 0 }, next, unwind)?;
            }
            StmtKind::Assume(operand) => {
                let value = self.operand(operand)?;
                self.builder.assume(value);
            }
            StmtKind::Suspend { kind, resume, drop, .. } => {
                let plan = self.plan.ok_or(StageBError::CoroutineLayout)?;
                let point = self.stats.suspends;
                self.stats.suspends += 1;
                let mut pending = [ZST; 2];
                match kind {
                    SuspendKind::Await if plan.do_machine.is_none() => {
                        if let Some(param) = returns.first() {
                            pending[0] = self.tag_bits(param.ty, plan.pending_bits)?;
                        }
                    }
                    SuspendKind::Do { operand, dest } if plan.do_machine.is_some() => {
                        let value = self.operand(operand)?;
                        self.write_machine_out(value, self.operand_ty(operand))?;
                        pending[0] = self.builder.iconst(Ty::I64, DO_STATUS_ASK);
                        pending[1] = self.builder.iconst(Ty::I64, u128::from(point));
                        // LIR suspend edges are parameterless. Their single
                        // predecessor still supplies every live SSA definition.
                        // A normal jump from each bridge supplies the AIR
                        // target's block parameters after reading the answer.
                        let resume_bridge = self.builder.create_block(BlockKind::Normal);
                        let drop_bridge = self.builder.create_block(BlockKind::Normal);
                        self.builder.suspend(point, resume_bridge, drop_bridge, &pending);
                        self.builder.begin(drop_bridge);
                        self.jump(drop)?;
                        self.builder.begin(resume_bridge);
                        let address = self.machine_pointer(1)?;
                        let ty = self.view.places[dest.0 as usize].ty;
                        let answer = match self.local_layout(ty)?.ty {
                            Some(Ty::NONE) => ZST,
                            Some(ty) => self.builder.load(ty, Flags::NONE, address, 0, MemAttrs::default()),
                            None => address,
                        };
                        self.write(dest, answer)?;
                        return self.jump(resume);
                    }
                    _ => return Err(StageBError::CoroutineLayout),
                }
                self.builder.suspend(point, self.block(resume)?.body, self.block(drop)?.body, &pending[..returns.len()]);
            }
            StmtKind::Cancelled => {
                if self.plan.is_none() { return Err(StageBError::CoroutineLayout); }
                self.builder.cancelled();
            }
            StmtKind::Resume => self.resume_exception()?,
            StmtKind::Unreachable => self.builder.unreachable(),
            StmtKind::Terminate => self.builder.trap(0xfe12),
            StmtKind::TwoPhaseActivate(_) | StmtKind::FakeRead(_) | StmtKind::Nop => {}
            _ => return Err(self.unsupported("statement representation")),
        }
        Ok(())
    }
}

enum Target {
    Direct(RefId),
    Indirect(Ssa),
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tys::{AirBodyBuilder, BlockDecl, ClosureKind, ConstDecl, ConstId, ItemId, LocalDecl, Place, RefEntry, Statement};
    use blaze_lir::body::{Bodies, BodyId, Datum, DatumId, DatumReloc, Target as BodyTarget};
    use blaze_lir::eval::{Outcome, Val, run_calls_in, run_in};
    use blaze_sim::{Broken, Config, Planted, Tape, controls, plants};

    #[derive(Debug)]
    enum DropOracle {
        Order,
        Partial,
        Context,
        Bump,
        Exit,
    }

    impl core::fmt::Display for DropOracle {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{self:?}")
        }
    }

    plants! {
        enum DropPlant breaks DropOracle {
            None,
            Reverse => DropOracle::Order,
            SkipField => DropOracle::Partial,
            SkipContext => DropOracle::Context,
            ElideDroppable => DropOracle::Bump,
        }
    }

    struct DropFacts {
        fields: [FieldLayout; 4],
        live: [PlaceId; 4],
        live_len: usize,
        drop_row: u32,
        heap_row: u32,
        skip_context: bool,
        elide_droppable: bool,
    }

    impl StageBLowerCx for DropFacts {
        fn layout_of(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
            let (size, align, kind, fields) = match ty.0 {
                0 => (0, 1, LayoutKind::Scalar(Ty::NONE), &[][..]),
                1 | 6 => (1, 1, LayoutKind::Scalar(Ty::I8), &[][..]),
                2 | 7 => (2, 2, LayoutKind::Scalar(Ty::I16), &[][..]),
                3 => (4, 4, LayoutKind::Scalar(Ty::I32), &[][..]),
                4 => (8, 8, LayoutKind::Scalar(Ty::I64), &[][..]),
                5 => (16, 8, LayoutKind::Aggregate, &self.fields[..]),
                _ => return Err(StageBError::Layout { ty }),
            };
            Ok(TypeLayout { size, align, stride: size, kind, fields })
        }

        fn needs_drop(&mut self, ty: AirTy, _: &PortableTys) -> NeedsDrop {
            if matches!(ty.0, 0 | 6) || (ty.0 == 7 && self.elide_droppable) { NeedsDrop::No }
            else { NeedsDrop::Yes }
        }

        fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
            WitnessPlan::Unavailable
        }

        fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
            Err(StageBError::CoroutineLayout)
        }

        fn drop_target(&mut self, ty: AirTy, context: Option<AirTy>, _: &PortableTys)
            -> Result<DropTarget, StageBError> {
            Ok(DropTarget { reference: ty.0 + if context.is_some() { 100 } else { 0 }, conv: Conv::C })
        }

        fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
            Ok(if statement == self.drop_row {
                DropState::Partial(&self.live[..self.live_len])
            } else if statement == self.heap_row && self.skip_context {
                DropState::Uninit
            } else {
                DropState::Init
            })
        }
    }

    fn add_local(builder: &mut AirBodyBuilder, ty: AirTy, kind: LocalKind) -> PlaceId
    using alloc: Alloc<'_> {
        let local = Local(builder.locals.len() as u32);
        builder.locals.push(LocalDecl {
            ty, kind, mutable: true, drop_context: None, region_alloc: false,
        });
        let place = PlaceId(builder.places.len() as u32);
        builder.places.push(Place { local, parent: None, projection: None, ty });
        place
    }

    fn add_statement(builder: &mut AirBodyBuilder, kind: StmtKind) using alloc: Alloc<'_> {
        builder.statements.push(Statement { kind, span: Span::default() });
    }

    fn end_block(builder: &mut AirBodyBuilder, start: u32) using alloc: Alloc<'_> {
        builder.blocks.push(BlockDecl {
            stmts: Range { start, end: builder.statements.len() as u32 },
            kind: AirBlockKind::Normal,
        });
    }

    fn trace_drops(
        view: View<'_>, raise: Option<u32>, events: &mut [u32; 8],
    ) -> Result<(usize, bool), Broken<DropOracle>> {
        let mut block = Block(0);
        let mut len = 0;
        // Walk normal and exceptional successors in the actual sealed LIR.
        for _ in 0..64 {
            for inst in view.block(block) {
                let mut operands = view.operands(inst);
                match view.op(inst) {
                    op @ (Op::Call | Op::Invoke) => {
                        let reference = view.refs[operands.reference().0 as usize].place;
                        if len == events.len() {
                            return Err(Broken::Oracle(DropOracle::Exit));
                        }
                        events[len] = reference;
                        len += 1;
                        if op == Op::Invoke {
                            operands.sig();
                            let normal = operands.block();
                            let unwind = operands.block();
                            block = if raise == Some(reference) { unwind } else { normal };
                        }
                    }
                    Op::Jump => block = operands.target().block,
                    Op::Return => return Ok((len, false)),
                    Op::Resume => return Ok((len, true)),
                    _ => {}
                }
            }
        }
        Err(Broken::Oracle(DropOracle::Exit))
    }

    fn drop_case(tape: &Tape, plant: impl Planted<DropPlant>) -> Result<(), Broken<DropOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut tys = PortableTys::new();
            let unit = tys.push(PortableTy::Unit);
            let field_tys = [
                tys.push(PortableTy::I8),
                tys.push(PortableTy::I16),
                tys.push(PortableTy::I32),
                tys.push(PortableTy::I64),
            ];
            let tuple = tys.push_list(&field_tys);
            let aggregate_ty = tys.push(PortableTy::Tuple(tuple));
            let trivial = tys.push(PortableTy::U8);
            let nontrivial = tys.push(PortableTy::U16);
            let mut body = AirBodyBuilder::new(tys);
            add_local(&mut body, unit, LocalKind::Return);
            let contextual = add_local(&mut body, trivial, LocalKind::Param(0));
            let heap = add_local(&mut body, trivial, LocalKind::Param(1));
            let bump_droppable = add_local(&mut body, nontrivial, LocalKind::Param(2));
            let context = Local(1);
            let aggregate = add_local(&mut body, aggregate_ty, LocalKind::Var(0));
            let mut live = [PlaceId(0); 4];
            let include_third = tape.coin("third field initialized");
            let raise = if tape.coin("unwind from first drop") && !plant.has(DropPlant::SkipContext)
                && !plant.has(DropPlant::ElideDroppable)
            {
                Some(if include_third { 3 } else { 2 })
            } else {
                None
            };
            let mut live_len = 0;
            for (index, ty) in field_tys.into_iter().enumerate() {
                let place = PlaceId(body.places.len() as u32);
                body.places.push(Place {
                    local: Local(4), parent: Some(aggregate), projection: Some(Proj::Field(index as u32)), ty,
                });
                if index < 2 || (index == 2 && include_third) {
                    live[live_len] = place;
                    live_len += 1;
                    let value = ConstId(body.consts.len() as u32);
                    body.consts.push(ConstDecl { ty, kind: ConstKind::Scalar { bits: index as u128 + 1 } });
                    add_statement(&mut body, StmtKind::Assign { dest: place, value: Value::Use(Operand::Const(value)) });
                }
            }
            let drop_row = body.statements.len() as u32;
            add_statement(&mut body, StmtKind::DropPlace {
                place: aggregate, next: AirBlock(1),
                unwind: if raise.is_some() { Unwind::Continue } else { Unwind::Unreachable },
            });
            end_block(&mut body, 0);
            for (i, (place, bump, needs_drop)) in [
                (contextual, true, false), (heap, false, false),
                (bump_droppable, true, !plant.has(DropPlant::ElideDroppable)),
            ].into_iter().enumerate() {
                let start = body.statements.len() as u32;
                add_statement(&mut body, StmtKind::DropWith {
                    place, ctx: context, is_bump_alloc: bump, needs_drop,
                    next: AirBlock(i as u32 + 2), unwind: Unwind::Unreachable,
                });
                end_block(&mut body, start);
            }
            let start = body.statements.len() as u32;
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, start);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let checked = body.verify().unwrap();
            let mut facts = DropFacts {
                fields: core::array::from_fn(|i| FieldLayout { ty: field_tys[i], offset: [0, 2, 4, 8][i] }),
                live, live_len, drop_row, heap_row: drop_row + 2,
                skip_context: plant.has(DropPlant::SkipContext),
                elide_droppable: plant.has(DropPlant::ElideDroppable),
            };
            if plant.has(DropPlant::Reverse) {
                facts.live[..live_len].reverse();
            }
            if plant.has(DropPlant::SkipField) {
                facts.live_len -= 1;
            }
            let result = lower_stage_a_to_b(
                &checked, &mut facts, StageBOpts { ptr_bits: 64, conv: Conv::C, coroutine_ty: None },
            ).unwrap();
            let mut events = [0; 8];
            let (count, unwound) = trace_drops(result.view(), raise, &mut events)?;
            let n = events[..count].iter().take_while(|&&ref_id| ref_id < 100).count();
            let fail = |violation| Err(Broken::Oracle(violation));
            if n != live_len { return fail(DropOracle::Partial); }
            let expected = if include_third { & [3, 2, 1][..] } else { & [2, 1][..] };
            if &events[..n] != expected { return fail(DropOracle::Order); }
            if unwound != raise.is_some() { return fail(DropOracle::Exit); }
            if result.stats().elided_bump_drops != 1 { return fail(DropOracle::Bump); }
            if !unwound {
                if events.get(n) != Some(&106) { return fail(DropOracle::Context); }
                if &events[n + 1..count] != [107] { return fail(DropOracle::Bump); }
            }
            Ok(())
        }
    }

    #[test]
    fn partial_drop_order_and_contextual_elision_dst() {
        controls(Config::cases(64), |tape, plant: DropPlant| drop_case(tape, plant));
    }

    #[derive(Debug)]
    enum DispatchOracle {
        Niche,
        Witness,
        Closure,
        Coroutine,
    }

    impl core::fmt::Display for DispatchOracle {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{self:?}")
        }
    }

    plants! {
        enum DispatchPlant breaks DispatchOracle {
            None,
            BadDiscriminant => DispatchOracle::Niche,
            WrongVwtOffset => DispatchOracle::Witness,
            SwappedCaptures => DispatchOracle::Closure,
            MissingSuspend => DispatchOracle::Coroutine,
        }
    }

    struct DispatchFacts<'a> {
        enum_: Option<EnumLayout<'a>>,
        niche: bool,
        witness: WitnessPlan,
        captures: &'a [FieldLayout],
        coroutine: Option<CoroutinePlan>,
    }

    impl StageBLowerCx for DispatchFacts<'_> {
        fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
            let (size, align, kind, fields) = match tys.get(ty) {
                Some(PortableTy::U8) => (1, 1, LayoutKind::Scalar(Ty::I8), &[][..]),
                Some(PortableTy::I32) => (4, 4, LayoutKind::Scalar(Ty::I32), &[][..]),
                Some(PortableTy::RawConst(_)) => (8, 8, LayoutKind::Scalar(Ty::PTR), &[][..]),
                Some(PortableTy::Closure { .. }) => (16, 8, LayoutKind::Closure { entry_offset: 0 }, self.captures),
                Some(PortableTy::Adt { .. }) => (
                    if self.niche { 1 } else { 2 }, 1,
                    LayoutKind::Enum(self.enum_.ok_or(StageBError::Layout { ty })?),
                    &[][..],
                ),
                _ => return Err(StageBError::Layout { ty }),
            };
            Ok(TypeLayout { size, align, stride: size, kind, fields })
        }

        fn needs_drop(&mut self, _: AirTy, _: &PortableTys) -> NeedsDrop {
            NeedsDrop::No
        }

        fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
            self.witness
        }

        fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
            self.coroutine.ok_or(StageBError::CoroutineLayout)
        }
    }

    const EMPTY: Range = Range { start: 0, end: 0 };
    const OPTS: StageBOpts = StageBOpts { ptr_bits: 64, conv: Conv::C, coroutine_ty: None };

    fn niche_case(tape: &Tape, plant: impl Planted<DispatchPlant>) -> Result<(), Broken<DispatchOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let variant = tape.below(3, "constructed variant") as u32;
            let payload = tape.range(2..256, "niche-valid payload");
            let mut types = PortableTys::new();
            let byte = types.push(PortableTy::U8);
            let enum_ty = types.push(PortableTy::Adt { item: ItemId(0), args: EMPTY });
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(RefEntry {
                key: [0; 4], name_start: 0, name_end: 0, arity: 0, kind: 0, flags: 0,
            });
            let result = add_local(&mut body, byte, LocalKind::Return);
            let place = add_local(&mut body, enum_ty, LocalKind::Var(0));
            let mut operands = EMPTY;
            if variant == 1 {
                body.consts.push(ConstDecl { ty: byte, kind: ConstKind::Scalar { bits: u128::from(payload) } });
                body.operands.push(Operand::Const(ConstId(0)));
                operands.end = 1;
            }
            add_statement(&mut body, StmtKind::Assign {
                dest: place,
                value: Value::Aggregate { kind: AggregateKind::Adt(variant), ty: enum_ty, operands },
            });
            add_statement(&mut body, StmtKind::Assign { dest: result, value: Value::Discriminant(place) });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let checked = body.verify().unwrap();
            let field = [FieldLayout { ty: byte, offset: 0 }];
            let variants = [&[][..], &field[..], &[][..]];
            let discriminants = [3, 7, 9];
            let niche_disc = if plant.has(DispatchPlant::BadDiscriminant) { [4, 8, 10] } else { discriminants };
            let tags = [
                EnumTag::Explicit { offset: 1, ty: Ty::I8, signed: false, values: &discriminants },
                EnumTag::Niche {
                    offset: 0, ty: Ty::I8, data_variant: 1,
                    values: &[0, 0, 1], discriminants: &niche_disc,
                },
            ];
            for (i, tag) in tags.into_iter().enumerate() {
                let mut facts = DispatchFacts {
                    enum_: Some(EnumLayout { tag, variants: &variants }),
                    niche: i == 1,
                    witness: WitnessPlan::Unavailable,
                    captures: &[],
                    coroutine: None,
                };
                let lowered = lower_stage_a_to_b(&checked, &mut facts, OPTS).unwrap();
                let view = lowered.view();
                let stores = view.ops.iter().filter(|&&op| op == Op::Store as u8).count();
                let wanted_stores = if i == 0 && variant == 1 { 2 } else { 1 };
                let output = run_in(view, &[], 256, alloc).unwrap();
                if stores != wanted_stores || !matches!(output, Outcome::Returned(values)
                    if values.as_slice() == [Val::Int(discriminants[variant as usize])])
                {
                    return Err(Broken::Oracle(DispatchOracle::Niche));
                }
            }
            Ok(())
        }
    }

    #[test]
    fn enum_witness_closure_and_coroutine_dst() {
        controls(Config::cases(64), |tape, plant: DispatchPlant| {
            niche_case(tape, plant)?;
            witness_case(tape, plant)?;
            closure_case(tape, plant)?;
            coroutine_case(tape, plant)
        });
    }

    const WRAPPER: BodyId = BodyId([1; 32]);
    const DISPATCH: BodyId = BodyId([2; 32]);
    const GOOD: BodyId = BodyId([3; 32]);
    const WRONG: BodyId = BodyId([4; 32]);
    const VWT: DatumId = DatumId([5; 32]);

    struct WitnessProgram<'a> {
        dispatch: View<'a>,
        good: View<'a>,
        wrong: View<'a>,
        relocs: [DatumReloc; 2],
    }

    impl Bodies for WitnessProgram<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            match (from, reference.0) {
                (WRAPPER, 1) => Some((DISPATCH, self.dispatch)),
                (DISPATCH, 0) => Some((GOOD, self.good)),
                _ => None,
            }
        }

        fn target(&self, from: BodyId, reference: RefId) -> Option<BodyTarget> {
            match (from, reference.0) {
                (WRAPPER, 0) => Some(BodyTarget::Datum(VWT)),
                (DISPATCH, 0) => Some(BodyTarget::Func(GOOD)),
                _ => None,
            }
        }

        fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
            (id == VWT).then_some(Datum { bytes: &[0; 48], align: 3, relocs: &self.relocs, writable: false })
        }

        fn body(&self, id: BodyId) -> Option<View<'_>> {
            match id {
                GOOD => Some(self.good),
                WRONG => Some(self.wrong),
                _ => None,
            }
        }
    }

    fn witness_case(tape: &Tape, plant: impl Planted<DispatchPlant>) -> Result<(), Broken<DispatchOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let value = tape.below(1024, "witness result");
            let slot = 32 + 8 * tape.below(2, "witness method slot") as u32;
            let other = 72 - slot;
            let mut types = PortableTys::new();
            let byte = types.push(PortableTy::U8);
            let table = types.push(PortableTy::RawConst(byte));
            let int = types.push(PortableTy::I32);
            let mut body = AirBodyBuilder::new(types);
            body.flags = crate::tys::record_flags::HAS_WITNESSES;
            let ret = add_local(&mut body, int, LocalKind::Return);
            let table = add_local(&mut body, table, LocalKind::Param(0));
            let witness = Operand::Copy(table);
            body.operands.push(witness);
            body.callees.push(Callee::WitnessMethod { witness, method: 0 });
            add_statement(&mut body, StmtKind::CallPoly {
                callee: CalleeId(0), witness_args: Range { start: 0, end: 1 }, using_args: EMPTY, args: EMPTY,
                dest: Some(ret), next: Some(AirBlock(1)), unwind: Unwind::Unreachable,
            });
            end_block(&mut body, 0);
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 1);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let body = body.verify().unwrap();
            let returns = [Param::of(Ty::I32)];
            let parameters = [Param::of(Ty::PTR)];
            let make_method = |value| {
                let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &parameters, &returns);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                b.param(Ty::PTR);
                let value = b.iconst(Ty::I32, u128::from(value));
                b.ret(&[value]);
                b.finish_verified().unwrap()
            };
            let good = make_method(value);
            let wrong = make_method(value + 1);
            let mut wrapper: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
            let own_sig = wrapper.sig(Conv::C, Variadic::No, &[], &returns);
            wrapper.set_signature(own_sig);
            let dispatch_sig = wrapper.sig(Conv::C, Variadic::No, &parameters, &returns);
            let entry = wrapper.create_block(BlockKind::Normal);
            wrapper.begin(entry);
            let table_ref = wrapper.reference(RefKind::Vtable, 0);
            let table = wrapper.data_addr(table_ref);
            let dispatch_ref = wrapper.reference(RefKind::Func, 0);
            let reply = wrapper.call(Flags::NONE, dispatch_ref, dispatch_sig, &[table]);
            wrapper.ret(&[reply]);
            let wrapper = wrapper.finish_verified().unwrap();
            let plans = [
                WitnessPlan::Shared {
                    table_arg: 0, method_offset: if plant.has(DispatchPlant::WrongVwtOffset) { other } else { slot },
                    conv: Conv::C,
                },
                WitnessPlan::Monomorphic { reference: 0, pass_witnesses: true, conv: Conv::C },
            ];
            for (i, witness) in plans.into_iter().enumerate() {
                let mut facts = DispatchFacts { enum_: None, niche: false, witness, captures: &[], coroutine: None };
                let lowered = lower_stage_a_to_b(&body, &mut facts, OPTS).unwrap();
                let stats = lowered.stats();
                assert_eq!(stats.shared_witness_calls, u32::from(i == 0));
                assert_eq!(stats.specialized_calls, u32::from(i == 1));
                let (low, high) = if slot < other { (GOOD, WRONG) } else { (WRONG, GOOD) };
                let program = WitnessProgram {
                    dispatch: lowered.view(), good: good.view(), wrong: wrong.view(),
                    relocs: [
                        DatumReloc { offset: 32, target: BodyTarget::Func(low), addend: 0 },
                        DatumReloc { offset: 40, target: BodyTarget::Func(high), addend: 0 },
                    ],
                };
                let output = run_calls_in(wrapper.view(), WRAPPER, &[], 256, &program, alloc).unwrap();
                if !matches!(output, Outcome::Returned(values) if values.as_slice() == [Val::Int(u128::from(value))]) {
                    return Err(Broken::Oracle(DispatchOracle::Witness));
                }
            }
            Ok(())
        }
    }

    fn closure_case(tape: &Tape, plant: impl Planted<DispatchPlant>) -> Result<(), Broken<DispatchOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let kind = [ClosureKind::Fn, ClosureKind::FnMut, ClosureKind::FnOnce]
                [tape.below(3, "closure kind") as usize];
            let lhs = tape.range(16..256, "first capture");
            let rhs = tape.below(16, "second capture");
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let closure_ty = types.push(PortableTy::Closure { item: ItemId(0), ordinal: 0, args: EMPTY });
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(RefEntry {
                key: [0; 4], name_start: 0, name_end: 0, arity: 0, kind: 0, flags: 0,
            });
            let ret = add_local(&mut body, int, LocalKind::Return);
            let first = add_local(&mut body, int, LocalKind::Param(0));
            let second = add_local(&mut body, int, LocalKind::Param(1));
            let env = add_local(&mut body, closure_ty, LocalKind::Var(0));
            for index in 0..2 {
                body.places.push(Place {
                    local: Local(3), parent: Some(env), projection: Some(Proj::Field(index)), ty: int,
                });
            }
            body.operands.extend_from_slice(&[Operand::Copy(first), Operand::Copy(second)]);
            if plant.has(DispatchPlant::SwappedCaptures) {
                body.operands.swap(0, 1);
            }
            body.callees.push(Callee::FnItem { item: ItemId(0), args: EMPTY });
            add_statement(&mut body, StmtKind::MakeClosure {
                dest: env, callee: CalleeId(0), captures: Range { start: 0, end: 2 }, kind,
            });
            add_statement(&mut body, StmtKind::Goto(AirBlock(1)));
            end_block(&mut body, 0);
            add_statement(&mut body, StmtKind::Assign {
                dest: ret, value: Value::Binary {
                    op: BinOp::Sub, lhs: Operand::Copy(PlaceId(4)), rhs: Operand::Copy(PlaceId(5)),
                },
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 2);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let body = body.verify().unwrap();
            let captures = [FieldLayout { ty: int, offset: 8 }, FieldLayout { ty: int, offset: 12 }];
            let mut facts = DispatchFacts {
                enum_: None, niche: false, captures: &captures, coroutine: None,
                witness: WitnessPlan::Monomorphic { reference: 0, pass_witnesses: false, conv: Conv::C },
            };
            let lowered = lower_stage_a_to_b(&body, &mut facts, OPTS).unwrap();
            let view = lowered.view();
            assert_eq!(view.slots.len(), 1);
            assert_eq!(lowered.stats().ssa_promoted_locals, 3);
            let program = WitnessProgram {
                dispatch: view, good: view, wrong: view,
                relocs: [
                    DatumReloc { offset: 32, target: BodyTarget::Func(GOOD), addend: 0 },
                    DatumReloc { offset: 40, target: BodyTarget::Func(WRONG), addend: 0 },
                ],
            };
            let args = [Val::Int(u128::from(lhs)), Val::Int(u128::from(rhs))];
            let output = run_calls_in(view, DISPATCH, &args, 256, &program, alloc).unwrap();
            if !matches!(output, Outcome::Returned(values) if values.as_slice() == [Val::Int(u128::from(lhs - rhs))]) {
                return Err(Broken::Oracle(DispatchOracle::Closure));
            }
            Ok(())
        }
    }

    fn coroutine_case(tape: &Tape, plant: impl Planted<DispatchPlant>) -> Result<(), Broken<DispatchOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let ptr = types.push(PortableTy::RawConst(int));
            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, int, LocalKind::Return);
            add_local(&mut body, ptr, LocalKind::Param(0));
            let kept = add_local(&mut body, int, LocalKind::Var(0));
            body.consts.push(ConstDecl {
                ty: int,
                kind: ConstKind::Scalar { bits: u128::from(tape.below(1024, "spilled local")) },
            });
            let use_kept = Value::Use(Operand::Copy(kept));
            add_statement(&mut body, StmtKind::Assign { dest: kept, value: Value::Use(Operand::Const(ConstId(0))) });
            add_statement(&mut body, StmtKind::Suspend { kind: SuspendKind::Await, resume: AirBlock(1), drop: AirBlock(3) });
            end_block(&mut body, 0);
            add_statement(&mut body, if plant.has(DispatchPlant::MissingSuspend) {
                StmtKind::Goto(AirBlock(2))
            } else {
                StmtKind::Suspend { kind: SuspendKind::Await, resume: AirBlock(2), drop: AirBlock(3) }
            });
            end_block(&mut body, 2);
            add_statement(&mut body, StmtKind::Assign { dest: ret, value: use_kept });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 3);
            add_statement(&mut body, StmtKind::Cancelled);
            end_block(&mut body, 5);
            add_statement(&mut body, StmtKind::Cancelled);
            end_block(&mut body, 6);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let body = body.verify().unwrap();
            let mut facts = DispatchFacts {
                enum_: None, niche: false, captures: &[], witness: WitnessPlan::Unavailable,
                coroutine: Some(CoroutinePlan {
                    state_param: 0, prefix_size: 0, prefix_align: 0, unresumed: AirBlock(4),
                    do_machine: None, pending_bits: 0, expected_tag: None,
                }),
            };
            let lowered = lower_stage_a_to_b(&body, &mut facts, StageBOpts { coroutine_ty: Some(ptr), ..OPTS }).unwrap();
            let layout = lowered.state_layout().unwrap();
            let drop = lowered.drop_glue().unwrap().view();
            if layout.points != 2 || !layout.fields.iter().any(|field| matches!(field.what, coroutine::Saved::Slot(_)))
                || !drop.ops.contains(&(Op::Switch as u8))
            {
                return Err(Broken::Oracle(DispatchOracle::Coroutine));
            }
            Ok(())
        }
    }
}
