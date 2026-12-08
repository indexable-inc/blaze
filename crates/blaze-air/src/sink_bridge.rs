//! Verified AIR to the streaming and optimizing AArch64 backends.

use core::fmt;
use core::alloc::Allocator;

use blaze_emit::opt::direct_isel::{
    DirectFastIselSink, DirectIselError, DirectIselOpts, DirectIselOut, DirectIselStats,
};
use blaze_emit::opt::misel::{MIseOpts, MIseStats, emit_mfunc_ssa_a64};
use blaze_lir::builder::{FuncSink, LirSink, Sink};
use blaze_lir::func::{LirTables, LirTablesView, SlotId, SlotRec};
use blaze_lir::op::{Field, Layout};
use blaze_lir::simplify::{AegraphOpts, AegraphStats, SimplifyError, aegraph_optimize};
use blaze_lir::{
    Block, BlockKind, BuildError, Flags, Func, Op, Ty, Value, Verified, VerifyError, View,
    verify_in,
};
use blaze_own::cap::Vec;
use blaze_own::{AVec, Alloc, DropWith, LinearGuard};
use blaze_tier::record::{FormError, Sealed, encode, seal};
use blaze_tier::{Arch, CallClobbers, Machine, Names, TierError};

use crate::lower_stage_b::VerifiedStageB;
use crate::native::{LirAdapter, NativeEmitError};
use crate::{AirToSink, StageB, VerifiedAir};

#[derive(Debug)]
pub enum SinkBridgeError {
    Air(NativeEmitError),
    Builder(BuildError),
    Verify(VerifyError),
    Simplify(SimplifyError),
    StageBOpt(crate::opt::StageBOptError),
    Direct(DirectIselError),
    Machine(TierError),
    Record(FormError),
    UnsupportedMachine(Machine),
    PointerWidth(u32),
    SinkBlock { expected: Block, actual: Block },
    SinkSlot { expected: SlotId, actual: SlotId },
    OperandWords { inst: u32 },
    LirOpAllocations(u32),
}

impl fmt::Display for SinkBridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl core::error::Error for SinkBridgeError {}

mod proof {
    use super::{StageB, Verified, VerifiedAir, VerifiedStageB};

    pub trait Sealed {}
    impl Sealed for Verified<'_> {}
    impl Sealed for VerifiedStageB<'_> {}
    impl Sealed for VerifiedAir<'_, StageB> {}
}

/// A checked AIR body that can feed a stateful LIR consumer.
pub trait AirLirStream: proof::Sealed {
    fn pointer_width(&self) -> u32;

    /// Full Stage B and rewritten LIR already have a complete, verified stream.
    fn verified_lir(&self) -> Option<Verified<'_>> {
        None
    }

    fn stream_lir<'a, S: LirSink<Alloc<'a>>>(
        &self,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<S::Out, SinkBridgeError>;
}

impl AirToSink {
    pub fn emit_lir<'a, S: LirSink<Alloc<'a>>>(
        air: &impl AirLirStream,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<S::Out, SinkBridgeError> {
        air.stream_lir(sink, alloc)
    }

    /// Stream a verified LIR function into a sink with its own output allocator.
    pub fn emit_verified_lir<A: Allocator + Copy, S: LirSink<A>>(
        lir: Verified<'_>,
        sink: S,
        output: A,
        scratch: Alloc<'_>,
    ) -> Result<S::Out, SinkBridgeError> {
        stream_verified_lir(lir, sink, output, scratch)
    }
}

impl AirLirStream for VerifiedStageB<'_> {
    fn pointer_width(&self) -> u32 {
        self.verified().view().head.ptr_bits
    }

    fn verified_lir(&self) -> Option<Verified<'_>> {
        Some(self.verified())
    }

    fn stream_lir<'a, S: LirSink<Alloc<'a>>>(
        &self,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<S::Out, SinkBridgeError> {
        stream_verified_lir(self.verified(), sink, alloc, alloc)
    }
}

// BLZLIR02 and LTO already verify their rewritten LIR. Reuse the same streaming
// boundary after those passes, where the original Stage B proof no longer applies.
impl AirLirStream for Verified<'_> {
    fn pointer_width(&self) -> u32 {
        self.view().head.ptr_bits
    }

    fn verified_lir(&self) -> Option<Verified<'_>> {
        Some(*self)
    }

    fn stream_lir<'a, S: LirSink<Alloc<'a>>>(
        &self,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<S::Out, SinkBridgeError> {
        stream_verified_lir(*self, sink, alloc, alloc)
    }
}

impl AirLirStream for VerifiedAir<'_, StageB> {
    fn pointer_width(&self) -> u32 {
        64
    }

    fn stream_lir<'a, S: LirSink<Alloc<'a>>>(
        &self,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<S::Out, SinkBridgeError> {
        let mut adapter = LirAdapter::<BuilderSink<S>>::with_sink(alloc, BuilderSink(sink));
        AirToSink::emit(self, &mut adapter).map_err(SinkBridgeError::Air)?;
        adapter.finish_lir().map_err(SinkBridgeError::Air)
    }
}

// Builder requires its state to identify itself as the sink marker. A caller of
// AirLirStream only needs to implement the actual LirSink interface.
struct BuilderSink<S>(S);

impl<'a, S: LirSink<Alloc<'a>>> Sink<Alloc<'a>> for BuilderSink<S> {
    type State = Self;
}

impl<'a, S: LirSink<Alloc<'a>>> LirSink<Alloc<'a>> for BuilderSink<S> {
    type Out = S::Out;

    fn create_block(&mut self, kind: BlockKind) -> Block {
        self.0.create_block(kind)
    }

    fn begin_block(&mut self, block: Block) {
        self.0.begin_block(block);
    }

    fn begin_block_with_tables(&mut self, block: Block, tables: &LirTablesView<'_>) {
        self.0.begin_block_with_tables(block, tables);
    }

    fn push_slot(&mut self, rec: SlotRec) -> SlotId {
        self.0.push_slot(rec)
    }

    fn push_op(
        &mut self,
        val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        extra: &[u32],
        attrs: u32,
        loc: u32,
    ) {
        self.0.push_op(val, op, flags, ty, data, extra, attrs, loc);
    }

    fn push_op_with_tables(
        &mut self,
        val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        extra: &[u32],
        block_fixups: &[u32],
        attrs: u32,
        loc: u32,
        tables: &LirTablesView<'_>,
    ) {
        self.0.push_op_with_tables(
            val, op, flags, ty, data, extra, block_fixups, attrs, loc, tables,
        );
    }

    fn value_ty(&self, val: Value) -> Ty {
        self.0.value_ty(val)
    }

    fn value_count(&self) -> u32 {
        self.0.value_count()
    }

    fn view_with<'v>(&'v self, tables: &'v LirTables<Alloc<'a>>) -> Option<View<'v>> {
        self.0.view_with(tables)
    }

    fn finish(self, tables: LirTables<Alloc<'a>>, places: &[u32]) -> Result<S::Out, BuildError> {
        self.0.finish(tables, places)
    }
}

fn stream_verified_lir<A: Allocator + Copy, S: LirSink<A>>(
    verified: Verified<'_>,
    mut sink: S,
    output: A,
    alloc: Alloc<'_>,
) -> Result<S::Out, SinkBridgeError> {
    let view = verified.view();
    replay_verified_lir::<true, A, S>(view, &mut sink, alloc)?;
    let tables = copy_lir_tables(view, output);
    let mut places = LinearGuard::new(
        with alloc = alloc {
            Vec::with_capacity(view.blocks())
        },
        |places: Vec<u32>| places.drop_with(alloc),
    );
    with alloc = alloc { places.extend_from_iter((0..view.blocks()).map(|index| index as u32)) };
    sink.finish(tables, &places).map_err(SinkBridgeError::Builder)
}

fn replay_verified_lir<const FIXUPS: bool, A: Allocator + Clone, S: LirSink<A>>(
    view: View<'_>,
    sink: &mut S,
    alloc: Alloc<'_>,
) -> Result<(), SinkBridgeError> {
    let table_view = view.tables();
    for (index, &slot) in table_view.slots.iter().enumerate() {
        let expected = SlotId(index as u32);
        let actual = sink.push_slot(slot);
        if actual != expected {
            return Err(SinkBridgeError::SinkSlot { expected, actual });
        }
    }
    let mut fixups = LinearGuard::new(Vec::new(), |fixups: Vec<u32>| fixups.drop_with(alloc));
    for index in 0..view.blocks() {
        let expected = Block(index as u32);
        let actual = sink.create_block(view.block_kind(expected));
        if actual != expected {
            return Err(SinkBridgeError::SinkBlock { expected, actual });
        }
    }
    for index in 0..view.blocks() {
        let block = Block(index as u32);
        sink.begin_block_with_tables(block, &table_view);
        for inst in view.block(block) {
            let val = Value(inst as u32);
            let op = view.op(inst);
            let ty = view.ty(val);
            fixups.clear();
            let (data, extra) = match op.info().layout {
                Layout::None => (0, &[][..]),
                Layout::Data(_) => (view.data[inst], &[][..]),
                Layout::Extra(fields) => {
                    let start = view.data[inst] as usize;
                    let used = extra_words(view, inst, fields, |offset| {
                        if FIXUPS {
                            with alloc = alloc { fixups.push(offset) };
                        }
                    })?;
                    (0, &view.extra[start..start + used])
                }
            };
            sink.push_op_with_tables(
                val, op, view.flags(inst), ty, data, extra, &fixups, view.attrs[inst],
                view.locs[inst], &table_view,
            );
        }
    }
    Ok(())
}

// Decode field extents through the LIR operand reader. Block creation and
// layout order coincide, so the original block words already name the sink's
// blocks. Keep their offsets for sinks that track edge sites.
fn extra_words(
    view: View<'_>,
    inst: usize,
    fields: &[Field],
    mut fixup: impl FnMut(u32),
) -> Result<usize, SinkBridgeError> {
    let mut operands = view.operands(inst);
    let mut last_value = None;
    for &field in fields {
        let at = operands.taken();
        match field {
            Field::Value => last_value = Some(operands.value()),
            Field::Block => {
                fixup(at as u32);
                operands.block();
            }
            Field::Target => {
                fixup(at as u32);
                operands.target();
            }
            Field::Blocks => {
                let blocks = operands.blocks();
                for block in 0..blocks.len() {
                    fixup((at + 1 + block) as u32);
                }
            }
            Field::Cases => {
                let scrutinee = last_value.ok_or(SinkBridgeError::OperandWords { inst: inst as u32 })?;
                let mut next = at + 1;
                for (value, target) in operands.cases(scrutinee) {
                    next += value.len();
                    fixup(next as u32);
                    next += 2 + target.args.len();
                }
            }
            Field::Values => {
                operands.values();
            }
            Field::Mask => {
                operands.mask();
            }
            Field::Const => {
                operands.constant();
            }
            Field::Imm
            | Field::Offset
            | Field::IntCond
            | Field::FloatCond
            | Field::Rmw
            | Field::Ref
            | Field::Sig
            | Field::Slot
            | Field::Intrinsic
            | Field::Asm => {
                operands.word();
            }
        }
    }
    Ok(operands.taken())
}

fn copy_lir_tables<A: Allocator + Copy>(view: View<'_>, alloc: A) -> LirTables<A> {
    macro_rules! copy_from_view {
        ($($field:ident),+ $(,)?) => {{
            let View {
                head,
                ops: _, flags: _, tys: _, data: _, extra: _, attrs: _, locs: _,
                block_starts: _, block_kinds: _,
                $($field,)+
            } = view;
            let mut tables = LirTables::new_in(head, alloc);
            $(tables.$field.extend_from_slice($field);)+
            tables
        }};
    }
    copy_from_view!(
        compounds, compound_tys, sigs, sig_params, param_facts, mem_attrs, ranges, refs, datas,
        data_bytes, data_relocs, data_positions, intrinsics, slots, asms, asm_pieces, asm_operands,
        names, asm_text, spans, span_scopes, span_inlined, variables, scope_parents, inlined,
        features,
    )
}

/// A hot or release tier uses the same optimizer and full V3 machine pipeline.
#[derive(Clone, Copy)]
pub enum EmitTierPolicy<'a> {
    Cold(DirectIselOpts<'a>),
    Hot(MIseOpts<'a>),
}

pub struct ColdStageBEmission<'a> {
    pub record: Sealed<'a>,
    pub clobbers: CallClobbers,
    pub stats: DirectIselStats,
}

pub struct HotStageBEmission<'a> {
    pub record: Sealed<'a>,
    pub clobbers: CallClobbers,
    pub aegraph_stats: AegraphStats,
    pub stage_b_opt_stats: crate::opt::StageBOptStats,
    pub machine_stats: MIseStats,
}

pub enum StageBEmission<'a> {
    Cold(ColdStageBEmission<'a>),
    Hot(HotStageBEmission<'a>),
}

impl<'a> StageBEmission<'a> {
    pub fn record(&self) -> &Sealed<'a> {
        match self {
            Self::Cold(out) => &out.record,
            Self::Hot(out) => &out.record,
        }
    }

    pub fn encode_bzcode10(&self, out: &mut AVec<'_, u8>) {
        encode(self.record(), out);
    }
}

fn check_machine(air: &impl AirLirStream, machine: Machine) -> Result<(), SinkBridgeError> {
    if machine.arch != Arch::Arm64 {
        return Err(SinkBridgeError::UnsupportedMachine(machine));
    }
    let ptr_bits = air.pointer_width();
    if ptr_bits != 64 {
        return Err(SinkBridgeError::PointerWidth(ptr_bits));
    }
    Ok(())
}

pub fn emit_stage_b_cold_direct_isel<'a>(
    air: &impl AirLirStream,
    names: &'a dyn Names,
    opts: DirectIselOpts<'a>,
    alloc: Alloc<'a>,
) -> Result<ColdStageBEmission<'a>, SinkBridgeError> {
    let DirectIselOut { emitted, clobbers, stats } =
        select_stage_b_cold_direct_isel(air, names, opts, alloc)?;
    let record = seal(emitted).map_err(SinkBridgeError::Record)?;
    Ok(ColdStageBEmission { record, clobbers, stats })
}

/// Select cold instructions before sealing, so a caller can attach its source
/// trap rows and external symbol declarations to the resulting code.
pub fn select_stage_b_cold_direct_isel<'a>(
    air: &impl AirLirStream,
    names: &'a dyn Names,
    opts: DirectIselOpts<'a>,
    alloc: Alloc<'a>,
) -> Result<DirectIselOut<'a>, SinkBridgeError> {
    check_machine(air, opts.machine)?;
    let mut sink = DirectFastIselSink::new(names, opts, alloc);
    let selected = match air.verified_lir() {
        Some(lir) => {
            // Verified LIR block IDs are already in layout order. This sink
            // consumes metadata by reference and ignores the fixup directory.
            replay_verified_lir::<false, Alloc<'a>, _>(lir.view(), &mut sink, alloc)?;
            sink.finish_selection()
        }
        None => AirToSink::emit_lir(air, sink, alloc)?,
    };
    let out = selected.map_err(SinkBridgeError::Direct)?;
    if out.stats.lir_op_allocs != 0 {
        return Err(SinkBridgeError::LirOpAllocations(out.stats.lir_op_allocs));
    }
    Ok(out)
}

/// Materialize verified LIR for a hot-tier caller that supplies target-specific
/// legalization, optimization, or ABI policy.
pub fn stage_b_hot_func_sink<'a>(
    air: &impl AirLirStream,
    alloc: Alloc<'a>,
) -> Result<blaze_lir::VerifiedFunc<Alloc<'a>>, SinkBridgeError> {
    let func = AirToSink::emit_lir(air, FuncSink::new_in(alloc), alloc)?;
    blaze_lir::VerifiedFunc::new(func).map_err(SinkBridgeError::Verify)
}

fn optimize_stage_b<'a>(
    air: &impl AirLirStream,
    arch: Arch,
    alloc: Alloc<'a>,
) -> Result<(Func<Alloc<'a>>, AegraphStats, crate::opt::StageBOptStats), SinkBridgeError> {
    let checked = stage_b_hot_func_sink(air, alloc)?;
    let optimized = aegraph_optimize(checked.view(), AegraphOpts::new(true), alloc)
        .map_err(SinkBridgeError::Simplify)?;
    let stage_b = crate::opt::optimize_stage_b_default(optimized.func.view(), arch, alloc)
        .map_err(SinkBridgeError::StageBOpt)?;
    Ok((stage_b.func, optimized.stats, stage_b.stats))
}

pub fn emit_stage_b_hot_func_sink<'a>(
    air: &impl AirLirStream,
    names: &dyn Names,
    mut opts: MIseOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<HotStageBEmission<'a>, SinkBridgeError> {
    check_machine(air, opts.machine)?;
    let (func, aegraph_stats, stage_b_opt_stats) =
        optimize_stage_b(air, opts.machine.arch, alloc)?;
    let verified = verify_in(func.view(), alloc).map_err(SinkBridgeError::Verify)?;
    opts.fast_mode = false;
    let (emitted, clobbers, machine_stats) = emit_mfunc_ssa_a64(verified, names, opts, alloc)
        .map_err(SinkBridgeError::Machine)?;
    let record = seal(emitted).map_err(SinkBridgeError::Record)?;
    Ok(HotStageBEmission { record, clobbers, aegraph_stats, stage_b_opt_stats, machine_stats })
}

pub fn emit_stage_b_to_tier<'a>(
    air: &impl AirLirStream,
    names: &'a dyn Names,
    policy: EmitTierPolicy<'a>,
    alloc: Alloc<'a>,
) -> Result<StageBEmission<'a>, SinkBridgeError> {
    match policy {
        EmitTierPolicy::Cold(opts) => {
            emit_stage_b_cold_direct_isel(air, names, opts, alloc).map(StageBEmission::Cold)
        }
        EmitTierPolicy::Hot(opts) => {
            emit_stage_b_hot_func_sink(air, names, opts, alloc).map(StageBEmission::Hot)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_stage_b::{
        CoroutinePlan, LayoutKind, NeedsDrop, StageBError, StageBLowerCx, StageBOpts, TypeLayout,
        WitnessPlan, lower_stage_a_to_b,
    };
    use crate::tys::{
        AirBody, AirBodyBuilder, AirTy as PortableId, BinOp, BlockDecl, BlockKind as AirBlockKind,
        CalleeId, ConstDecl, ConstId, ConstKind, Local, LocalDecl, LocalKind, Operand,
        Place, PlaceId, PortableTy, PortableTys, Range, Span, Statement, StmtKind, Value as AirValue,
    };
    use crate::{AirFunc, Op as AirOp, Outcome, StageA, Ty as AirTy};
    use blaze_emit::opt::CallMode;
    use blaze_format::SpanRef;
    use blaze_ids::ContentId;
    use blaze_lir::builder::{Builder, Param, Variadic};
    use blaze_lir::eval::{Outcome as LirOutcome, Val, run_in};
    use blaze_lir::func::{Conv, RefKind, SlotKind};
    use blaze_own::testing::heap;
    use blaze_sim::{Broken, Config, Planted, Tape};
    use blaze_tier::{Named, Os, Outside, RoutinePlaces};

    struct FixtureNames;

    impl Names for FixtureNames {
        fn name(&self, _: Outside) -> Option<Named<'_>> {
            None
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    const MACHINE: Machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: 0 };

    fn hot_opts() -> MIseOpts<'static> {
        MIseOpts {
            machine: MACHINE,
            call_mode: CallMode::DirectBl,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: false,
            sfi: None,
        }
    }

    #[test]
    fn lir_stream_preserves_metadata_and_switch_arguments() {
        let alloc = heap().alloc();
        let mut builder = Builder::new_in(64, alloc);
        let param = [Param::of(Ty::I64)];
        let sig = builder.sig(Conv::C, Variadic::No, &param, &param);
        builder.set_signature(sig);
        builder.compound(&[Ty::I64, Ty::I32]);
        builder.reference(RefKind::Func, 0);
        builder.slot(8, 3, SlotKind::Named);

        let finish = builder.create_block(BlockKind::Cold);
        let entry = builder.create_block(BlockKind::Normal);
        builder.begin(entry);
        let input = builder.param(Ty::I64);
        builder.set_loc(Some(SpanRef { anchor: ContentId([9; 32]), index: 4 }));
        let alternate = builder.iconst(Ty::I64, 34);
        builder.switch(input, (finish, &[input]), &[(15, (finish, &[alternate]))]);
        builder.begin(finish);
        let result = builder.param(Ty::I64);
        builder.ret(&[result]);
        let verified = builder.finish_verified().expect("verify switch fixture");
        let output = stream_verified_lir(verified.verified(), FuncSink::new_in(alloc), alloc, alloc)
            .expect("stream switch fixture");
        assert_eq!(output.view(), verified.view());
    }

    fn fixture(alloc: Alloc<'_>) -> AirFunc<StageB> {
        with alloc = alloc {
            let mut air = AirFunc::<StageA>::new(&[AirTy::I64], AirTy::I64);
            let arg = air.push(AirOp::Param, AirTy::I64, &[0]);
            let first = air.push(AirOp::Const, AirTy::I64, &[12, 0]);
            let second = air.push(AirOp::Const, AirTy::I64, &[3, 0]);
            let mask = air.push(AirOp::BitXor, AirTy::I64, &[first, second]);
            let result = air.push(AirOp::BitXor, AirTy::I64, &[arg, mask]);
            air.push(AirOp::Return, AirTy::Unit, &[result]);
            air.lower().expect("checked XOR fixture")
        }
    }

    struct ScalarFacts;

    impl StageBLowerCx for ScalarFacts {
        fn layout_of(
            &mut self,
            ty: PortableId,
            _: &PortableTys,
        ) -> Result<TypeLayout<'_>, StageBError> {
            let lir = match ty.0 {
                0 => Ty::I64,
                1 => Ty::PTR,
                _ => return Err(StageBError::Layout { ty }),
            };
            Ok(TypeLayout {
                size: 8,
                align: 8,
                stride: 8,
                kind: LayoutKind::Scalar(lir),
                fields: &[],
            })
        }

        fn needs_drop(&mut self, _: PortableId, _: &PortableTys) -> NeedsDrop {
            NeedsDrop::No
        }

        fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
            WitnessPlan::Unavailable
        }

        fn coroutine_layout(
            &mut self,
            _: PortableId,
            _: &PortableTys,
        ) -> Result<CoroutinePlan, StageBError> {
            Err(StageBError::CoroutineLayout)
        }
    }

    fn rich_fixture(alloc: Alloc<'_>) -> VerifiedStageB<'_> {
        with alloc = alloc {
            let mut types = PortableTys::new();
            let word = types.push(PortableTy::I64);
            let pointer = types.push(PortableTy::RawConst(word));
            let mut builder = AirBodyBuilder::new(types);
            for (index, (ty, kind)) in [
                (word, LocalKind::Return),
                (word, LocalKind::Param(0)),
                (pointer, LocalKind::Temp(0)),
                (word, LocalKind::Temp(1)),
            ].into_iter().enumerate() {
                builder.locals.push(LocalDecl {
                    ty,
                    kind,
                    mutable: true,
                    drop_context: None,
                    region_alloc: false,
                });
                builder.places.push(Place {
                    local: Local(index as u32),
                    ty,
                    parent: None,
                    projection: None,
                });
            }
            for bits in [12, 3] {
                builder.consts.push(ConstDecl { ty: word, kind: ConstKind::Scalar { bits } });
            }
            for kind in [
                StmtKind::Assign {
                    dest: PlaceId(2),
                    value: AirValue::RawAddress { place: PlaceId(1), mutable: false },
                },
                StmtKind::Assign {
                    dest: PlaceId(3),
                    value: AirValue::Binary {
                        op: BinOp::BitXor,
                        lhs: Operand::Const(ConstId(0)),
                        rhs: Operand::Const(ConstId(1)),
                    },
                },
                StmtKind::Assign {
                    dest: PlaceId(0),
                    value: AirValue::Binary {
                        op: BinOp::BitXor,
                        lhs: Operand::Copy(PlaceId(1)),
                        rhs: Operand::Copy(PlaceId(3)),
                    },
                },
                StmtKind::Return,
            ] {
                builder.statements.push(Statement { kind, span: Span::default() });
            }
            builder.blocks.push(BlockDecl {
                stmts: Range { start: 0, end: 4 },
                kind: AirBlockKind::Normal,
            });
            let body = LinearGuard::new(builder.finish(), |body: AirBody| body.drop_with(alloc));
            let checked = body.verify().expect("verify rich XOR fixture");
            lower_stage_a_to_b(
                &checked,
                &mut ScalarFacts,
                StageBOpts { ptr_bits: 64, conv: Conv::C, coroutine_ty: None },
            )
            .expect("lower rich XOR fixture")
        }
    }

    #[derive(Debug)]
    struct Divergence {
        input: i64,
        expected: i64,
        air: i64,
        hot_lir: i64,
        rich_lir: i64,
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        native: (i64, i64),
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        rich_native: (i64, i64),
    }

    impl fmt::Display for Divergence {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f, "input {} returned AIR {}, hot LIR {}, and rich LIR {}, expected {}",
                self.input, self.air, self.hot_lir, self.rich_lir, self.expected,
            )?;
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            write!(f, ", native cold/hot {:?}, rich native cold/hot {:?}", self.native, self.rich_native)?;
            Ok(())
        }
    }

    blaze_sim::plants! {
        enum BridgePlant breaks Divergence {
            None,
            CorruptHotResult => Divergence { .. },
        }
    }

    #[test]
    fn cold_and_hot_emit_the_same_air_result() {
        let alloc = heap().alloc();
        let air = LinearGuard::new(fixture(alloc), |air: AirFunc<StageB>| air.drop_with(alloc));
        let verified = with alloc = alloc { air.verify() }.expect("verify XOR fixture");

        let cold = emit_stage_b_to_tier(
            &verified,
            &FixtureNames,
            EmitTierPolicy::Cold(DirectIselOpts::new(MACHINE, CallMode::DirectBl)),
            alloc,
        )
        .expect("emit direct AArch64");
        let StageBEmission::Cold(cold_out) = &cold else {
            panic!("cold policy routed to hot emission")
        };
        assert_eq!(cold_out.stats.lir_op_allocs, 0);
        assert!(cold_out.stats.lir_ops_streamed > 0);

        let hot = emit_stage_b_to_tier(
            &verified,
            &FixtureNames,
            EmitTierPolicy::Hot(hot_opts()),
            alloc,
        )
        .expect("emit optimized AArch64");
        let StageBEmission::Hot(hot_out) = &hot else {
            panic!("hot policy routed to cold emission")
        };
        assert!(hot_out.aegraph_stats.constants_folded > 0);
        assert!(!hot_out.machine_stats.fast_path_hit);

        for emission in [&cold, &hot] {
            let mut bytes = AVec::new_in(alloc);
            emission.encode_bzcode10(&mut bytes);
            let reopened = blaze_tier::record::read(&bytes).expect("open emitted bzcode10");
            assert_eq!(reopened.code(), &*emission.record().record().code);
        }
        let (optimized, _, _) =
            optimize_stage_b(&verified, MACHINE.arch, alloc).expect("optimize XOR fixture");

        let rich = rich_fixture(alloc);
        assert!(rich.stats().ssa_promoted_locals > 0);
        assert_eq!(rich.stats().address_taken_locals, 1);
        assert_eq!(rich.view().slots.len(), 1);
        let rich_cold = emit_stage_b_cold_direct_isel(
            &rich, &FixtureNames, DirectIselOpts::new(MACHINE, CallMode::DirectBl), alloc,
        )
        .expect("emit rich XOR directly");
        assert_eq!(rich_cold.stats.lir_op_allocs, 0);
        assert_eq!(rich_cold.stats.lir_ops_streamed as usize, rich.view().len());
        let rich_hot = emit_stage_b_hot_func_sink(&rich, &FixtureNames, hot_opts(), alloc)
            .expect("emit rich XOR through aegraph");
        assert!(rich_hot.aegraph_stats.constants_folded > 0);

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        let native = (map_fixture(cold.record()), map_fixture(hot.record()));
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        let rich_native = (map_fixture(&rich_cold.record), map_fixture(&rich_hot.record));

        blaze_sim::controls(Config::cases(128), |tape: &Tape, plant: BridgePlant| {
            let input = tape.int_in(-1_000_000_i64..=1_000_000, "input");
            let interpreted = LinearGuard::new(
                with alloc = alloc { verified.evaluate(&[input]) }.expect("interpret Stage B"),
                |outcome: Outcome| outcome.drop_with(alloc),
            );
            let input_bits = u128::from(input.cast_unsigned());
            let lir = run_in(optimized.view(), &[Val::Int(input_bits)], 64, alloc)
                .expect("interpret optimized LIR");
            let LirOutcome::Returned(values) = lir else {
                panic!("optimized XOR must return")
            };
            let [Val::Int(bits), Val::Int(0)] = &values[..] else {
                panic!("XOR fixture must return the value and zero status")
            };
            let mut hot_lir = (*bits as u64).cast_signed();
            if plant.has(BridgePlant::CorruptHotResult) {
                hot_lir ^= 1;
            }
            let expected = input ^ 15;
            let rich_value = run_in(rich.view(), &[Val::Int(input_bits)], 64, alloc)
                .expect("interpret rich Stage B");
            let LirOutcome::Returned(rich_values) = rich_value else {
                panic!("rich XOR fixture must return")
            };
            let [Val::Int(bits)] = &rich_values[..] else {
                panic!("rich XOR fixture must return one integer");
            };
            let rich_lir = (*bits as u64).cast_signed();
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            let native = (call_fixture(&native.0, input), call_fixture(&native.1, input));
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            let rich_native = (
                call_rich_fixture(&rich_native.0, input),
                call_rich_fixture(&rich_native.1, input),
            );
            let mismatch = interpreted.value != expected || hot_lir != expected || rich_lir != expected;
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            let mismatch =
                mismatch || native != (expected, expected) || rich_native != (expected, expected);
            if mismatch {
                return Err(Broken::Oracle(Divergence {
                    input,
                    expected,
                    air: interpreted.value,
                    hot_lir,
                    rich_lir,
                    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                    native,
                    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                    rich_native,
                }));
            }
            Ok(())
        });
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn map_fixture(code: &Sealed<'_>) -> blaze_launch_rt::exec::Executable {
        let code = code.record();
        assert!(!code.is_x86_64);
        assert!(code.relocs.is_empty() && code.relro.is_empty() && code.traps.is_empty());
        assert!(code.position_slots.is_empty());
        assert!(u64::from(code.frame) + 16 <= blaze_launch_rt::sys::page().unwrap() as u64);
        blaze_launch_rt::exec::Executable::new(&code.code, 0).expect("map XOR fixture")
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn call_fixture(code: &blaze_launch_rt::exec::Executable, input: i64) -> i64 {
        #[repr(C)]
        struct Return {
            value: i64,
            status: u64,
        }
        #[expect(unsafe_code, reason = "invoke the sealed XOR fixture with its known ABI")]
        // SAFETY: this mapping is only created for fixture(), a verified
        // self-contained leaf with one i64 argument and two return words.
        let result = unsafe { code.as_fn::<extern "C" fn(i64) -> Return>()(input) };
        assert_eq!(result.status, 0);
        result.value
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn call_rich_fixture(code: &blaze_launch_rt::exec::Executable, input: i64) -> i64 {
        #[expect(unsafe_code, reason = "invoke the sealed rich XOR fixture with its known ABI")]
        // SAFETY: this mapping is only created for rich_fixture(), a verified
        // self-contained leaf with one i64 argument and one i64 return.
        unsafe { code.as_fn::<extern "C" fn(i64) -> i64>()(input) }
    }
}
