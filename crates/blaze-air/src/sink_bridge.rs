//! Verified AIR to the streaming and optimizing AArch64 backends.

use core::fmt;
use core::alloc::Allocator;

pub use blaze_emit::opt::direct_isel::{DirectIselOpts, DirectIselOut};
use blaze_emit::opt::direct_isel::{
    DirectFastIselSink, DirectIselError, DirectIselStats, cold_direct_op,
};
use blaze_emit::opt::misel::{MIseOpts, MIseStats, emit_mfunc_ssa_a64};
use blaze_ids::Hasher;
use blaze_lir::builder::{FuncSink, LirSink, Sink};
use blaze_lir::func::{Conv, FnAttrs, LirTables, LirTablesView, NONE, SigId, SigRec, SlotId, SlotRec};
use blaze_lir::op::{Field, Layout};
use blaze_lir::simplify::{AegraphOpts, AegraphStats, SimplifyError, aegraph_optimize};
use blaze_lir::ty::Form;
use blaze_lir::{
    Block, BlockKind, BuildError, Flags, Func, Op, Ty, Value, Verified, VerifyError, View,
    verify_in,
};
use blaze_own::cap::Vec;
use blaze_own::{AVec, Alloc, DropWith, LinearGuard};
use blaze_tier::record::{FormError, Sealed, encode, seal};
pub use blaze_tier::Names;
use blaze_tier::{Arch, CallClobbers, Machine, Named, Outside, RoutinePlaces, TierError};

use crate::lower_stage_b::{
    StageBError, StageBLowerCx, StageBOpts, StageBStats, VerifiedStageB, lower_stage_a_to_sink_in,
};
use crate::native::{LirAdapter, NativeEmitError};
use crate::tys::{Callee, StmtKind, VerifiedAirBody};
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
    OutlinedInternalFastCalls,
    OutlinedHelpersRequireBundle,
    PointerWidth(u32),
    SinkBlock { expected: Block, actual: Block },
    SinkSlot { expected: SlotId, actual: SlotId },
    OperandWords { inst: u32 },
    LirOpAllocations(u32),
    StageB(StageBError),
    StageBMaterialization { verified_funcs: u32, op_block_columns: u32 },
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
    impl<A: core::alloc::Allocator> Sealed for VerifiedStageB<A> {}
    impl Sealed for VerifiedAir<'_, StageB> {}
}

/// A checked AIR body that can feed a stateful LIR consumer.
pub trait AirLirStream: proof::Sealed {
    fn pointer_width(&self) -> u32;

    /// Full Stage B and rewritten LIR already have a complete, verified stream.
    fn verified_lir(&self) -> Option<Verified<'_>> {
        None
    }

    fn stream_lir<'a, O, S: LirSink<Alloc<'a>, Out = O>>(
        &self,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<O, SinkBridgeError>;
}

impl AirToSink {
    pub fn emit_lir<'a, O, S: LirSink<Alloc<'a>, Out = O>>(
        air: &impl AirLirStream,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<O, SinkBridgeError> {
        air.stream_lir(sink, alloc)
    }
}

impl<A: Allocator> AirLirStream for VerifiedStageB<A> {
    fn pointer_width(&self) -> u32 {
        self.verified().view().head.ptr_bits
    }

    fn verified_lir(&self) -> Option<Verified<'_>> {
        Some(self.verified())
    }

    fn stream_lir<'a, O, S: LirSink<Alloc<'a>, Out = O>>(
        &self,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<O, SinkBridgeError> {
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

    fn stream_lir<'a, O, S: LirSink<Alloc<'a>, Out = O>>(
        &self,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<O, SinkBridgeError> {
        stream_verified_lir(*self, sink, alloc, alloc)
    }
}

impl AirLirStream for VerifiedAir<'_, StageB> {
    fn pointer_width(&self) -> u32 {
        64
    }

    fn stream_lir<'a, O, S: LirSink<Alloc<'a>, Out = O>>(
        &self,
        sink: S,
        alloc: Alloc<'a>,
    ) -> Result<O, SinkBridgeError> {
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

pub struct OutlinedCodeRecord<'a> {
    pub kind: crate::opt::OutlinedKind,
    /// The helper's link name, carried by the tier's `Named::Symbol` variant.
    pub symbol: Named<'static>,
    pub record: Sealed<'a>,
    place: u32,
}

pub struct HotStageBEmission<'a> {
    pub record: Sealed<'a>,
    /// Bind these records by symbol when placing the primary record.
    pub outlined_records: Vec<OutlinedCodeRecord<'a>>,
    pub clobbers: CallClobbers,
    pub aegraph_stats: AegraphStats,
    pub stage_b_opt_stats: crate::opt::StageBOptStats,
    pub machine_stats: MIseStats,
}

impl<'a> HotStageBEmission<'a> {
    /// Releases the emission and all of its helper records.
    pub fn drop_with(self, alloc: Alloc<'a>) {
        drop_outlined_records(self.outlined_records, alloc);
    }
}

fn drop_outlined_records(mut records: Vec<OutlinedCodeRecord<'_>>, alloc: Alloc<'_>) {
    records.clear();
    records.drop_with(alloc);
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

    /// Releases the emission and any outlined helper records.
    pub fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Hot(hot) => hot.drop_with(alloc),
            Self::Cold(_) => {}
        }
    }

    /// Encodes a standalone record. Emissions with helpers require symbol binding.
    pub fn encode_bzcode10(&self, out: &mut AVec<'_, u8>) -> Result<(), SinkBridgeError> {
        if matches!(self, Self::Hot(hot) if !hot.outlined_records.is_empty()) {
            return Err(SinkBridgeError::OutlinedHelpersRequireBundle);
        }
        encode(self.record(), out);
        Ok(())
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

/// Cold selection's block directory and size metadata. Planning retains no instructions.
pub struct AirDirectPlan<'a> {
    places: AVec<'a, u32>,
    kinds: AVec<'a, BlockKind>,
    slots: AVec<'a, SlotRec>,
    insts: u32,
}

impl AirDirectPlan<'_> {
    pub fn blocks(&self) -> u32 {
        self.kinds.len() as u32
    }

    pub fn insts(&self) -> u32 {
        self.insts
    }

    pub fn slots(&self) -> &[SlotRec] {
        &self.slots
    }
}

struct PlanSink<'a> {
    alloc: Alloc<'a>,
    tys: AVec<'a, u16>,
    kinds: AVec<'a, BlockKind>,
    edges: AVec<'a, (Block, Block)>,
    current: Block,
    slots: u32,
    eligible: bool,
}

impl<'a> PlanSink<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            tys: AVec::new_in(alloc),
            kinds: AVec::new_in(alloc),
            edges: AVec::new_in(alloc),
            current: Block(NONE),
            slots: 0,
            eligible: true,
        }
    }
}

impl<'a> Sink<Alloc<'a>> for PlanSink<'a> {
    type State = Self;
}

impl<'a> LirSink<Alloc<'a>> for PlanSink<'a> {
    type Out = Option<AirDirectPlan<'a>>;

    fn create_block(&mut self, kind: BlockKind) -> Block {
        let block = Block(self.kinds.len() as u32);
        self.kinds.push(kind);
        self.eligible &= !kind.is_landing();
        block
    }

    fn begin_block(&mut self, block: Block) {
        self.current = block;
    }

    fn push_slot(&mut self, _: SlotRec) -> SlotId {
        let slot = SlotId(self.slots);
        self.slots += 1;
        slot
    }

    fn push_op(&mut self, _: Value, _: Op, _: Flags, ty: Ty, _: u32, _: &[u32], _: u32, _: u32) {
        self.tys.push(ty.0);
    }

    fn push_op_with_tables(
        &mut self, val: Value, op: Op, _: Flags, ty: Ty, data: u32, extra: &[u32],
        fixups: &[u32], _: u32, _: u32, tables: &LirTablesView<'_>,
    ) {
        self.tys.push(ty.0);
        self.eligible = self.eligible
            && direct_op_eligible(self.current, val, op, ty, data, extra, &self.tys, tables);
        if self.eligible {
            self.edges.extend(fixups.iter().map(|&i| (self.current, Block(extra[i as usize]))));
        }
    }

    fn value_ty(&self, val: Value) -> Ty {
        self.tys.get(val.index()).copied().map_or(Ty::NONE, Ty)
    }

    fn value_count(&self) -> u32 {
        self.tys.len() as u32
    }

    fn finish(self, tables: LirTables<Alloc<'a>>, places: &[u32]) -> Result<Self::Out, BuildError> {
        if !self.eligible || self.kinds.is_empty() || places.contains(&NONE)
            || !direct_tables_eligible(&tables.view())
            || has_cycle(places, &self.edges, self.alloc)
        {
            return Ok(None);
        }
        let mut kinds = AVec::new_in(self.alloc);
        kinds.resize(places.len(), BlockKind::Normal);
        for (&place, &kind) in places.iter().zip(&self.kinds) {
            kinds[place as usize] = kind;
        }
        let mut directory = AVec::with_capacity_in(places.len(), self.alloc);
        directory.extend_from_slice(places);
        let mut slots = AVec::with_capacity_in(tables.slots.len(), self.alloc);
        slots.extend_from_slice(&tables.slots);
        Ok(Some(AirDirectPlan {
            places: directory,
            kinds,
            slots,
            insts: self.value_count(),
        }))
    }
}

/// Test the cold direct subset before replaying verified LIR into selection.
/// The operand scan borrows the LIR columns. Only a layout-backward edge
/// requires allocating scratch space to distinguish loops from acyclic CFGs.
pub fn is_verified_lir_direct_eligible(lir: Verified<'_>, alloc: Alloc<'_>) -> bool {
    let view = lir.view();
    let tables = view.tables();
    if view.blocks() == 0 || !direct_tables_eligible(&tables) {
        return false;
    }

    let mut backward_edge = false;
    for index in 0..view.blocks() {
        let block = Block(index as u32);
        if view.block_kind(block).is_landing() {
            return false;
        }
        for inst in view.block(block) {
            let val = Value(inst as u32);
            let op = view.op(inst);
            let (data, extra) = match op.info().layout {
                Layout::None => (0, &[][..]),
                Layout::Data(_) => (view.data[inst], &[][..]),
                Layout::Extra(fields) => {
                    let start = view.data[inst] as usize;
                    let Ok(len) = extra_words(view, inst, fields, |offset| {
                        backward_edge |= view.extra[start + offset as usize] <= block.0;
                    }) else {
                        return false;
                    };
                    (0, &view.extra[start..start + len])
                }
            };
            if !direct_op_eligible(block, val, op, view.ty(val), data, extra, view.tys, &tables) {
                return false;
            }
        }
    }
    !backward_edge || !blaze_lir::summary::FnSummary::compute(view, &alloc).has_loops
}

fn direct_tables_eligible(tables: &LirTablesView<'_>) -> bool {
    tables.head.ptr_bits == 64
        && tables.head.attrs & FnAttrs::NAKED == 0
        && direct_c_signature(tables, SigId(tables.head.sig))
        && !tables.compound_tys.iter().copied().any(soft_float)
        && tables.sig_params.iter().all(|param| direct_call_ty(Ty(param.ty)))
}

fn direct_c_signature(tables: &LirTablesView<'_>, id: SigId) -> bool {
    tables.sigs.get(id.index()).is_some_and(|sig| {
        sig.conv == Conv::C as u8 && sig.bits & SigRec::VARIADIC == 0
    })
}

fn direct_op_eligible(
    block: Block, val: Value, op: Op, ty: Ty, data: u32, extra: &[u32],
    tys: &[u16], tables: &LirTablesView<'_>,
) -> bool {
    use blaze_lir::op::{Word, walk};

    let value_ty = |word: u32| tys.get(word as usize).copied().map_or(Ty::NONE, Ty);
    let operand_ty = |index: usize| extra.get(index).map_or(Ty::NONE, |&word| value_ty(word));
    let data_ty = value_ty(data);
    let permits_vectors = match op {
        Op::Load | Op::Store | Op::Bitcast | Op::Icmp | Op::Select
        | Op::Param | Op::Freeze | Op::Uninit | Op::Jump | Op::Br | Op::Switch
        | Op::Vconst | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Bitmask => true,
        _ => direct_vector_alu(op, ty),
    };
    if !cold_direct_op(op) || soft_float(ty.0) || (ty.is_vector() && !permits_vectors) {
        return false;
    }
    let supported = match op {
        // These are Data(Value) conversions. Load and Store use the selector's
        // supported value types, which includes Q128 and excludes lane masks.
        Op::Sext | Op::Zext => direct_integer(data_ty) && direct_wide_integer(ty),
        Op::Trunc => direct_wide_integer(data_ty) && direct_integer(ty),
        Op::Load => direct_mem_ty(ty),
        Op::Store => direct_mem_ty(operand_ty(0)),
        Op::Bitcast => (direct_q128(data_ty) && direct_q128(ty))
            || (direct_scalar(data_ty) && direct_scalar(ty)),
        Op::Icmp => direct_wide_integer(operand_ty(1))
            || (direct_vector128(operand_ty(1)) && direct_mask(ty)),
        Op::Select => operand_ty(0) == Ty::I1 && direct_mem_ty(ty),
        Op::Param if ty.is_vector() => block != Block(0) && direct_vector_reg(ty),
        Op::Freeze | Op::Uninit if ty.is_vector() => direct_vector_reg(ty),
        Op::Vconst => direct_vector128(ty),
        Op::Splat | Op::Insert => direct_splat(ty),
        Op::Extract => direct_splat(operand_ty(0)),
        Op::Bitmask => direct_mask(data_ty),
        Op::Shuffle => direct_vector128(ty)
            && operand_ty(0) == ty && operand_ty(1) == ty
            && matches!(ty.lanes(), 1 | 2 | 4 | 8 | 16)
            && extra.get(3..).is_some_and(|mask| {
                mask.len() == ty.lanes() as usize && mask.iter().all(|&lane| lane < 2 * ty.lanes())
            }),
        Op::Switch => direct_wide_integer(operand_ty(0)),
        // The prepared direct path does not carry a TLS symbol directory.
        Op::TlsAddr => false,
        _ => true,
    };
    supported && match op.info().layout {
        Layout::Data(Field::Value) => data < val.0 && (!data_ty.is_vector() || (permits_vectors && direct_vector_reg(data_ty))),
        Layout::Extra(fields) => {
            let mut supported = true;
            let walked = walk(extra, fields, ty, tys, &mut |word| {
                match word {
                    Word::Value(v) => {
                        let operand = value_ty(v);
                        supported &= v < val.0 && (!operand.is_vector()
                            || (permits_vectors && direct_vector_reg(operand)));
                    }
                    Word::Of(Field::Sig, sig) if matches!(
                        op, Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect
                    ) => {
                        supported &= tables.sigs.get(sig as usize).is_some_and(|row| {
                            row.conv == Conv::C as u8 && row.bits & SigRec::VARIADIC == 0
                        }) && {
                            let sig = tables.sig(SigId(sig));
                            sig.params.iter().chain(sig.rets).all(|p| direct_call_ty(Ty(p.ty)))
                                && (sig.rets.len() <= 1 || sig.rets.iter().all(|p| Ty(p.ty) != Ty::I128))
                        };
                    }
                    _ => {}
                }
                Ok::<(), core::convert::Infallible>(())
            });
            supported && walked.is_ok_and(|words| words == extra.len())
        }
        _ => true,
    }
}

fn direct_integer(ty: Ty) -> bool {
    matches!(ty, Ty::I1 | Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::PTR)
}

fn direct_wide_integer(ty: Ty) -> bool {
    direct_integer(ty) || ty == Ty::I128
}

fn direct_scalar(ty: Ty) -> bool {
    direct_integer(ty) || matches!(ty, Ty::F32 | Ty::F64)
}

fn direct_call_ty(ty: Ty) -> bool {
    direct_scalar(ty) || ty == Ty::I128
}

fn direct_vector128(ty: Ty) -> bool {
    ty.form() == Form::Vector && ty.bits(64) == 128
}

fn direct_q128(ty: Ty) -> bool {
    ty == Ty::I128 || direct_vector128(ty)
}

fn direct_mem_ty(ty: Ty) -> bool {
    direct_scalar(ty) || direct_q128(ty)
}

fn direct_mask(ty: Ty) -> bool {
    ty.form() == Form::Vector && ty.lane() == Ty::I1 && matches!(ty.lanes(), 2 | 4 | 8 | 16)
}

fn direct_vector_reg(ty: Ty) -> bool {
    direct_vector128(ty) || direct_mask(ty)
}

fn direct_splat(ty: Ty) -> bool {
    direct_vector128(ty)
        && matches!(ty.lane(), Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::I128 | Ty::PTR | Ty::F32 | Ty::F64)
}

fn direct_vector_alu(op: Op, ty: Ty) -> bool {
    if direct_mask(ty) {
        return matches!(op, Op::And | Op::Or | Op::Xor | Op::Not);
    }
    if !direct_splat(ty) {
        return false;
    }
    match ty.lane() {
        Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::PTR => matches!(
            op,
            Op::Add | Op::Sub | Op::UaddSat | Op::UsubSat | Op::SaddSat | Op::SsubSat
            | Op::Mul | Op::Smin | Op::Smax | Op::Umin | Op::Umax
            | Op::And | Op::Or | Op::Xor | Op::Not | Op::Neg | Op::Shl | Op::Lshr | Op::Ashr
        ),
        Ty::F32 | Ty::F64 => matches!(
            op,
            Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Fneg | Op::Fabs | Op::Sqrt
            | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum
        ),
        _ => false,
    }
}

fn soft_float(ty: u16) -> bool {
    use blaze_lir::ty::Scalar;
    matches!(Ty(ty).elem(), Scalar::F16 | Scalar::F128)
}

fn has_cycle(places: &[u32], edges: &[(Block, Block)], alloc: Alloc<'_>) -> bool {
    if edges.iter().all(|&(from, to)| places[from.index()] < places[to.index()]) {
        return false;
    }
    // Kahn's algorithm over the sparse successor lists. Layout-backward edges
    // occur in some acyclic AIR, so a backward edge alone cannot reject it.
    let mut heads = AVec::new_in(alloc);
    let mut preds = AVec::new_in(alloc);
    let mut next = AVec::with_capacity_in(edges.len(), alloc);
    heads.resize(places.len(), NONE);
    preds.resize(places.len(), 0u32);
    for (i, &(from, to)) in edges.iter().enumerate() {
        next.push(core::mem::replace(&mut heads[from.index()], i as u32));
        preds[to.index()] += 1;
    }
    let mut ready = AVec::new_in(alloc);
    ready.extend(preds.iter().enumerate().filter_map(|(i, &n)| (n == 0).then_some(i)));
    let mut visited = 0;
    while let Some(block) = ready.pop() {
        visited += 1;
        let mut edge = heads[block];
        while edge != NONE {
            let pred = &mut preds[edges[edge as usize].1.index()];
            *pred -= 1;
            if *pred == 0 {
                ready.push(edges[edge as usize].1.index());
            }
            edge = next[edge as usize];
        }
    }
    visited != places.len()
}

/// Discover generated references and cold selector eligibility through the
/// Stage B producer before resolving names. Only types and CFG metadata survive
/// individual instruction callbacks.
pub fn plan_stage_a_cold_direct_isel<'a>(
    body: &VerifiedAirBody<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    alloc: Alloc<'a>,
) -> Result<Option<AirDirectPlan<'a>>, SinkBridgeError> {
    let view = body.view();
    if opts.ptr_bits != 64 || opts.conv != Conv::C || opts.coroutine_ty.is_some()
        || view.blocks.iter().any(|block| block.kind != crate::tys::BlockKind::Normal)
        || view.statements.iter().any(|row| match row.kind {
            StmtKind::InlineAsm { .. } | StmtKind::Intrinsic { .. }
            | StmtKind::Suspend { .. } | StmtKind::Cancelled => true,
            StmtKind::CallPoly { callee, .. } => matches!(view.callees[callee.index()], Callee::Intrinsic { .. }),
            _ => false,
        })
    {
        return Ok(None);
    }
    if cx.entry_abi(opts.conv).map_err(SinkBridgeError::StageB)?.variadic.is_some() {
        return Ok(None);
    }
    let sink = PlanSink::new(alloc);
    let (plan, stats) = lower_stage_a_to_sink_in(body, cx, opts, sink, alloc)
        .map_err(SinkBridgeError::StageB)?;
    check_no_materialization(stats)?;
    Ok(plan)
}

fn check_no_materialization(stats: StageBStats) -> Result<(), SinkBridgeError> {
    if stats.verified_func_materializations != 0 || stats.func_sink_op_block_allocs != 0 {
        return Err(SinkBridgeError::StageBMaterialization {
            verified_funcs: stats.verified_func_materializations,
            op_block_columns: stats.func_sink_op_block_allocs,
        });
    }
    Ok(())
}

/// Verify the producer's stream and present the same layout-order block IDs
/// that the selector sees when handed a finished LIR function.
struct ColdAirSink<'p, 'a> {
    plan: &'p AirDirectPlan<'p>,
    verifier: blaze_lir::StreamVerifier<Alloc<'a>>,
    direct: DirectFastIselSink<'a>,
    words: AVec<'a, u32>,
    next_block: u32,
    next_slot: u32,
    changed: bool,
}

impl<'a> Sink<Alloc<'a>> for ColdAirSink<'_, 'a> {
    type State = Self;
}

impl<'a> LirSink<Alloc<'a>> for ColdAirSink<'_, 'a> {
    type Out = Result<DirectIselOut<'a>, DirectIselError>;

    fn create_block(&mut self, kind: BlockKind) -> Block {
        let block = self.verifier.create_block(kind);
        self.changed |= self.plan.places.get(block.index())
            .and_then(|&layout| self.plan.kinds.get(layout as usize)) != Some(&kind);
        block
    }

    fn begin_block(&mut self, _: Block) {
        self.changed = true;
    }

    fn begin_block_with_tables(&mut self, block: Block, tables: &LirTablesView<'_>) {
        let ordinal = self.next_block;
        self.next_block += 1;
        self.changed |= self.plan.places.get(block.index()) != Some(&ordinal);
        self.verifier.begin_block(block, tables);
        if !self.changed && self.verifier.is_valid() {
            <DirectFastIselSink<'a> as LirSink<Alloc<'a>>>::begin_block_with_tables(
                &mut self.direct, Block(ordinal), tables,
            );
        }
    }

    fn push_slot(&mut self, rec: SlotRec) -> SlotId {
        let id = SlotId(self.next_slot);
        self.next_slot += 1;
        self.changed |= self.plan.slots.get(id.index()) != Some(&rec);
        <DirectFastIselSink<'a> as LirSink<Alloc<'a>>>::push_slot(&mut self.direct, rec);
        id
    }

    fn push_op(&mut self, _: Value, _: Op, _: Flags, _: Ty, _: u32, _: &[u32], _: u32, _: u32) {
        self.changed = true;
    }

    fn push_op_with_tables(
        &mut self, val: Value, op: Op, flags: Flags, ty: Ty, data: u32, extra: &[u32],
        fixups: &[u32], attrs: u32, loc: u32, tables: &LirTablesView<'_>,
    ) {
        self.verifier.push_op(val, op, flags, ty, data, extra, attrs, loc, tables);
        if self.changed || !self.verifier.is_valid() {
            return;
        }
        let operands = if fixups.is_empty() {
            extra
        } else {
            self.words.clear();
            self.words.extend_from_slice(extra);
            for &i in fixups {
                let target = &mut self.words[i as usize];
                *target = self.plan.places[*target as usize];
            }
            self.words.as_slice()
        };
        <DirectFastIselSink<'a> as LirSink<Alloc<'a>>>::push_op_with_tables(
            &mut self.direct, val, op, flags, ty, data, operands, &[], attrs, loc, tables,
        );
    }

    fn value_ty(&self, val: Value) -> Ty {
        self.verifier.value_ty(val)
    }

    fn value_count(&self) -> u32 {
        self.verifier.value_count()
    }

    fn finish(self, tables: LirTables<Alloc<'a>>, places: &[u32]) -> Result<Self::Out, BuildError> {
        if self.changed || places != self.plan.places.as_slice()
            || self.value_count() != self.plan.insts || self.next_slot as usize != self.plan.slots.len()
        {
            return Err(BuildError::Operand { op: Op::Param, rule: "a different Stage B layout than planned" });
        }
        self.verifier.finish(&tables.view()).map_err(BuildError::Verify)?;
        Ok(self.direct.finish_selection())
    }
}

/// Select directly from Stage A after the plan's reference directory has been resolved.
pub fn select_stage_a_cold_direct_isel<'a>(
    body: &VerifiedAirBody<'_>,
    cx: &mut impl StageBLowerCx,
    lower: StageBOpts,
    plan: &AirDirectPlan<'_>,
    names: &'a dyn Names,
    opts: DirectIselOpts<'a>,
    alloc: Alloc<'a>,
) -> Result<DirectIselOut<'a>, SinkBridgeError> {
    if opts.machine.arch != Arch::Arm64 {
        return Err(SinkBridgeError::UnsupportedMachine(opts.machine));
    }
    if lower.ptr_bits != 64 {
        return Err(SinkBridgeError::PointerWidth(lower.ptr_bits));
    }
    let mut direct = DirectFastIselSink::new(names, opts, alloc);
    for &kind in &plan.kinds {
        <DirectFastIselSink<'a> as LirSink<Alloc<'a>>>::create_block(&mut direct, kind);
    }
    let sink = ColdAirSink {
        plan,
        verifier: blaze_lir::StreamVerifier::new(alloc),
        direct,
        words: AVec::new_in(alloc),
        next_block: 0,
        next_slot: 0,
        changed: false,
    };
    let (selected, stats) = lower_stage_a_to_sink_in(body, cx, lower, sink, alloc)
        .map_err(SinkBridgeError::StageB)?;
    finish_stage_a_selection(selected, stats)
}

fn finish_stage_a_selection(
    selected: Result<DirectIselOut<'_>, DirectIselError>,
    stats: StageBStats,
) -> Result<DirectIselOut<'_>, SinkBridgeError> {
    check_no_materialization(stats)?;
    let mut out = selected.map_err(SinkBridgeError::Direct)?;
    if out.stats.lir_op_allocs != 0 {
        return Err(SinkBridgeError::LirOpAllocations(out.stats.lir_op_allocs));
    }
    out.stats.verified_func_materializations = stats.verified_func_materializations;
    out.stats.func_sink_op_block_allocs = stats.func_sink_op_block_allocs;
    Ok(out)
}

/// Materialize verified LIR for a hot-tier caller that supplies target-specific
/// legalization, optimization, or ABI policy.
fn stage_b_hot_func_sink<'a>(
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
) -> Result<(crate::opt::StageBOptOutput<'a>, AegraphStats), SinkBridgeError> {
    optimize_stage_b_with_toggles(air, arch, crate::opt::StageBPassToggles::default(), alloc)
}

pub fn optimize_stage_b_with_toggles<'a>(
    air: &impl AirLirStream,
    arch: Arch,
    toggles: crate::opt::StageBPassToggles,
    alloc: Alloc<'a>,
) -> Result<(crate::opt::StageBOptOutput<'a>, AegraphStats), SinkBridgeError> {
    let materialized;
    let view = if let Some(verified) = air.verified_lir() {
        verified.view()
    } else {
        materialized = stage_b_hot_func_sink(air, alloc)?;
        materialized.view()
    };
    let optimized = aegraph_optimize(view, AegraphOpts::new(true), alloc)
        .map_err(SinkBridgeError::Simplify)?;
    let config = crate::opt::StageBOptConfig::for_arch(arch, crate::opt::OptLevel::O3);
    let stage_b = crate::opt::optimize_stage_b_pipeline_with_toggles(optimized.func.view(), &config, toggles, alloc)
        .map_err(SinkBridgeError::StageBOpt)?;
    Ok((stage_b, optimized.stats))
}

struct OutlinedNames<'n> {
    names: &'n dyn Names,
    records: &'n [OutlinedCodeRecord<'n>],
}

impl Names for OutlinedNames<'_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        if let Outside::Func(place) = of
            && let Some(helper) = self.records.iter().find(|helper| helper.place == place)
        {
            return Some(helper.symbol);
        }
        self.names.name(of)
    }

    fn routines(&self) -> RoutinePlaces {
        self.names.routines()
    }
}

pub fn emit_stage_b_hot_func_sink<'a>(
    air: &impl AirLirStream,
    names: &dyn Names,
    mut opts: MIseOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<HotStageBEmission<'a>, SinkBridgeError> {
    check_machine(air, opts.machine)?;
    let (stage_b, aegraph_stats) = optimize_stage_b(air, opts.machine.arch, alloc)?;
    let crate::opt::StageBOptOutput { func, stats: stage_b_opt_stats, outlined_helpers, .. } = stage_b;
    let outlined_helpers = LinearGuard::new(
        outlined_helpers,
        |helpers| crate::opt::drop_outlined_helpers(helpers, alloc),
    );
    let verified = verify_in(func.view(), alloc).map_err(SinkBridgeError::Verify)?;
    opts.fast_mode = false;
    let mut outlined_records = LinearGuard::new(
        with alloc = alloc { Vec::new() },
        |records| drop_outlined_records(records, alloc),
    );
    if !outlined_helpers.is_empty() {
        // Outlining changes instruction indices in both the primary body and its helpers.
        if !opts.internal_fast_calls.is_empty() {
            return Err(SinkBridgeError::OutlinedInternalFastCalls);
        }
        opts.call_clobbers = &[];
        let helper_opts = MIseOpts { internal_fast: false, ..opts };
        let mut bytes = AVec::new_in(alloc);
        // The tier exposes the symbol through its record API, while its type lives
        // in blaze-code. Use an inferred symbol and replace its bytes with the digest.
        let mut symbol_record = blaze_tier::Emitted::new_in(alloc);
        let seed = symbol_record.outside("blaze-air/outlined-helper");
        let mut link_symbol = symbol_record.targets[seed as usize].symbol;
        for helper in outlined_helpers.as_slice() {
            // The outlining pass excludes calls to synthesized helpers from extracted regions.
            let body = verify_in(helper.func.view(), alloc).map_err(SinkBridgeError::Verify)?;
            let (emitted, _, _) = emit_mfunc_ssa_a64(body, names, helper_opts, alloc)
                .map_err(SinkBridgeError::Machine)?;
            let record = seal(emitted).map_err(SinkBridgeError::Record)?;
            let mut symbol = Hasher::new("blaze-air/outlined-helper");
            symbol.update(&helper.ref_id.0.to_le_bytes());
            match helper.kind {
                crate::opt::OutlinedKind::FastPathSlow => {
                    symbol.update(&[0]);
                }
                crate::opt::OutlinedKind::SeseCold(index) => {
                    symbol.update(&[1]).update(&index.to_le_bytes());
                }
            }
            // RefIds are local to a function. Include the canonical record so distinct
            // helper bodies and external bindings cannot share a symbol by construction.
            bytes.clear();
            encode(&record, &mut bytes);
            symbol.update(bytes.as_slice());
            link_symbol.0 = symbol.finish().0;
            let place = func.refs[helper.ref_id.index()].place;
            with alloc = alloc {
                outlined_records.push(OutlinedCodeRecord {
                    kind: helper.kind,
                    symbol: Named::Symbol(link_symbol),
                    record,
                    place,
                });
            }
        }
    }
    let outlined_names = OutlinedNames { names, records: outlined_records.as_slice() };
    let names = if outlined_records.is_empty() { names } else { &outlined_names };
    let (emitted, clobbers, machine_stats) = emit_mfunc_ssa_a64(verified, names, opts, alloc)
        .map_err(SinkBridgeError::Machine)?;
    let record = seal(emitted).map_err(SinkBridgeError::Record)?;
    Ok(HotStageBEmission {
        record,
        outlined_records: LinearGuard::dismiss(outlined_records),
        clobbers,
        aegraph_stats,
        stage_b_opt_stats,
        machine_stats,
    })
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
    use blaze_tier::Os;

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

    fn rich_body(alloc: Alloc<'_>) -> AirBody {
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
            builder.finish()
        }
    }

    const LOWER: StageBOpts = StageBOpts { ptr_bits: 64, conv: Conv::C, coroutine_ty: None };

    #[test]
    fn cold_plan_rejects_unsupported_vector_memory_and_conversions() {
        use blaze_lir::builder::MemAttrs;
        use blaze_lir::ty::Scalar;

        let alloc = heap().alloc();
        let lanes = Ty::vector(Scalar::I16, 8).unwrap();
        let narrow = Ty::vector(Scalar::I8, 8).unwrap();
        let wide = Ty::vector(Scalar::I32, 8).unwrap();
        for (op, ty, eligible) in [
            (Op::Load, narrow, false),
            (Op::Load, lanes, true),
            (Op::Store, lanes, true),
            (Op::Store, Ty::vector(Scalar::I1, 8).unwrap(), false),
            (Op::Sext, wide, false),
            (Op::Zext, wide, false),
            (Op::Trunc, narrow, false),
            (Op::Sext, Ty::I128, true),
            (Op::Zext, Ty::I128, true),
            (Op::Trunc, Ty::I1, true),
        ] {
            let mut builder = Builder::with_sink(64, alloc, PlanSink::new(alloc));
            let signature = builder.sig(Conv::C, Variadic::No, &[], &[]);
            builder.set_signature(signature);
            let block = builder.create_block(BlockKind::Normal);
            let slot = builder.slot(16, 4, SlotKind::Temp);
            builder.begin(block);
            let ptr = builder.slot_addr(slot);
            let attrs = MemAttrs::default();
            match op {
                Op::Load => { builder.load(ty, Flags::NONE, ptr, 0, attrs); }
                Op::Store => {
                    let value = builder.vconst(lanes, &[0; 4]);
                    let value = if ty == lanes { value } else {
                        builder.icmp(blaze_lir::IntCond::Eq, value, value)
                    };
                    builder.store(Flags::NONE, value, ptr, 0, attrs);
                }
                _ => {
                    let value = if ty.is_vector() {
                        builder.vconst(lanes, &[0; 4])
                    } else {
                        builder.iconst(if op == Op::Trunc { Ty::I128 } else { Ty::I8 }, 1)
                    };
                    builder.convert(op, Flags::NONE, ty, value);
                }
            }
            builder.ret(&[]);
            assert_eq!(builder.finish_sink().unwrap().is_some(), eligible, "{op:?} {ty:?}");
        }
    }

    fn rich_fixture(alloc: Alloc<'_>) -> VerifiedStageB<Alloc<'_>> {
        let body = LinearGuard::new(rich_body(alloc), |body: AirBody| body.drop_with(alloc));
        let checked = body.verify().expect("verify rich XOR fixture");
        with alloc = alloc {
            lower_stage_a_to_b(&checked, &mut ScalarFacts, LOWER)
                .expect("lower rich XOR fixture")
        }
    }

    #[test]
    fn stage_a_direct_record_matches_materialized_control() {
        let alloc = heap().alloc();
        let air = LinearGuard::new(rich_body(alloc), |body: AirBody| body.drop_with(alloc));
        let body = air.verify().expect("verify rich XOR fixture");
        let plan = plan_stage_a_cold_direct_isel(&body, &mut ScalarFacts, LOWER, alloc)
            .expect("plan rich XOR fixture").expect("eligible");
        let opts = DirectIselOpts::new(MACHINE, CallMode::DirectBl);
        let streamed = select_stage_a_cold_direct_isel(&body, &mut ScalarFacts, LOWER, &plan, &FixtureNames, opts, alloc)
            .expect("stream rich XOR fixture");
        let materialized = with alloc = alloc {
            lower_stage_a_to_b(&body, &mut ScalarFacts, LOWER).expect("materialize control")
        };
        let replayed = select_stage_b_cold_direct_isel(&materialized, &FixtureNames, opts, alloc)
            .expect("select materialized control");

        assert_eq!(streamed.stats.lir_ops_streamed, plan.insts());
        assert_eq!(streamed.stats.lir_op_allocs, 0);
        assert_eq!(streamed.stats.verified_func_materializations, 0);
        assert_eq!(streamed.stats.func_sink_op_block_allocs, 0);
        assert_eq!(replayed.stats.lir_op_allocs, 0);
        assert_eq!(materialized.stats().verified_func_materializations, 1);
        assert!(materialized.stats().func_sink_op_block_allocs > 0);
        let mut streamed_bytes = AVec::new_in(alloc);
        let mut replayed_bytes = AVec::new_in(alloc);
        encode(&seal(streamed.emitted).expect("seal streamed record"), &mut streamed_bytes);
        // The planted producer emits equally good code after materializing LIR.
        // Run its result through the same acceptance guard as the streaming producer.
        let control = select_stage_b_cold_direct_isel(&materialized, &FixtureNames, opts, alloc)
            .expect("select materializing plant");
        assert!(matches!(
            finish_stage_a_selection(Ok(control), materialized.stats()),
            Err(SinkBridgeError::StageBMaterialization { verified_funcs: 1, op_block_columns })
                if op_block_columns == materialized.stats().func_sink_op_block_allocs
        ));
        encode(&seal(replayed.emitted).expect("seal replayed record"), &mut replayed_bytes);
        assert_eq!(streamed_bytes.as_slice(), replayed_bytes.as_slice());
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
            emission.encode_bzcode10(&mut bytes).expect("encode standalone record");
            let reopened = blaze_tier::record::read(&bytes).expect("open emitted bzcode10");
            assert_eq!(reopened.code(), &*emission.record().record().code);
        }
        let (optimized, _) =
            optimize_stage_b(&verified, MACHINE.arch, alloc).expect("optimize XOR fixture");
        let optimized = optimized.drop_helpers_with(alloc);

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
        hot.drop_with(alloc);
        cold.drop_with(alloc);
        rich_hot.drop_with(alloc);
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
