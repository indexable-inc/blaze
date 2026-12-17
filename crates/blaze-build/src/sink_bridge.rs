//! Cold AArch64 instruction selection from verified lowering or verified LIR.

use core::alloc::Allocator;
use core::fmt;

use blaze_emit::opt::direct_isel::{
    DirectFastIselSink, DirectIselError, DirectIselOpts, DirectIselOut, direct_call_admission,
    direct_entry_admission, direct_op_admission, direct_slot_admitted, direct_type_admitted,
};
use blaze_lir::builder::{FuncSink, LirSink, Sink};
use blaze_lir::func::{Conv, LirTables, LirTablesView, NONE, SigId, SlotId, SlotRec};
use blaze_lir::op::{Field, Layout};
use blaze_lir::{Block, BlockKind, BuildError, Flags, Op, Ty, Value, Verified, View};
use blaze_own::blaze_int::idx;
use blaze_own::cap::{CompactVec, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_tier::{Arch, Machine, Names};
use blaze_typeck::typed_body::{self, Callee, LoweringHints, StmtKind, VerifiedLowering};

use crate::guarded::{Guarded, guard};
use crate::lower_lir::{
    StageBError, StageBLowerCx, StageBOpts, StageBStats, VerifiedStageB,
    lower_lowering_to_b_with_allocator, lower_lowering_to_sink_in,
};

#[derive(Debug)]
pub enum SinkBridgeError {
    Direct(DirectIselError),
    UnsupportedMachine(Machine),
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

fn replay_verified_lir<const FIXUPS: bool, A: Allocator + Clone, S: LirSink<A>>(
    view: View<'_>,
    sink: &mut S,
    alloc: Alloc<'_>,
) -> Result<(), SinkBridgeError> {
    let table_view = view.tables();
    for (index, &slot) in table_view.slots.iter().enumerate() {
        let expected = SlotId(u32::try_from(index).map_err(|_| {
            SinkBridgeError::StageB(StageBError::Build(BuildError::Full { table: "slots" }))
        })?);
        let actual = sink.push_slot(slot);
        if actual != expected {
            return Err(SinkBridgeError::SinkSlot { expected, actual });
        }
    }
    let mut fixups = LinearGuard::new(Vec::new(), |fixups: Vec<u32>| fixups.drop_with(alloc));
    // Verification bounds instructions and extra words by u32, and every
    // block contains an instruction. This also bounds relative fixup offsets.
    let blocks = u32::try_from(view.blocks()).map_err(|_| {
        SinkBridgeError::StageB(StageBError::Build(BuildError::Full { table: "blocks" }))
    })?;
    for index in 0..blocks {
        let expected = Block(index);
        let actual = sink.create_block(view.block_kind(expected));
        if actual != expected {
            return Err(SinkBridgeError::SinkBlock { expected, actual });
        }
    }
    for index in 0..blocks {
        let block = Block(index);
        sink.begin_block_with_tables(block, &table_view);
        for inst in view.block(block) {
            let val = Value(u32::try_from(inst).map_err(|_| {
                SinkBridgeError::StageB(StageBError::Build(BuildError::Full { table: "instructions" }))
            })?);
            let op = view.op(inst);
            let ty = view.ty(val);
            fixups.clear();
            let (data, extra) = replay_operands(view, val, op, |offset, _| {
                if FIXUPS {
                    with alloc = alloc { fixups.push(offset) };
                }
            })?;
            let attrs = *view.attrs.get(inst).ok_or(SinkBridgeError::OperandWords { inst: val.0 })?;
            let loc = *view.locs.get(inst).ok_or(SinkBridgeError::OperandWords { inst: val.0 })?;
            sink.push_op_with_tables(
                val, op, view.flags(inst), ty, data, extra, &fixups, attrs, loc, &table_view,
            );
        }
    }
    Ok(())
}

// Decode field extents through the LIR operand reader. Block creation and
// layout order coincide, so the original block words already name the sink's
// blocks. Keep their offsets for sinks that track edge sites.
fn replay_operands<'a>(
    view: View<'a>,
    val: Value,
    op: Op,
    mut fixup: impl FnMut(u32, Block),
) -> Result<(u32, &'a [u32]), SinkBridgeError> {
    let invalid = || SinkBridgeError::OperandWords { inst: val.0 };
    let data = *view.data.get(val.index()).ok_or_else(invalid)?;
    let fields = match op.info().layout {
        Layout::None => return Ok((0, &[])),
        Layout::Data(_) => return Ok((data, &[])),
        Layout::Extra(fields) => fields,
    };
    let start = usize::try_from(data).map_err(|_| invalid())?;
    let words = view.extra.get(start..).ok_or_else(invalid)?;
    let mut operands = view.try_operands(val.index()).ok_or_else(invalid)?;
    let offset = |at: usize| u32::try_from(at).map_err(|_| invalid());
    let mut last_value = None;
    for &field in fields {
        let at = operands.taken();
        match field {
            Field::Value => last_value = Some(operands.try_value().ok_or_else(invalid)?),
            Field::Block => {
                fixup(offset(at)?, operands.try_block().ok_or_else(invalid)?);
            }
            Field::Target => {
                fixup(offset(at)?, operands.try_target().ok_or_else(invalid)?.block);
            }
            Field::Blocks => {
                let blocks = operands.try_blocks().ok_or_else(invalid)?;
                for index in 0..blocks.len() {
                    let at = at.checked_add(1).and_then(|n| n.checked_add(index)).ok_or_else(invalid)?;
                    fixup(offset(at)?, Block(*words.get(at).ok_or_else(invalid)?));
                }
            }
            Field::Cases => {
                let scrutinee = last_value.ok_or_else(invalid)?;
                let mut next = at.checked_add(1).ok_or_else(invalid)?;
                for (value, target) in operands.try_cases(scrutinee).ok_or_else(invalid)? {
                    next = next.checked_add(value.len()).ok_or_else(invalid)?;
                    fixup(offset(next)?, target.block);
                    next = next.checked_add(2).and_then(|n| n.checked_add(target.args.len()))
                        .ok_or_else(invalid)?;
                }
            }
            Field::Values => {
                operands.try_values().ok_or_else(invalid)?;
            }
            Field::Mask => {
                operands.try_mask().ok_or_else(invalid)?;
            }
            Field::Const => {
                operands.try_constant().ok_or_else(invalid)?;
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
                operands.try_word().ok_or_else(invalid)?;
            }
        }
    }
    Ok((0, words.get(..operands.taken()).ok_or_else(invalid)?))
}

/// Select cold instructions before sealing, so a caller can attach its source
/// trap rows and external symbol declarations to the resulting code.
pub fn select_stage_b_cold_direct_isel<'a>(
    lir: &Verified<'_>,
    names: &'a dyn Names,
    opts: DirectIselOpts<'a>,
    alloc: Alloc<'a>,
) -> Result<DirectIselOut<'a>, SinkBridgeError> {
    if opts.machine.arch != Arch::Arm64 {
        return Err(SinkBridgeError::UnsupportedMachine(opts.machine));
    }
    let ptr_bits = lir.view().head.ptr_bits;
    if ptr_bits != 64 {
        return Err(SinkBridgeError::PointerWidth(ptr_bits));
    }
    let mut sink = DirectFastIselSink::new(names, opts, alloc);
    // Verified block IDs are in layout order, so selection needs no fixups.
    replay_verified_lir::<false, Alloc<'a>, _>(lir.view(), &mut sink, alloc)?;
    let out = sink.finish_selection().map_err(SinkBridgeError::Direct)?;
    if out.stats.lir_op_allocs != 0 {
        return Err(SinkBridgeError::LirOpAllocations(out.stats.lir_op_allocs));
    }
    Ok(out)
}

/// Metadata retained by the ladder alongside the selected machine code.
pub struct AirDirectPlan<'a> {
    blocks: u32,
    slots: Guarded<'a, CompactVec<SlotRec>>,
    normal_calls: Guarded<'a, CompactVec<u32>>,
    insts: u32,
}

impl AirDirectPlan<'_> {
    pub fn blocks(&self) -> u32 { self.blocks }
    pub fn insts(&self) -> u32 { self.insts }
    pub fn slots(&self) -> &[SlotRec] { self.slots.0.as_slice() }

    /// Direct calls from normal blocks, by function directory place.
    pub fn normal_calls(&self) -> &[u32] { self.normal_calls.0.as_slice() }
}

/// Non-coroutine LIR from either ordinary lowering or a rejected direct stream.
pub struct PlainLir<A: Allocator> {
    func: blaze_lir::VerifiedFunc<A>,
    stats: StageBStats,
}

impl<A: Allocator> PlainLir<A> {
    pub fn from_stage_b(lir: VerifiedStageB<A>) -> Result<Self, StageBError> {
        let stats = lir.stats();
        let (func, coroutine) = lir.into_parts();
        if coroutine.is_some() {
            return Err(StageBError::CoroutineLayout);
        }
        Ok(Self { func, stats })
    }

    pub fn verified(&self) -> Verified<'_> { self.func.verified() }
    pub fn stats(&self) -> StageBStats { self.stats }
}

pub enum ColdSelection<'a, O = DirectIselOut<'a>> {
    Direct(AirDirectPlan<'a>, O),
    Materialized(PlainLir<Alloc<'a>>),
}

/// A flat journal keeps borrowed operands and creation-order fixups alive until
/// admission is final. Only a rejected stream builds the columnar function.
enum Event {
    Create(BlockKind),
    Begin(Block),
    Op { op: Op, flags: Flags, data: u32, extra: usize, fixups: usize, attrs: u32, loc: u32 },
}

struct Journal {
    events: Vec<Event>,
    words: Vec<u32>,
    tys: Vec<u16>,
    edges: Vec<(Block, Block)>,
    cold_blocks: CompactVec<u32>,
}

impl DropWith<Alloc<'_>> for Journal {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.cold_blocks.drop_with(alloc);
        self.edges.drop_with(alloc);
        self.tys.drop_with(alloc);
        self.words.drop_with(alloc);
        self.events.drop_with(alloc);
    }
}

impl Journal {
    fn materialize<'a>(
        &self, tables: LirTables<Alloc<'a>>, places: &[u32],
    ) -> Result<PlainLir<Alloc<'a>>, BuildError> {
        let mut sink = FuncSink::new_in(*tables.allocator());
        for &slot in &tables.slots {
            sink.push_slot(slot);
        }
        let mut words = self.words.as_slice();
        for event in self.events.as_slice() {
            match *event {
                Event::Create(kind) => { sink.create_block(kind); }
                Event::Begin(block) => sink.begin_block(block),
                Event::Op { op, flags, data, extra, fixups, attrs, loc } => {
                    let invalid = || BuildError::Operand { op, rule: "truncated operation journal" };
                    let operands = words.get(..extra).ok_or_else(invalid)?;
                    let tail = words.get(extra..).ok_or_else(invalid)?;
                    let offsets = tail.get(..fixups).ok_or_else(invalid)?;
                    words = tail.get(fixups..).ok_or_else(invalid)?;
                    for &offset in offsets {
                        let index = usize::try_from(offset).map_err(|_| invalid())?;
                        let target = Block(*operands.get(index).ok_or(BuildError::Operand {
                            op, rule: "block fixup outside operands",
                        })?);
                        if target.index() >= places.len() {
                            return Err(BuildError::NoSuchBlock { block: target });
                        }
                    }
                    let val = Value(sink.value_count());
                    let ty = Ty(*self.tys.get(val.index()).ok_or_else(invalid)?);
                    sink.push_op_with_tables(
                        val, op, flags, ty, data, operands, offsets,
                        attrs, loc, &tables.view(),
                    );
                }
            }
        }
        let columns = sink.allocated_op_block_columns();
        let func = blaze_lir::VerifiedFunc::new(sink.finish(tables, places)?)
            .map_err(BuildError::Verify)?;
        Ok(PlainLir {
            func,
            stats: StageBStats {
                verified_func_materializations: 1,
                func_sink_op_block_allocs: columns,
                ..StageBStats::default()
            },
        })
    }
}

/// The selector creates an MBlock for each creation-order Block and records
/// layout separately on begin. Keep branch operands symbolic until encoding.
struct ColdAirSink<'a> {
    journal: Guarded<'a, Journal>,
    normal_calls: Guarded<'a, CompactVec<u32>>,
    verifier: blaze_lir::StreamVerifier<Alloc<'a>>,
    direct: DirectFastIselSink<'a>,
    os: blaze_tier::Os,
    internal_fast: bool,
    current: Block,
    eligible: bool,
    error: Option<BuildError>,
}

impl<'a> ColdAirSink<'a> {
    fn new(names: &'a dyn Names, opts: DirectIselOpts<'a>, alloc: Alloc<'a>) -> Self {
        Self {
            journal: guard(Journal {
                events: Vec::new(),
                words: Vec::new(),
                tys: Vec::new(),
                edges: Vec::new(),
                cold_blocks: CompactVec::new(),
            }, alloc),
            normal_calls: guard(CompactVec::new(), alloc),
            verifier: blaze_lir::StreamVerifier::new(alloc),
            direct: DirectFastIselSink::new(names, opts, alloc),
            os: opts.machine.os,
            internal_fast: opts.internal_fast,
            current: Block(NONE),
            eligible: true,
            error: None,
        }
    }
}

impl<'a> Sink<Alloc<'a>> for ColdAirSink<'a> {
    type State = Self;
}

impl<'a> LirSink<Alloc<'a>> for ColdAirSink<'a> {
    type Out = ColdSelection<'a, Result<DirectIselOut<'a>, DirectIselError>>;

    fn create_block(&mut self, kind: BlockKind) -> Block {
        with alloc = self.journal.1 { self.journal.0.events.push(Event::Create(kind)) };
        let id = self.verifier.create_block(kind);
        let direct = <DirectFastIselSink<'a> as LirSink<Alloc<'a>>>::create_block(&mut self.direct, kind);
        // Symbolic branches can use the direct sink only while its IDs agree.
        self.eligible &= id == direct && !kind.is_landing();
        // IDs increase in creation order, even for out-of-order layout.
        if kind == BlockKind::Cold {
            with alloc = self.journal.1 { self.journal.0.cold_blocks.push(id.0); }
        }
        id
    }

    fn begin_block(&mut self, _: Block) {
        self.error.get_or_insert(BuildError::NoSignature);
    }

    fn begin_block_with_tables(&mut self, block: Block, tables: &LirTablesView<'_>) {
        with alloc = self.journal.1 { self.journal.0.events.push(Event::Begin(block)) };
        self.current = block;
        self.verifier.begin_block(block, tables);
        if self.eligible && self.verifier.is_valid() {
            <DirectFastIselSink<'a> as LirSink<Alloc<'a>>>::begin_block_with_tables(
                &mut self.direct, block, tables,
            );
        }
    }

    fn push_slot(&mut self, rec: SlotRec) -> SlotId {
        self.eligible &= direct_slot_admitted(rec);
        <DirectFastIselSink<'a> as LirSink<Alloc<'a>>>::push_slot(&mut self.direct, rec)
    }

    fn push_op(&mut self, _: Value, op: Op, _: Flags, _: Ty, _: u32, _: &[u32], _: u32, _: u32) {
        self.error.get_or_insert(BuildError::Operand { op, rule: "missing operation tables" });
    }

    fn push_op_with_tables(
        &mut self, val: Value, op: Op, flags: Flags, ty: Ty, data: u32, extra: &[u32],
        fixups: &[u32], attrs: u32, loc: u32, tables: &LirTablesView<'_>,
    ) {
        let alloc = self.journal.1;
        let journal = &mut self.journal.0;
        if self.error.is_some() {
            return;
        }
        if val.0 == NONE {
            self.error = Some(BuildError::Full { table: "instructions" });
            return;
        }
        // Fixup metadata is separate from the operands the stream verifier
        // checks. Validate before journaling for both selection and replay.
        for &offset in fixups {
            let Ok(index) = usize::try_from(offset) else {
                self.error = Some(BuildError::Operand { op, rule: "block fixup exceeds address space" });
                return;
            };
            let Some(&target) = extra.get(index) else {
                self.error = Some(BuildError::Operand { op, rule: "block fixup outside operands" });
                return;
            };
            if self.eligible {
                with alloc = alloc { journal.edges.push((self.current, Block(target))) };
            }
        }
        with alloc = alloc {
            journal.events.push(Event::Op {
                op, flags, data, extra: extra.len(), fixups: fixups.len(), attrs, loc,
            });
            journal.words.extend_from_slice(extra);
            journal.words.extend_from_slice(fixups);
            journal.tys.push(ty.0);
        }
        if !self.eligible {
            return;
        }
        self.eligible = direct_op_eligible(val, op, ty, data, extra, &journal.tys, tables, false, Some(self.os));
        if !self.eligible {
            return;
        }
        self.verifier.push_op(val, op, flags, ty, data, extra, attrs, loc, tables);
        if self.verifier.is_valid() {
            // Landing pads already force materialization. Keep places here so
            // the JIT never has to replay the journal or decode machine code.
            if matches!(op, Op::Call | Op::TailCall)
                && journal.cold_blocks.as_slice().binary_search(&self.current.0).is_err()
            {
                let Some(callee) = extra.first().and_then(|&id| tables.refs.get(idx(id))) else {
                    self.error = Some(BuildError::Operand { op, rule: "invalid direct callee" });
                    return;
                };
                with alloc = alloc { self.normal_calls.0.push(callee.place) };
            }
            <DirectFastIselSink<'a> as LirSink<Alloc<'a>>>::push_op_with_tables(
                &mut self.direct, val, op, flags, ty, data, extra, fixups, attrs, loc, tables,
            );
        }
    }

    fn value_ty(&self, val: Value) -> Ty {
        self.journal.0.tys.get(val.index()).copied().map_or(Ty::NONE, Ty)
    }

    // push_op_with_tables rejects NONE before appending the next instruction.
    fn value_count(&self) -> u32 { u32::try_from(self.journal.0.tys.len()).unwrap_or(NONE) }

    fn finish(self, tables: LirTables<Alloc<'a>>, places: &[u32]) -> Result<Self::Out, BuildError> {
        use blaze_lir::func::RefKind;
        if let Some(error) = self.error {
            return Err(error);
        }
        let blocks = u32::try_from(places.len()).map_err(|_| BuildError::Full { table: "blocks" })?;
        let insts = u32::try_from(self.journal.0.tys.len())
            .map_err(|_| BuildError::Full { table: "instructions" })?;
        // Edge list indices reserve NONE as the end marker in has_cycle.
        u32::try_from(self.journal.0.edges.len()).map_err(|_| BuildError::Full { table: "edges" })?;
        let admitted = self.eligible && !places.is_empty() && !places.contains(&NONE)
            && direct_tables_eligible(&tables.view(), self.internal_fast)
            && !tables.refs.iter().any(|r| matches!(RefKind::from_word(r.kind), Some(RefKind::Static | RefKind::Tls)));
        if admitted {
            self.verifier.finish(&tables.view()).map_err(BuildError::Verify)?;
        }
        let journal = &self.journal.0;
        let alloc = self.journal.1;
        let plan = with alloc = alloc {
            if !admitted || has_cycle(places, &journal.edges) {
                return journal.materialize(tables, places).map(ColdSelection::Materialized);
            }
            AirDirectPlan {
                blocks,
                slots: guard(CompactVec::from_slice(&tables.slots), alloc),
                normal_calls: self.normal_calls,
                insts,
            }
        };
        Ok(ColdSelection::Direct(plan, self.direct.finish_selection()))
    }
}

/// Test the cold direct subset before replaying verified LIR into selection.
/// The operand scan borrows the LIR columns. Only a layout-backward edge
/// requires allocating scratch space to distinguish loops from acyclic CFGs.
pub fn is_verified_lir_direct_eligible(
    lir: Verified<'_>,
    os: Option<blaze_tier::Os>,
    internal_fast: bool,
    alloc: Alloc<'_>,
) -> bool {
    let view = lir.view();
    let tables = view.tables();
    if view.blocks() == 0 || !direct_tables_eligible(&tables, internal_fast) {
        return false;
    }

    let mut backward_edge = false;
    let Ok(blocks) = u32::try_from(view.blocks()) else { return false; };
    for index in 0..blocks {
        let block = Block(index);
        if view.block_kind(block).is_landing() {
            return false;
        }
        for inst in view.block(block) {
            let Ok(id) = u32::try_from(inst) else { return false; };
            let val = Value(id);
            let op = view.op(inst);
            let Ok((data, extra)) = replay_operands(view, val, op, |_, target| {
                backward_edge |= target.0 <= block.0;
            }) else {
                return false;
            };
            if !direct_op_eligible(val, op, view.ty(val), data, extra, view.tys, &tables, true, os) {
                return false;
            }
        }
    }
    !backward_edge || !blaze_lir::summary::FnSummary::compute(view, &alloc).has_loops
}

fn direct_tables_eligible(tables: &LirTablesView<'_>, internal_fast: bool) -> bool {
    tables.head.ptr_bits == 64
        && matches!(tables.try_sig(SigId(tables.head.sig)), Some(sig)
            if direct_entry_admission(sig, tables, internal_fast).is_ok())
        && tables.slots.iter().all(|&slot| direct_slot_admitted(slot))
        && tables.compound_tys.iter().all(|&ty| direct_type_admitted(Ty(ty)))
        && tables.sig_params.iter().all(|param| direct_type_admitted(Ty(param.ty)))
}

fn direct_op_eligible(
    val: Value, op: Op, ty: Ty, data: u32, extra: &[u32],
    tys: &[u16], tables: &LirTablesView<'_>, has_tls: bool, os: Option<blaze_tier::Os>,
) -> bool {
    use blaze_lir::op::{Word, walk};

    let value_ty = |v: Value| tys.get(v.index()).copied().map_or(Ty::NONE, Ty);
    if direct_op_admission(op, ty, data, extra, value_ty, has_tls).is_err() {
        return false;
    }
    match op.info().layout {
        Layout::Data(Field::Value) => data < val.0,
        Layout::Extra(fields) => {
            let mut supported = true;
            let walked = walk(extra, fields, ty, tys, &mut |word| {
                match word {
                    Word::Value(v) => supported &= v < val.0,
                    Word::Of(Field::Sig, sig) => {
                        let tail = matches!(op, Op::TailCall | Op::TailCallIndirect);
                        supported &= matches!(tables.try_sig(SigId(sig)), Some(signature)
                            if direct_call_admission(signature, tail, tables, os).is_ok());
                    }
                    Word::Block(_) | Word::Of(..) => {}
                }
                Ok::<(), core::convert::Infallible>(())
            });
            supported && matches!(walked, Ok(words) if words == extra.len())
        }
        Layout::None | Layout::Data(_) => true,
    }
}

// Only a complete acyclic scan admits direct selection. On malformed edges or
// unavailable scratch, require materialization and full LIR verification.
fn has_cycle(places: &[u32], edges: &[(Block, Block)]) -> bool using alloc: Alloc<'_> {
    if edges.iter().all(|&(from, to)| {
        matches!((places.get(from.index()), places.get(to.index())), (Some(a), Some(b)) if a < b)
    }) {
        return false;
    }
    // Kahn's algorithm over the sparse successor lists. Layout-backward edges
    // occur in some acyclic AIR, so a backward edge alone cannot reject it.
    let Ok(heads) = Vec::try_from_elem(NONE, places.len()) else { return true; };
    let mut heads = LinearGuard::new(heads, |v: Vec<u32>| v.drop_with(alloc));
    let Ok(preds) = Vec::try_from_elem(0u32, places.len()) else { return true; };
    let mut preds = LinearGuard::new(preds, |v: Vec<u32>| v.drop_with(alloc));
    let mut next = LinearGuard::new(Vec::new(), |v: Vec<u32>| v.drop_with(alloc));
    if next.try_reserve(edges.len()).is_err() {
        return true;
    }
    for (i, &(from, to)) in edges.iter().enumerate() {
        let Ok(id) = u32::try_from(i) else { return true; };
        if id == NONE { return true; }
        let Some(head) = heads.as_mut_slice().get_mut(from.index()) else { return true; };
        let Some(pred) = preds.as_mut_slice().get_mut(to.index()) else { return true; };
        let Some(count) = pred.checked_add(1) else { return true; };
        next.push(core::mem::replace(head, id));
        *pred = count;
    }
    let mut ready = LinearGuard::new(Vec::new(), |v: Vec<usize>| v.drop_with(alloc));
    for (i, &n) in preds.iter().enumerate() {
        if n == 0 && ready.try_push(i).is_err() {
            return true;
        }
    }
    let mut visited = 0;
    while let Some(block) = ready.pop() {
        visited += 1;
        let Some(&first) = heads.get(block) else { return true; };
        let mut edge = first;
        while edge != NONE {
            let Ok(index) = usize::try_from(edge) else { return true; };
            let Some(&(_, to)) = edges.get(index) else { return true; };
            let Some(pred) = preds.as_mut_slice().get_mut(to.index()) else { return true; };
            let Some(count) = pred.checked_sub(1) else { return true; };
            *pred = count;
            if *pred == 0 && ready.try_push(to.index()).is_err() {
                return true;
            }
            let Some(&successor) = next.get(index) else { return true; };
            edge = successor;
        }
    }
    visited != places.len()
}

/// Select from verified logical statement order, including the materialized path.
pub fn select_lowering_cold_direct_isel<'a>(
    body: VerifiedLowering<'_>,
    mut hints: LoweringHints<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    names: &'a dyn Names,
    selection: DirectIselOpts<'a>,
    alloc: Alloc<'a>,
) -> Result<ColdSelection<'a>, SinkBridgeError> {
    if selection.machine.arch != Arch::Arm64 {
        return Err(SinkBridgeError::UnsupportedMachine(selection.machine));
    }
    let view = body.view();
    if opts.ptr_bits != 64 || opts.conv != Conv::C || opts.coroutine_ty.is_some()
        || *hints.has_landing.get_or_insert_with(|| {
            view.blocks.iter().any(|block| block.kind != typed_body::BlockKind::Normal)
        })
        || hints.has_suspend == Some(true)
        || (0..view.stmt_len()).any(|i| match view.statement_at(i).kind {
            StmtKind::InlineAsm { .. } | StmtKind::Intrinsic { .. }
            | StmtKind::Suspend { .. } | StmtKind::Cancelled => true,
            StmtKind::CallPoly { callee, .. } => {
                matches!(view.callees.get(callee.index()), None | Some(Callee::Intrinsic { .. }))
            }
            StmtKind::Nop | StmtKind::Assign { .. } | StmtKind::BorrowPlace { .. }
            | StmtKind::TwoPhaseActivate(_) | StmtKind::LoadPlace { .. } | StmtKind::StorePlace { .. }
            | StmtKind::MovePlace { .. } | StmtKind::DropPlace { .. } | StmtKind::DropWith { .. }
            | StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::MakeClosure { .. }
            | StmtKind::SwitchInt { .. } | StmtKind::Goto(_) | StmtKind::Return | StmtKind::Resume
            | StmtKind::Unreachable | StmtKind::Assert { .. } | StmtKind::Assume(_)
            | StmtKind::RefineCheck { .. } | StmtKind::SetDiscriminant { .. } | StmtKind::Terminate
            | StmtKind::FakeRead(_) | StmtKind::Deinit(_) | StmtKind::Defer(_) | StmtKind::TailCall { .. } => false,
        })
    {
        return lower_lowering_to_b_with_allocator(body, hints, cx, opts, alloc, alloc)
            .and_then(PlainLir::from_stage_b)
            .map(ColdSelection::Materialized)
            .map_err(SinkBridgeError::StageB);
    }
    let sink = ColdAirSink::new(names, selection, alloc);
    // Eligibility already excluded both Suspend and Cancelled.
    hints.has_suspend = Some(false);
    let (selected, stats) = lower_lowering_to_sink_in(body, hints, cx, opts, sink, alloc)
        .map_err(SinkBridgeError::StageB)?;
    match selected {
        ColdSelection::Direct(plan, out) => Ok(ColdSelection::Direct(plan, finish_stage_a_selection(out, stats)?)),
        ColdSelection::Materialized(mut lir) => {
            check_no_materialization(stats)?;
            lir.stats = StageBStats {
                verified_func_materializations: lir.stats.verified_func_materializations,
                func_sink_op_block_allocs: lir.stats.func_sink_op_block_allocs,
                ..stats
            };
            Ok(ColdSelection::Materialized(lir))
        }
    }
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

#[cfg(test)]
mod tests {
    use super::{
        Alloc, Arch, Block, BlockKind, ColdAirSink, ColdSelection, DirectIselOpts, DropWith, Flags,
        FuncSink, LinearGuard, LirSink, LoweringHints, Machine, Names, Op, Sink, SinkBridgeError, Ty,
        VerifiedStageB, finish_stage_a_selection, fmt, has_cycle, replay_verified_lir,
        select_lowering_cold_direct_isel, select_stage_b_cold_direct_isel, typed_body,
    };
    use crate::lower_lir::{
        CoroutinePlan, LayoutKind, NeedsDrop, StageBError, StageBLowerCx, StageBOpts, TypeLayout,
        WitnessPlan, lower_stage_a_to_b,
    };
    use blaze_emit::opt::CallMode;
    use blaze_emit::opt::misel::{MIseOpts, emit_mfunc_ssa_a64};
    use blaze_format::SpanRef;
    use blaze_ids::ContentId;
    use blaze_lir::builder::{Builder, Param, Variadic};
    use blaze_lir::eval::{Outcome as LirOutcome, Val, run_in};
    use blaze_lir::func::{Conv, RefKind, SlotKind};
    use blaze_lir::simplify::rules::{RuleFuel, apply_rules};
    use blaze_lir::simplify::{AegraphOpts, aegraph_optimize};
    use blaze_own::testing::heap;
    use blaze_sim::{Broken, Config, Planted, Tape};
    use blaze_tier::record::{encoded, seal};
    use blaze_tier::{Named, Os, Outside, RoutinePlaces};
    use blaze_typeck::typed_body::{
        AirBody, AirBodyBuilder, AirTy as PortableId, BinOp, BlockDecl, BlockKind as AirBlockKind,
        CalleeId, ConstDecl, ConstId, ConstKind, Local, LocalDecl, LocalKind, Operand,
        Place, PlaceId, PortableTy, PortableTys, Range, Span, Statement, StmtKind, Value as AirValue,
    };

    #[track_caller]
    fn fixture_ok<T, E: core::fmt::Debug>(result: Result<T, E>, step: &str) -> T {
        match result {
            Ok(value) => value,
            Err(err) => panic!("{step}: {err:?}"),
        }
    }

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
        let tables = builder.tables().clone();
        let verified = fixture_ok(builder.finish_verified(), "verify switch fixture");
        let mut sink = FuncSink::new_in(alloc);
        fixture_ok(replay_verified_lir::<true, _, _>(verified.view(), &mut sink, alloc), "stream switch fixture");
        // Replay creates both blocks in layout order.
        let output = fixture_ok(sink.finish(tables, &[0, 1]), "finish switch fixture");
        assert_eq!(output.view(), verified.view());
    }

    #[derive(Default)]
    struct ScalarFacts {
        visits: core::cell::Cell<u32>,
    }

    impl StageBLowerCx for ScalarFacts {
        fn entry_attrs(&self) -> blaze_lir::func::FnAttrs {
            self.visits.set(self.visits.get() + 1);
            blaze_lir::func::FnAttrs::default()
        }

        fn layout_of(
            &mut self,
            ty: PortableId,
            _: &PortableTys,
        ) -> Result<TypeLayout<'_>, StageBError> {
            let lir = match ty.0 {
                0 => Ty::I64,
                1 => Ty::PTR,
                2.. => return Err(StageBError::Layout { ty }),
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

    fn rich_body(alloc: Alloc<'_>) -> AirBodyBuilder {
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
                    local: Local(fixture_ok(u32::try_from(index), "local index")),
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
            builder
        }
    }

    const LOWER: StageBOpts = StageBOpts { ptr_bits: 64, conv: Conv::C, coroutine_ty: None };

    #[test]
    fn cycle_scan_releases_scratch_and_skips_forward_edges() {
        let counting = blaze_own::testing::Counting::new(heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        let places = [0, 1, 2];
        let edges = [(Block(0), Block(2)), (Block(2), Block(1)), (Block(1), Block(2))];
        with alloc = erased.handle() {
            assert!(!has_cycle(&places, &edges[..1]));
            assert_eq!(counting.allocations(), 0);
            assert!(!has_cycle(&places, &edges[..2]));
            fixture_ok(counting.check(), "acyclic scan released scratch");
            assert!(has_cycle(&places, &edges));
            fixture_ok(counting.check(), "cyclic scan released scratch");
        }
    }

    #[test]
    fn streamed_calls_keep_only_normal_block_places() {
        struct Calls;
        impl Names for Calls {
            fn name(&self, _: Outside) -> Option<Named<'_>> { Some(Named::C("callee")) }
            fn routines(&self) -> RoutinePlaces { RoutinePlaces::NONE }
        }
        let alloc = heap().alloc();
        let opts = DirectIselOpts::new(MACHINE, CallMode::DirectBl);
        let mut b = Builder::with_sink(64, alloc, ColdAirSink::new(&Calls, opts, alloc));
        let word = [Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &word, &word);
        b.set_signature(sig);
        let hot = b.reference(RefKind::Func, 8);
        let cold = b.reference(RefKind::Func, 9);
        let entry = b.create_block(BlockKind::Normal);
        let error = b.create_block(BlockKind::Cold);
        let normal = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let cond = b.icmp(blaze_lir::IntCond::Eq, x, zero);
        b.br(Flags::NONE, cond, (error, &[]), (normal, &[]));
        for (block, callee) in [(normal, hot), (error, cold)] {
            b.begin(block);
            let y = b.call(Flags::NONE, callee, sig, &[x]);
            b.ret(&[y]);
        }
        let ColdSelection::Direct(plan, selected) = fixture_ok(b.finish_sink(), "verify calls") else {
            panic!("expected eligible direct calls");
        };
        fixture_ok(selected, "select calls");
        assert_eq!(plan.normal_calls(), &[8]);
    }

    #[test]
    fn forward_branch_fixups_match_layout_order_selection() {
        fn branch<'a, S: Sink<Alloc<'a>>>(builder: &mut Builder<Alloc<'a>, S>) {
            let word = [Param::of(Ty::I64)];
            let sig = builder.sig(Conv::C, Variadic::No, &word, &word);
            builder.set_signature(sig);
            let entry = builder.create_block(BlockKind::Normal);
            let zero = builder.create_block(BlockKind::Normal);
            let nonzero = builder.create_block(BlockKind::Normal);
            builder.begin(entry);
            let input = builder.param(Ty::I64);
            let constant = builder.iconst(Ty::I64, 0);
            let cond = builder.icmp(blaze_lir::IntCond::Eq, input, constant);
            builder.br(Flags::NONE, cond, (zero, &[]), (nonzero, &[]));
            builder.begin(nonzero);
            let yes = builder.iconst(Ty::I64, 7);
            builder.ret(&[yes]);
            builder.begin(zero);
            let no = builder.iconst(Ty::I64, 11);
            builder.ret(&[no]);
        }

        let alloc = heap().alloc();
        let opts = DirectIselOpts::new(MACHINE, CallMode::DirectBl);
        let mut direct = Builder::with_sink(64, alloc, ColdAirSink::new(&FixtureNames, opts, alloc));
        branch(&mut direct);
        let ColdSelection::Direct(plan, selected) = fixture_ok(direct.finish_sink(), "verify branches") else {
            panic!("expected eligible branches");
        };
        let selected = fixture_ok(selected, "select symbolic edges");
        let mut control = Builder::new_in(64, alloc);
        branch(&mut control);
        let verified = fixture_ok(control.finish_verified(), "materialize branches");
        let control = fixture_ok(
            select_stage_b_cold_direct_isel(&verified.verified(), &FixtureNames, opts, alloc),
            "select layout-order edges",
        );
        assert_eq!(plan.blocks(), 3);
        assert_eq!(selected.emitted.code.as_slice(), control.emitted.code.as_slice());
        assert_eq!(selected.emitted.relocs.as_slice(), control.emitted.relocs.as_slice());
    }

    #[test]
    fn cold_sink_checks_vector_memory_and_conversion_widths() {
        use blaze_lir::builder::MemAttrs;
        use blaze_lir::ty::Scalar;

        let alloc = heap().alloc();
        let vector = |elem| match Ty::vector(elem, 8) {
            Some(ty) => ty,
            None => panic!("expected eight-lane vector"),
        };
        let lanes = vector(Scalar::I16);
        let narrow = vector(Scalar::I8);
        let wide = vector(Scalar::I32);
        #[derive(Clone, Copy, Debug)]
        enum Case { Load, Store, Convert(Op) }

        for (op, ty, eligible) in [
            // Partial vectors use integer memory operations. Packed masks
            // and vectors wider than a NEON register require materialization.
            (Case::Load, narrow, true),
            (Case::Load, lanes, true),
            (Case::Load, wide, false),
            (Case::Store, lanes, true),
            (Case::Store, vector(Scalar::I1), false),
            (Case::Convert(Op::Sext), wide, false),
            (Case::Convert(Op::Zext), wide, false),
            (Case::Convert(Op::Trunc), narrow, true),
            (Case::Convert(Op::Sext), Ty::I128, true),
            (Case::Convert(Op::Zext), Ty::I128, true),
            (Case::Convert(Op::Trunc), Ty::I1, true),
        ] {
            let opts = DirectIselOpts::new(MACHINE, CallMode::DirectBl);
            let mut builder = Builder::with_sink(64, alloc, ColdAirSink::new(&FixtureNames, opts, alloc));
            let signature = builder.sig(Conv::C, Variadic::No, &[], &[]);
            builder.set_signature(signature);
            let block = builder.create_block(BlockKind::Normal);
            let slot = builder.slot(32, 4, SlotKind::Temp);
            builder.begin(block);
            let ptr = builder.slot_addr(slot);
            let attrs = MemAttrs::default();
            match op {
                Case::Load => { builder.load(ty, Flags::NONE, ptr, 0, attrs); }
                Case::Store => {
                    let value = builder.vconst(lanes, &[0; 4]);
                    let value = if ty == lanes { value } else {
                        builder.icmp(blaze_lir::IntCond::Eq, value, value)
                    };
                    builder.store(Flags::NONE, value, ptr, 0, attrs);
                }
                Case::Convert(op) => {
                    let value = if ty.is_vector() {
                        builder.vconst(lanes, &[0; 4])
                    } else {
                        builder.iconst(if op == Op::Trunc { Ty::I128 } else { Ty::I8 }, 1)
                    };
                    builder.convert(op, Flags::NONE, ty, value);
                }
            }
            builder.ret(&[]);
            let selection = fixture_ok(builder.finish_sink(), "verify vector fixture");
            let direct = match selection {
                ColdSelection::Direct(_, selected) => {
                    fixture_ok(selected, "emit admitted operation");
                    true
                }
                ColdSelection::Materialized(lir) => {
                    assert!(!super::is_verified_lir_direct_eligible(
                        lir.verified(), Some(MACHINE.os), opts.internal_fast, alloc,
                    ), "replay admitted rejected {op:?} {ty:?}");
                    false
                }
            };
            assert_eq!(direct, eligible, "{op:?} {ty:?}");
        }
    }

    fn rich_fixture(alloc: Alloc<'_>) -> VerifiedStageB<Alloc<'_>> {
        let body = LinearGuard::new(rich_body(alloc).finish(), |body: AirBody| body.drop_with(alloc));
        let checked = fixture_ok(body.verify(), "verify rich XOR fixture");
        with alloc = alloc {
            fixture_ok(lower_stage_a_to_b(&checked, &mut ScalarFacts::default(), LOWER), "lower rich XOR fixture")
        }
    }

    #[test]
    fn rejected_loop_materializes_from_one_producer_visit() {
        let alloc = heap().alloc();
        let air = with alloc = alloc {
            let mut builder = rich_body(alloc);
            let again = StmtKind::Goto(typed_body::Block(1));
            builder.statements[3].kind = again;
            builder.statements.push(Statement { kind: again, span: Span::default() });
            builder.blocks.push(BlockDecl {
                stmts: Range { start: 4, end: 5 },
                kind: AirBlockKind::Normal,
            });
            builder.finish()
        };
        let air = LinearGuard::new(air, |body: AirBody| body.drop_with(alloc));
        let body = fixture_ok(air.verify(), "verify loop");
        let opts = DirectIselOpts::new(MACHINE, CallMode::DirectBl);
        let mut facts = ScalarFacts::default();
        let ColdSelection::Materialized(lir) = fixture_ok(select_lowering_cold_direct_isel(
            body.as_lowering(), LoweringHints::default(), &mut facts, LOWER, &FixtureNames, opts, alloc,
        ), "lower loop") else { panic!("cyclic body reached direct emission"); };
        assert_eq!(facts.visits.get(), 1);
        assert_eq!(lir.stats().verified_func_materializations, 1);
        assert!(lir.stats().func_sink_op_block_allocs > 0);
        assert!(blaze_lir::summary::FnSummary::compute(lir.verified().view(), &alloc).has_loops);
        let control = with alloc = alloc {
            fixture_ok(
                lower_stage_a_to_b(&body, &mut ScalarFacts::default(), LOWER),
                "lower loop directly to LIR",
            )
        };
        assert_eq!(lir.verified().view(), control.view());
    }

    #[test]
    fn stage_a_direct_record_matches_materialized_control() {
        let alloc = heap().alloc();
        let air = LinearGuard::new(rich_body(alloc).finish(), |body: AirBody| body.drop_with(alloc));
        let body = fixture_ok(air.verify(), "verify rich XOR fixture");
        let opts = DirectIselOpts::new(MACHINE, CallMode::DirectBl);
        let mut facts = ScalarFacts::default();
        let ColdSelection::Direct(plan, streamed) = fixture_ok(select_lowering_cold_direct_isel(
            body.as_lowering(), LoweringHints::default(), &mut facts, LOWER, &FixtureNames, opts, alloc,
        ), "stream rich XOR fixture") else { panic!("expected eligible XOR"); };
        assert_eq!(facts.visits.get(), 1);
        let materialized = with alloc = alloc {
            fixture_ok(lower_stage_a_to_b(&body, &mut ScalarFacts::default(), LOWER), "materialize control")
        };
        let replayed = fixture_ok(
            select_stage_b_cold_direct_isel(&materialized.verified(), &FixtureNames, opts, alloc),
            "select materialized control",
        );

        assert_eq!(streamed.stats.lir_ops_streamed, plan.insts());
        assert_eq!(plan.slots(), materialized.view().slots);
        assert_eq!(streamed.stats.lir_op_allocs, 0);
        assert_eq!(streamed.stats.verified_func_materializations, 0);
        assert_eq!(streamed.stats.func_sink_op_block_allocs, 0);
        assert_eq!(replayed.stats.lir_op_allocs, 0);
        assert_eq!(materialized.stats().verified_func_materializations, 1);
        assert!(materialized.stats().func_sink_op_block_allocs > 0);
        let streamed_bytes = encoded(&fixture_ok(seal(streamed.emitted), "seal streamed record"), alloc);
        // The planted producer emits equally good code after materializing LIR.
        // Run its result through the same acceptance guard as the streaming producer.
        let control = fixture_ok(
            select_stage_b_cold_direct_isel(&materialized.verified(), &FixtureNames, opts, alloc),
            "select materializing plant",
        );
        assert!(matches!(
            finish_stage_a_selection(Ok(control), materialized.stats()),
            Err(SinkBridgeError::StageBMaterialization { verified_funcs: 1, op_block_columns })
                if op_block_columns == materialized.stats().func_sink_op_block_allocs
        ));
        let replayed_bytes = encoded(&fixture_ok(seal(replayed.emitted), "seal replayed record"), alloc);
        assert_eq!(streamed_bytes.as_slice(), replayed_bytes.as_slice());

        // A non-self-inverse permutation catches both direct indexing and reversed mapping.
        let rows = body.view().statements;
        let physical = [rows[2], rows[0], rows[3], rows[1]];
        let mut view = body.as_lowering().view();
        view.statements = &physical;
        view.stmt_order = Some(&[1, 3, 0, 2]);
        let reordered = fixture_ok(typed_body::verify_lowering(view), "verify reordered XOR fixture");
        let ColdSelection::Direct(_, selected) = fixture_ok(select_lowering_cold_direct_isel(
            reordered, LoweringHints::default(), &mut ScalarFacts::default(), LOWER,
            &FixtureNames, opts, alloc,
        ), "stream reordered XOR fixture") else { panic!("expected eligible XOR"); };
        let reordered_bytes = encoded(&fixture_ok(seal(selected.emitted), "seal reordered record"), alloc);
        assert_eq!(streamed_bytes.as_slice(), reordered_bytes.as_slice());
    }

    #[derive(Debug)]
    struct Divergence {
        input: i64,
        expected: i64,
        hot_lir: i64,
        rich_lir: i64,
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        rich_native: (i64, i64),
    }

    impl fmt::Display for Divergence {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f, "input {} returned hot LIR {} and rich LIR {}, expected {}",
                self.input, self.hot_lir, self.rich_lir, self.expected,
            )?;
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            write!(f, ", native cold/hot {:?}", self.rich_native)?;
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
        let rich = rich_fixture(alloc);
        assert!(rich.stats().ssa_promoted_locals > 0);
        assert_eq!(rich.stats().address_taken_locals, 1);
        assert_eq!(rich.view().slots.len(), 1);
        let rich_cold = fixture_ok(select_stage_b_cold_direct_isel(
            &rich.verified(), &FixtureNames, DirectIselOpts::new(MACHINE, CallMode::DirectBl), alloc,
        ), "emit rich XOR directly");
        assert_eq!(rich_cold.stats.lir_op_allocs, 0);
        let streamed = fixture_ok(usize::try_from(rich_cold.stats.lir_ops_streamed), "streamed op count");
        assert_eq!(streamed, rich.view().len());
        let cold = fixture_ok(seal(rich_cold.emitted), "seal direct XOR");

        let folded = fixture_ok(
            aegraph_optimize(rich.view(), AegraphOpts::new(true), alloc),
            "fold XOR constants",
        );
        assert!(folded.stats.constants_folded > 0);
        let optimized = fixture_ok(
            apply_rules(folded.func.view(), RuleFuel::aggressive(), alloc),
            "rewrite rich XOR",
        )
            .unwrap_or(folded.func);
        let verified = fixture_ok(blaze_lir::verify_in(optimized.view(), alloc), "verify optimized XOR");
        let (emitted, _, stats) = fixture_ok(
            emit_mfunc_ssa_a64(verified, &FixtureNames, hot_opts(), alloc),
            "emit optimized AArch64",
        );
        assert!(!stats.fast_path_hit);
        let hot = fixture_ok(seal(emitted), "seal optimized XOR");

        for record in [&cold, &hot] {
            let bytes = encoded(record, alloc);
            let reopened = fixture_ok(blaze_tier::record::read(bytes.as_slice()), "open emitted bzcode10");
            assert_eq!(reopened.code(), &*record.record().code);
        }
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        let rich_native = (map_fixture(&cold), map_fixture(&hot));

        blaze_sim::controls(Config::cases(128), |tape: &Tape, plant: BridgePlant| {
            let input = tape.int_in(-1_000_000_i64..=1_000_000, "input");
            let input_bits = u128::from(input.cast_unsigned());
            let lir = fixture_ok(
                run_in(optimized.view(), &[Val::Int(input_bits)], 64, alloc),
                "interpret optimized LIR",
            );
            let LirOutcome::Returned(values) = lir else {
                panic!("optimized XOR must return")
            };
            let [Val::Int(bits)] = &values[..] else {
                panic!("XOR fixture must return one integer")
            };
            let mut hot_lir = blaze_own::blaze_int::Cast::<u128, i64>::truncate(*bits);
            if plant.has(BridgePlant::CorruptHotResult) {
                hot_lir ^= 1;
            }
            let expected = input ^ 15;
            let rich_value = fixture_ok(
                run_in(rich.view(), &[Val::Int(input_bits)], 64, alloc),
                "interpret rich Stage B",
            );
            let LirOutcome::Returned(rich_values) = rich_value else {
                panic!("rich XOR fixture must return")
            };
            let [Val::Int(bits)] = &rich_values[..] else {
                panic!("rich XOR fixture must return one integer");
            };
            let rich_lir = blaze_own::blaze_int::Cast::<u128, i64>::truncate(*bits);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            let rich_native = (
                call_rich_fixture(&rich_native.0, input),
                call_rich_fixture(&rich_native.1, input),
            );
            let mismatch = hot_lir != expected || rich_lir != expected;
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            let mismatch = mismatch || rich_native != (expected, expected);
            if mismatch {
                return Err(Broken::Oracle(Divergence {
                    input,
                    expected,
                    hot_lir,
                    rich_lir,
                    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                    rich_native,
                }));
            }
            Ok(())
        });
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn map_fixture(code: &blaze_tier::record::Sealed<'_>) -> blaze_launch_rt::exec::Executable {
        let code = code.record();
        assert!(!code.is_x86_64);
        assert!(code.relocs.is_empty() && code.relro.is_empty() && code.traps.is_empty());
        assert!(code.position_slots.is_empty());
        let page = fixture_ok(blaze_launch_rt::sys::page(), "read page size");
        assert!(u64::from(code.frame) + 16 <= fixture_ok(u64::try_from(page), "page size fits u64"));
        fixture_ok(blaze_launch_rt::exec::Executable::new(&code.code, 0), "map XOR fixture")
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn call_rich_fixture(code: &blaze_launch_rt::exec::Executable, input: i64) -> i64 {
        #[expect(unsafe_code, reason = "invoke the sealed rich XOR fixture with its known ABI")]
        // SAFETY: this mapping is only created for rich_fixture(), a verified
        // self-contained leaf with one i64 argument and one i64 return.
        unsafe { code.as_fn::<extern "C" fn(i64) -> i64>()(input) }
    }
}
