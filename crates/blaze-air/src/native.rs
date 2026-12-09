//! Direct Stage-B emission for the AArch64 scalar ABI.

use core::fmt;

use blaze_emit::opt::CallMode;
use blaze_emit::opt::direct_isel::{
    DirectFastIselSink, DirectIselError, DirectIselOpts, DirectIselOut,
};
use blaze_lir::builder::{Builder, LirSink, MemAttrs, Param, Sink, To, Variadic};
use blaze_format::SpanRef;
use blaze_lir::func::{Conv, Head, LirTablesView, SlotId, SlotKind};
use blaze_lir::{Block, BlockKind, BuildError, Flags, IntCond, Op as LirOp, Ty as LirTy, Value};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RoutinePlaces};

use crate::{AirInstruction, AirLayout, AirToSink, Op, SsaSink, StageB, Ty, VerifiedAir};
use crate::tys::AirLirMeta;

#[derive(Debug)]
pub enum NativeEmitError {
    UnsupportedOp { inst: u32, op: Op },
    UnsupportedType(Ty),
    UnsupportedAbi { params: usize },
    UnsupportedBlock { label: u32, kind: u8 },
    UnsupportedDrop { place: usize },
    ValueOrder { inst: u32, value: u32 },
    EnumCapacity { inst: u32 },
    UnsupportedMetadata,
    InvalidLocation { inst: u32, loc: u32 },
    LirOpAllocations(u32),
    StreamOrder,
    Builder(BuildError),
    Isel(DirectIselError),
}

impl fmt::Display for NativeEmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl core::error::Error for NativeEmitError {}

struct LocalNames;

impl Names for LocalNames {
    fn name(&self, _: Outside) -> Option<Named<'_>> { None }
    fn routines(&self) -> RoutinePlaces { RoutinePlaces::NONE }
}

const MAX_ARGS: usize = 8;
const ENUM_FIELDS: usize = 4;
const ENUM_WORDS: usize = 1 + 2 * ENUM_FIELDS;
const WORD: LirTy = LirTy::I64;
const MEM: MemAttrs = MemAttrs::aligned(3);

#[derive(Clone, Copy)]
enum Operand {
    Scalar(Value, Ty),
    // Tag followed by pairs of field type codes and full-width values.
    // Code zero marks an absent field. Only a constructor chain can append.
    Enum { words: [Value; ENUM_WORDS], constructor_len: Option<usize> },
}

fn register_type(ty: Ty) -> Result<LirTy, NativeEmitError> {
    match ty {
        Ty::Unit | Ty::I64 | Ty::U64 | Ty::Bool | Ty::Capability(_) | Ty::Newtype(_) => Ok(WORD),
        Ty::SharedRef | Ty::MutRef | Ty::SharedNewtypeRef(_) | Ty::MutNewtypeRef(_)
        | Ty::RawConst | Ty::RawMut => Ok(LirTy::PTR),
        Ty::Array(_) | Ty::Slice | Ty::MutSlice | Ty::Enum(_) => Err(NativeEmitError::UnsupportedType(ty)),
    }
}

fn field_code(ty: Ty) -> Result<u128, NativeEmitError> {
    match ty {
        Ty::Unit => Ok(1),
        Ty::I64 => Ok(2),
        Ty::U64 => Ok(3),
        Ty::Bool => Ok(4),
        _ => Err(NativeEmitError::UnsupportedType(ty)),
    }
}

/// A single-use AIR consumer. It retains SSA handles and block/slot directories
/// while the builder sends each operation straight to the instruction selector.
pub struct LirAdapter<'a, S: Sink<Alloc<'a>>> {
    builder: Builder<Alloc<'a>, S>,
    scratch: LinearGuard<Scratch<'a>, fn(Scratch<'a>)>,
    words: [Value; MAX_ARGS],
    arg_count: usize,
    finished: bool,
}

struct Scratch<'a> {
    alloc: Alloc<'a>,
    blocks: Vec<(u32, Block)>,
    places: Vec<(SlotId, Ty)>,
    values: Vec<Option<Operand>>,
    spans: Vec<SpanRef>,
}

impl Scratch<'_> {
    fn free(self) {
        self.blocks.drop_with(self.alloc);
        self.places.drop_with(self.alloc);
        self.values.drop_with(self.alloc);
        self.spans.drop_with(self.alloc);
    }
}

pub type DirectAArch64Sink<'a> = LirAdapter<'a, DirectFastIselSink<'a>>;

impl<'a> LirAdapter<'a, DirectFastIselSink<'a>> {
    pub fn new(alloc: Alloc<'a>) -> Self {
        let machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: 0 };
        let mut opts = DirectIselOpts::new(machine, CallMode::DirectBl);
        opts.verify_intermediate = true;
        let sink = DirectFastIselSink::new(&LocalNames, opts, alloc);
        Self::with_sink(alloc, sink)
    }

    pub fn finish(self) -> Result<DirectIselOut<'a>, NativeEmitError> {
        let output = self.finish_lir()?.map_err(NativeEmitError::Isel)?;
        if output.stats.lir_op_allocs != 0 {
            return Err(NativeEmitError::LirOpAllocations(output.stats.lir_op_allocs));
        }
        Ok(output)
    }

    pub fn emit(air: &VerifiedAir<'_, StageB>, alloc: Alloc<'a>) -> Result<DirectIselOut<'a>, NativeEmitError> {
        let mut sink = Self::new(alloc);
        AirToSink::emit(air, &mut sink)?;
        sink.finish()
    }
}

impl<'a, S: Sink<Alloc<'a>>> LirAdapter<'a, S> {
    pub(crate) fn with_sink(alloc: Alloc<'a>, sink: S) -> Self
    where
        S: Sink<Alloc<'a>, State = S>,
    {
        Self {
            builder: Builder::with_sink(64, alloc, sink),
            scratch: LinearGuard::new(
                Scratch {
                    alloc,
                    blocks: Vec::new(),
                    places: Vec::new(),
                    values: Vec::new(),
                    spans: Vec::new(),
                },
                Scratch::free as fn(Scratch<'a>),
            ),
            words: [Value(0); MAX_ARGS],
            arg_count: 0,
            finished: false,
        }
    }

    pub(crate) fn finish_lir(self) -> Result<<S::State as LirSink<Alloc<'a>>>::Out, NativeEmitError> {
        if !self.finished {
            return Err(NativeEmitError::StreamOrder);
        }
        self.builder.finish_sink().map_err(NativeEmitError::Builder)
    }

    fn block(&self, label: u32) -> Result<Block, NativeEmitError> {
        let index = self.scratch.blocks.binary_search_by_key(&label, |&(label, _)| label)
            .map_err(|_| NativeEmitError::StreamOrder)?;
        Ok(self.scratch.blocks[index].1)
    }
}

impl<'a, S: Sink<Alloc<'a>>> SsaSink for LirAdapter<'a, S> {
    type Error = NativeEmitError;

    fn begin_function(&mut self, layout: AirLayout<'_>) -> Result<(), Self::Error> {
        let builder = &mut self.builder;
        let alloc = self.scratch.alloc;
        let empty = AirLirMeta::new(Head::default());
        let LirTablesView { head, spans, .. } = layout.lir;
        let empty_tables = (LirTablesView { head: Head::default(), spans: &[], ..layout.lir })
            == empty.view();
        empty.drop_with(alloc);
        if !matches!(head.ptr_bits, 0 | 64)
            || head.sig != 0
            || head.attrs != 0
            || !empty_tables
        {
            return Err(NativeEmitError::UnsupportedMetadata);
        }
        with alloc = alloc {
            self.scratch.spans.extend_from_slice(spans);
        }
        if layout.params.len() > MAX_ARGS {
            return Err(NativeEmitError::UnsupportedAbi { params: layout.params.len() });
        }
        for &ty in layout.params.iter().chain(core::iter::once(&layout.return_ty)) {
            if register_type(ty)? != WORD {
                return Err(NativeEmitError::UnsupportedType(ty));
            }
        }
        let sig = builder.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(WORD); MAX_ARGS][..layout.params.len()],
            &[Param::of(WORD); 2],
        );
        builder.set_signature(sig);
        for (index, place) in layout.places.iter().enumerate() {
            if place.drop_id.is_some() {
                return Err(NativeEmitError::UnsupportedDrop { place: index });
            }
            let size = if matches!(place.ty, Ty::Enum(_)) {
                (8 * ENUM_WORDS) as u32
            } else {
                register_type(place.ty)?;
                8
            };
            with alloc = alloc {
                self.scratch.places.push((builder.slot(size, 3, SlotKind::Named), place.ty));
            }
        }

        // ABI registers are read only at ingress, including when AIR jumps back to block zero.
        let ingress = builder.create_block(BlockKind::Normal);
        for (&label, &kind) in layout.block_starts.iter().zip(layout.block_kinds) {
            let block_kind = match kind {
                0 => BlockKind::Normal,
                1 => BlockKind::Cold,
                _ => return Err(NativeEmitError::UnsupportedBlock { label, kind }),
            };
            with alloc = alloc {
                self.scratch.blocks.push((label, builder.create_block(block_kind)));
            }
        }
        let entry = self.scratch.blocks.first().ok_or(NativeEmitError::StreamOrder)?.1;
        builder.begin(ingress);
        self.arg_count = layout.params.len();
        for word in &mut self.words[..self.arg_count] {
            *word = builder.param(WORD);
        }
        builder.jump((entry, &[]));
        Ok(())
    }

    fn begin_block(&mut self, label: u32, _: u8) -> Result<(), Self::Error> {
        let block = self.block(label)?;
        self.builder.begin(block);
        Ok(())
    }

    fn instruction(&mut self, instruction: AirInstruction<'_>) -> Result<(), Self::Error> {
        let AirInstruction { index, op, ty, operands: args, loc, .. } = instruction;
        if index as usize != self.scratch.values.len() || args.len() != op.arity() || self.finished {
            return Err(NativeEmitError::StreamOrder);
        }
        let unsupported = || NativeEmitError::UnsupportedOp { inst: index, op };
        let values = &self.scratch.values;
        let places = &self.scratch.places;
        let blocks = &self.scratch.blocks;
        let operand = |i: usize| {
            let value = args[i];
            values.get(value as usize).copied().flatten()
                .ok_or(NativeEmitError::ValueOrder { inst: index, value })
        };
        let scalar = |i| match operand(i)? {
            Operand::Scalar(value, ty) => Ok((value, ty)),
            Operand::Enum { .. } => Err(unsupported()),
        };
        let value = |i| scalar(i).map(|(value, _)| value);
        let place = |i: usize| places.get(args[i] as usize).copied()
            .ok_or(NativeEmitError::StreamOrder);
        let target = |i: usize| -> Result<To<'static>, NativeEmitError> {
            let pos = blocks.binary_search_by_key(&args[i], |&(label, _)| label)
                .map_err(|_| NativeEmitError::StreamOrder)?;
            Ok((blocks[pos].1, &[]))
        };
        let builder = &mut self.builder;
        if !self.scratch.spans.is_empty() {
            let span = match loc.checked_sub(1) {
                None => None,
                Some(row) => Some(*self.scratch.spans.get(row as usize)
                    .ok_or(NativeEmitError::InvalidLocation { inst: index, loc })?),
            };
            builder.set_loc(span);
        }
        let result = match op {
            Op::Const => {
                let bits = u128::from(args[0]) | (u128::from(args[1]) << 32);
                Some(Operand::Scalar(builder.iconst(WORD, bits), ty))
            }
            Op::Param => Some(Operand::Scalar(
                *self.words[..self.arg_count].get(args[0] as usize).ok_or(NativeEmitError::StreamOrder)?, ty,
            )),
            Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem | Op::Eq | Op::Ne
            | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::BitAnd | Op::BitOr | Op::BitXor
            | Op::Shl | Op::Shr => {
                let (lhs, lhs_ty) = scalar(0)?;
                Some(Operand::Scalar(emit_binary(builder, index, op, lhs_ty, lhs, value(1)?)?, ty))
            }
            Op::Neg => {
                let zero = builder.iconst(WORD, 0);
                Some(Operand::Scalar(emit_binary(builder, index, Op::Sub, ty, zero, value(0)?)?, ty))
            }
            Op::Not => {
                let result = if ty == Ty::Bool {
                    let one = builder.iconst(WORD, 1);
                    builder.binary(LirOp::Xor, Flags::NONE, value(0)?, one)
                } else {
                    builder.unary(LirOp::Not, Flags::NONE, value(0)?)
                };
                Some(Operand::Scalar(result, ty))
            }
            Op::Load | Op::Take => {
                let (slot, place_ty) = place(0)?;
                let ptr = builder.slot_addr(slot);
                let result = if matches!(place_ty, Ty::Enum(_)) {
                    Operand::Enum {
                        words: core::array::from_fn(|i| builder.load(WORD, Flags::NONE, ptr, (8 * i) as i32, MEM)),
                        constructor_len: None,
                    }
                } else {
                    Operand::Scalar(builder.load(register_type(ty)?, Flags::NONE, ptr, 0, MEM), ty)
                };
                if op == Op::Take { builder.slot_dead(slot); }
                Some(result)
            }
            Op::Store => {
                let ptr = builder.slot_addr(place(0)?.0);
                match operand(1)? {
                    Operand::Scalar(value, _) => builder.store(Flags::NONE, value, ptr, 0, MEM),
                    Operand::Enum { words, .. } => {
                        for (i, word) in words.into_iter().enumerate() {
                            builder.store(Flags::NONE, word, ptr, (8 * i) as i32, MEM);
                        }
                    }
                }
                None
            }
            Op::Address | Op::RawAddress => Some(Operand::Scalar(builder.slot_addr(place(0)?.0), ty)),
            Op::Read | Op::RawRead => Some(Operand::Scalar(
                builder.load(WORD, Flags::NONE, value(0)?, 0, MEM), ty,
            )),
            Op::Write | Op::RawWrite => {
                builder.store(Flags::NONE, value(1)?, value(0)?, 0, MEM);
                None
            }
            Op::Live => { builder.slot_live(place(0)?.0); None }
            // Places with observable drop hooks were rejected before emission.
            Op::Dead | Op::Drop => { builder.slot_dead(place(0)?.0); None }
            Op::EnumStart => {
                let zero = builder.iconst(WORD, 0);
                let mut words = [zero; ENUM_WORDS];
                words[0] = builder.iconst(WORD, u128::from(args[0]));
                Some(Operand::Enum { words, constructor_len: Some(0) })
            }
            Op::EnumAppend => {
                let Operand::Enum { mut words, constructor_len: Some(len) } = operand(0)? else {
                    return Err(unsupported());
                };
                if len == ENUM_FIELDS { return Err(NativeEmitError::EnumCapacity { inst: index }); }
                let (field, field_ty) = scalar(1)?;
                words[1 + 2 * len] = builder.iconst(WORD, field_code(field_ty)?);
                words[2 + 2 * len] = field;
                Some(Operand::Enum { words, constructor_len: Some(len + 1) })
            }
            Op::Discriminant | Op::Payload => {
                let Operand::Enum { words, .. } = operand(0)? else { return Err(unsupported()); };
                let result = if op == Op::Discriminant {
                    words[0]
                } else {
                    let field = args[1] as usize;
                    if field >= ENUM_FIELDS { return Err(NativeEmitError::EnumCapacity { inst: index }); }
                    let expected = builder.iconst(WORD, field_code(ty)?);
                    let failed = builder.icmp(IntCond::Ne, words[1 + 2 * field], expected);
                    guard(builder, failed, index, Failure::Payload);
                    words[2 + 2 * field]
                };
                Some(Operand::Scalar(result, ty))
            }
            Op::CallArg => Some(match operand(2)? {
                Operand::Scalar(value, _) => Operand::Scalar(value, ty),
                aggregate => aggregate,
            }),
            Op::CapabilityValue | Op::NewtypePack | Op::NewtypeField | Op::RefToRaw => {
                Some(Operand::Scalar(value(0)?, ty))
            }
            Op::Jump => { builder.jump(target(0)?); None }
            Op::Branch => {
                let cond = builder.convert(LirOp::Trunc, Flags::NONE, LirTy::I1, value(0)?);
                builder.br(Flags::NONE, cond, target(1)?, target(2)?);
                None
            }
            Op::Return => {
                let status = builder.iconst(WORD, 0);
                builder.ret(&[value(0)?, status]);
                None
            }
            // These markers have already been checked and have no runtime effect.
            Op::Nop | Op::UnsafeEnter | Op::UnsafeExit => None,
            Op::ArrayEmpty | Op::ArrayAppend | Op::ArrayRepeat | Op::Index | Op::SetIndex
            | Op::Slice | Op::Len | Op::LoadPlace | Op::StorePlace | Op::BorrowPlace
            | Op::DropPlace | Op::StorageLive | Op::StorageDead | Op::MovePlace => return Err(unsupported()),
        };
        with alloc = self.scratch.alloc {
            self.scratch.values.push(result);
        }
        Ok(())
    }

    fn end_function(&mut self) -> Result<(), Self::Error> {
        self.finished = true;
        Ok(())
    }
}

#[repr(u8)]
enum Failure {
    Arithmetic = 1,
    Payload = 2,
}

fn guard<'a, S: Sink<Alloc<'a>>>(builder: &mut Builder<Alloc<'a>, S>, failed: Value, index: u32, failure: Failure) {
    let error = builder.create_block(BlockKind::Cold);
    let next = builder.create_block(BlockKind::Normal);
    builder.br(Flags::NONE, failed, (error, &[]), (next, &[]));
    builder.begin(error);
    let zero = builder.iconst(WORD, 0);
    let status = builder.iconst(WORD, u128::from(index) * 2 + u128::from(failure as u8));
    builder.ret(&[zero, status]);
    builder.begin(next);
}
fn emit_binary<'a, S: Sink<Alloc<'a>>>(
    builder: &mut Builder<Alloc<'a>, S>,
    inst: u32,
    op: Op,
    lhs: Ty,
    a: Value,
    b: Value,
) -> Result<Value, NativeEmitError> {
    let signed = lhs == Ty::I64;
    let comparison = match (op, signed) {
        (Op::Eq, _) => Some(IntCond::Eq),
        (Op::Ne, _) => Some(IntCond::Ne),
        (Op::Lt, true) => Some(IntCond::Slt),
        (Op::Le, true) => Some(IntCond::Sle),
        (Op::Gt, true) => Some(IntCond::Sgt),
        (Op::Ge, true) => Some(IntCond::Sge),
        (Op::Lt, false) => Some(IntCond::Ult),
        (Op::Le, false) => Some(IntCond::Ule),
        (Op::Gt, false) => Some(IntCond::Ugt),
        (Op::Ge, false) => Some(IntCond::Uge),
        _ => None,
    };
    if let Some(cond) = comparison {
        let cond = builder.icmp(cond, a, b);
        return Ok(builder.convert(LirOp::Zext, Flags::NONE, WORD, cond));
    }
    let overflow = match (op, signed) {
        (Op::Add, false) => Some(LirOp::UaddOverflow),
        (Op::Sub, false) => Some(LirOp::UsubOverflow),
        (Op::Mul, false) => Some(LirOp::UmulOverflow),
        (Op::Add, true) => Some(LirOp::SaddOverflow),
        (Op::Sub, true) => Some(LirOp::SsubOverflow),
        (Op::Mul, true) => Some(LirOp::SmulOverflow),
        _ => None,
    };
    if let Some(overflow) = overflow {
        let pair = builder.overflow(overflow, a, b);
        let result = builder.project(pair, 0);
        let failed = builder.project(pair, 1);
        guard(builder, failed, inst, Failure::Arithmetic);
        return Ok(result);
    }

    let flags = match op {
        Op::Div | Op::Rem => {
            let ty = WORD;
            let zero = builder.iconst(ty, 0);
            let mut failed = builder.icmp(IntCond::Eq, b, zero);
            if signed {
                let min = builder.iconst(ty, 1 << 63);
                let negative_one = builder.iconst(ty, u128::from(u64::MAX));
                let is_min = builder.icmp(IntCond::Eq, a, min);
                let is_negative_one = builder.icmp(IntCond::Eq, b, negative_one);
                let overflow = builder.binary(LirOp::And, Flags::NONE, is_min, is_negative_one);
                failed = builder.binary(LirOp::Or, Flags::NONE, failed, overflow);
            }
            guard(builder, failed, inst, Failure::Arithmetic);
            if signed { Flags::NONZERO | Flags::NSW } else { Flags::NONZERO }
        }
        Op::Shl | Op::Shr => {
            let limit = builder.iconst(WORD, 64);
            let failed = builder.icmp(IntCond::Uge, b, limit);
            guard(builder, failed, inst, Failure::Arithmetic);
            Flags::NONE
        }
        _ => Flags::NONE,
    };
    let lir = match (op, signed) {
        (Op::Div, true) => LirOp::Sdiv,
        (Op::Div, false) => LirOp::Udiv,
        (Op::Rem, true) => LirOp::Srem,
        (Op::Rem, false) => LirOp::Urem,
        (Op::BitAnd, _) => LirOp::And,
        (Op::BitOr, _) => LirOp::Or,
        (Op::BitXor, _) => LirOp::Xor,
        (Op::Shl, _) => LirOp::Shl,
        (Op::Shr, true) => LirOp::Ashr,
        (Op::Shr, false) => LirOp::Lshr,
        _ => return Err(NativeEmitError::UnsupportedOp { inst, op }),
    };
    Ok(builder.binary(lir, flags, a, b))
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod host {
    use super::*;
    use blaze_emit::opt::direct_isel::DirectIselStats;
    use blaze_launch_rt::exec::Executable;

    #[derive(Debug)]
    pub enum NativeError {
        Emit(NativeEmitError),
        NotSelfContained,
        StackFrame { bytes: u32 },
        Mapping(blaze_launch_rt::sys::SysError),
        ArgumentCount { expected: usize, actual: usize },
        BooleanArgument { index: usize },
        Arithmetic { inst: u32 },
        Payload { inst: u32 },
        InvalidStatus(u64),
    }

    impl fmt::Display for NativeError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self:?}") }
    }

    impl core::error::Error for NativeError {}

    #[repr(C)]
    struct Return {
        value: i64,
        status: u64,
    }

    /// Relocation-free code emitted from a verified function, sealed with its scalar ABI.
    pub struct NativeFunction {
        executable: Executable,
        params: [Ty; MAX_ARGS],
        param_count: usize,
        stats: DirectIselStats,
    }

    impl NativeFunction {
        pub fn new(air: &VerifiedAir<'_, StageB>, alloc: Alloc<'_>) -> Result<Self, NativeError> {
            let DirectIselOut { emitted, stats, .. } =
                DirectAArch64Sink::emit(air, alloc).map_err(NativeError::Emit)?;
            if emitted.code.is_empty() || emitted.is_x86_64 || !emitted.relocs.is_empty()
                || !emitted.relro.is_empty() || !emitted.traps.is_empty()
                || !emitted.position_slots.is_empty()
            {
                return Err(NativeError::NotSelfContained);
            }
            // The frame record occupies another 16 bytes. Keep an unprobed
            // stack adjustment within one page so it cannot skip the guard.
            let page = blaze_launch_rt::sys::page().map_err(NativeError::Mapping)?;
            if u64::from(emitted.frame) + 16 > page as u64 {
                return Err(NativeError::StackFrame { bytes: emitted.frame });
            }
            let executable = Executable::new(&emitted.code, 0).map_err(NativeError::Mapping)?;
            let param_count = air.func.params.len();
            let mut params = [Ty::Unit; MAX_ARGS];
            params[..param_count].copy_from_slice(&air.func.params);
            Ok(Self { executable, params, param_count, stats })
        }

        pub fn stats(&self) -> DirectIselStats { self.stats }

        pub fn call(&self, args: &[i64]) -> Result<i64, NativeError> {
            let params = &self.params[..self.param_count];
            if args.len() != params.len() {
                return Err(NativeError::ArgumentCount { expected: params.len(), actual: args.len() });
            }
            for (index, (&arg, &ty)) in args.iter().zip(params).enumerate() {
                if ty == Ty::Bool && !matches!(arg, 0 | 1) {
                    return Err(NativeError::BooleanArgument { index });
                }
            }

            let exec = &self.executable;
            #[expect(unsafe_code, reason = "invoke the sealed AArch64 entry using its emitted ABI")]
            // SAFETY: the private mapping comes from verified AIR with a C signature of
            // exactly this many i64 inputs and two result words. The only addresses in the
            // supported memory operations come from the function's own frame. Scalar
            // arguments cannot supply addresses, and no relocation or trap needs a host
            // handler. The mapping remains borrowed throughout the call.
            let result = unsafe {
                match *args {
                    [] => exec.as_fn::<extern "C" fn() -> Return>()(),
                    [a] => exec.as_fn::<extern "C" fn(i64) -> Return>()(a),
                    [a, b] => exec.as_fn::<extern "C" fn(i64, i64) -> Return>()(a, b),
                    [a, b, c] => exec.as_fn::<extern "C" fn(i64, i64, i64) -> Return>()(a, b, c),
                    [a, b, c, d] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64) -> Return>()(a, b, c, d),
                    [a, b, c, d, e] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64, i64) -> Return>()(a, b, c, d, e),
                    [a, b, c, d, e, f] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64, i64, i64) -> Return>()(a, b, c, d, e, f),
                    [a, b, c, d, e, f, g] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64, i64, i64, i64) -> Return>()(a, b, c, d, e, f, g),
                    [a, b, c, d, e, f, g, h] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64) -> Return>()(a, b, c, d, e, f, g, h),
                    _ => return Err(NativeError::ArgumentCount { expected: params.len(), actual: args.len() }),
                }
            };
            if result.status == 0 { return Ok(result.value); }
            let status = result.status - 1;
            let inst = u32::try_from(status / 2).map_err(|_| NativeError::InvalidStatus(result.status))?;
            if status % 2 == 0 {
                Err(NativeError::Arithmetic { inst })
            } else {
                Err(NativeError::Payload { inst })
            }
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub use host::{NativeError, NativeFunction};
