//! LIR's operations ([`Op`]) and what each takes ([`Op::info`]).
//!
//! An instruction's operands are its one `data` word or, where they do not fit, words of
//! `extra` from the index `data` holds ([`Layout`]). Each operand is a [`Field`], so the
//! verifier, the printer and the parser read every operation from this one table, and a
//! consumer reads an instruction's operands in order with [`Operands`].
//!
//! The vocabulary started as the Cranelift opcodes the builder used, with CLIF's "every address
//! is an integer" replaced by pointer operations and what CLIF lacks added: target intrinsics,
//! volatile and ordered atomics, `memcpy` and kin as operations, lifetime markers, scalable
//! vectors, `assume` and `freeze`.

use crate::{
    flags::{AtomicRmw, FlagClass, FloatCond, IntCond},
    func::{AsmId, Block, IntrinsicId, RefId, SigId, SlotId, Value, View},
    ty::Ty,
};

/// One operand of an instruction.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Field {
    /// A value: one word.
    Value,
    /// An unsigned immediate: a lane, a trap code, a member of a compound. One word.
    Imm,
    /// A signed byte offset (a load's or store's): one word, an `i32`.
    Offset,
    /// An [`IntCond`]: one word.
    IntCond,
    /// A [`FloatCond`]: one word.
    FloatCond,
    /// An [`AtomicRmw`]: one word.
    Rmw,
    /// A row of `refs`: one word.
    Ref,
    /// A row of `sigs`: one word.
    Sig,
    /// A row of `slots`: one word.
    Slot,
    /// A row of `intrinsics`: one word.
    Intrinsic,
    /// A row of `asms`: one word.
    Asm,
    /// A block, with no arguments (an unwind edge, an `invoke`'s normal edge): one word.
    Block,
    /// A block and its arguments: the block, their count, then each.
    Target,
    /// A list of values: its count, then each.
    Values,
    /// A list of blocks: its count, then each.
    Blocks,
    /// A shuffle's lanes: its count, then each lane index.
    Mask,
    /// A constant of the instruction's result type: [`Ty::const_words`] words, little-endian.
    Const,
    /// A `switch`'s cases: their count, then each case's value (as many words as the
    /// scrutinee's [`Ty::const_words`]) and its target.
    Cases,
}

impl Field {
    const fn schema_code(self) -> u64 {
        match self {
            Self::Value => 0,
            Self::Imm => 1,
            Self::Offset => 2,
            Self::IntCond => 3,
            Self::FloatCond => 4,
            Self::Rmw => 5,
            Self::Ref => 6,
            Self::Sig => 7,
            Self::Slot => 8,
            Self::Intrinsic => 9,
            Self::Asm => 10,
            Self::Block => 11,
            Self::Target => 12,
            Self::Values => 13,
            Self::Blocks => 14,
            Self::Mask => 15,
            Self::Const => 16,
            Self::Cases => 17,
        }
    }
}

/// Where an instruction's operands are.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Layout {
    /// None: `data` is 0.
    None,
    /// One operand, in `data`.
    Data(Field),
    /// These operands, in `extra` from `data`.
    Extra(&'static [Field]),
}

impl Layout {
    /// The operands, in order.
    pub const fn fields(&self) -> &'static [Field] {
        match self {
            Layout::None => &[],
            Layout::Data(field) => match field {
                Field::Value => &[Field::Value],
                Field::Imm => &[Field::Imm],
                Field::Ref => &[Field::Ref],
                Field::Slot => &[Field::Slot],
                Field::Offset
                | Field::IntCond
                | Field::FloatCond
                | Field::Rmw
                | Field::Sig
                | Field::Intrinsic
                | Field::Asm
                | Field::Block
                | Field::Target
                | Field::Values
                | Field::Blocks
                | Field::Mask
                | Field::Const
                | Field::Cases => &[],
            },
            Layout::Extra(fields) => fields,
        }
    }
}

/// What an instruction's result is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Res {
    /// No result: its type is [`Ty::NONE`].
    None,
    /// One result, of the type in `tys`.
    Some,
    /// What its signature or `asm!` block returns: none, one, or a compound of several.
    Any,
}

impl Res {
    const fn schema_code(self) -> u64 {
        match self {
            Self::None => 0,
            Self::Some => 1,
            Self::Any => 2,
        }
    }
}

/// Whether an instruction ends its block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum End {
    No,
    Yes,
}

impl End {
    const fn schema_code(self) -> u64 {
        match self {
            Self::No => 0,
            Self::Yes => 1,
        }
    }
}

/// Whether an instruction's `attrs` word may name a row of `mem_attrs`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AttrUse {
    None,
    Mem,
}

impl AttrUse {
    const fn schema_code(self) -> u64 {
        match self {
            Self::None => 0,
            Self::Mem => 1,
        }
    }
}

/// What an operation takes and makes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Info {
    /// Its name in the text form.
    pub name: &'static str,
    pub layout: Layout,
    pub result: Res,
    /// Which flags it may carry.
    pub flags: FlagClass,
    pub attrs: AttrUse,
    pub end: End,
}

const NONE: Layout = Layout::None;
const V: Layout = Layout::Data(Field::Value);
const IMM: Layout = Layout::Data(Field::Imm);
const REF: Layout = Layout::Data(Field::Ref);
const SLOT: Layout = Layout::Data(Field::Slot);
const VV: Layout = Layout::Extra(&[Field::Value, Field::Value]);
const VVV: Layout = Layout::Extra(&[Field::Value, Field::Value, Field::Value]);
const CONST: Layout = Layout::Extra(&[Field::Const]);

/// [`Op::info`] of every operation, by its byte.
pub const INFOS: [Info; Op::COUNT] = {
    let mut table = [*Op::Param.info(); Op::COUNT];
    let mut slots: &mut [Info] = &mut table;
    let mut ops = Op::ALL;
    let mut byte = 0u8;
    while let ([op, rest @ ..], [slot, tail @ ..]) = (ops, slots) {
        assert!(op.to_byte() == byte);
        assert!(op.legal_op().op().to_byte() == byte);
        *slot = *op.info();
        ops = rest;
        slots = tail;
        byte += 1;
    }
    table
};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum CallKind {
    None,
    DirectCall,
    IndirectCall,
    DirectInvoke,
    IndirectInvoke,
    DirectTailCall,
    IndirectTailCall,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum PtrDerivation {
    None,
    Root,
    Identity,
    OffsetAdd,
    WithAddr,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum ConstKind {
    None,
    Int,
    WideInt,
    Float,
    WideFloat,
    Vector,
    Null,
    Uninit,
    FuncAddr,
    DataAddr,
    SlotAddr,
    TlsAddr,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum IntExtendKind {
    None,
    Zero,
    Sign,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum MemoryRole {
    None,
    Load,
    Store,
    MaskedLoad,
    MaskedStore,
    Gather,
    Scatter,
    Memcpy,
    Memmove,
    Memset,
    Memcmp,
    AtomicLoad,
    AtomicStore,
    AtomicRmw,
    Cmpxchg,
    Fence,
    GpuBarrier,
    SlotLifetime,
    FrameAlloc,
    CallOrOpaque,
}

// One exhaustive decision per opcode keeps the independent queries in sync.
struct Class {
    call: CallKind,
    pointer: PtrDerivation,
    constant: ConstKind,
    extend: IntExtendKind,
    scalar: Option<Op>,
    reduction: Option<Op>,
    memory: MemoryRole,
    latency: u32,
}

impl Class {
    const fn new(latency: u32) -> Self {
        Self {
            call: CallKind::None,
            pointer: PtrDerivation::None,
            constant: ConstKind::None,
            extend: IntExtendKind::None,
            scalar: None,
            reduction: None,
            memory: MemoryRole::None,
            latency,
        }
    }
}

/// Access to program memory. Clobbers include synchronization and lifetime
/// changes, even when the instruction itself writes no bytes.
enum MemoryEffect {
    None,
    Read,
    Clobber,
    ReadAndClobber,
}

impl Op {
    pub fn name(self) -> &'static str {
        self.info().name
    }

    pub fn from_byte(byte: u8) -> Option<Op> {
        Op::ALL.get(usize::from(byte)).copied()
    }

    /// The byte tag of this operation in the `ops` column.
    #[inline]
    pub const fn to_byte(self) -> u8 {
        match self {
            Self::Param => 0,
            Self::Iconst => 1,
            Self::IconstWide => 2,
            Self::Fconst => 3,
            Self::FconstWide => 4,
            Self::Vconst => 5,
            Self::Null => 6,
            Self::Uninit => 7,
            Self::Add => 8,
            Self::Sub => 9,
            Self::Mul => 10,
            Self::Neg => 11,
            Self::Udiv => 12,
            Self::Sdiv => 13,
            Self::Urem => 14,
            Self::Srem => 15,
            Self::And => 16,
            Self::Or => 17,
            Self::Xor => 18,
            Self::Not => 19,
            Self::Shl => 20,
            Self::Lshr => 21,
            Self::Ashr => 22,
            Self::Rotl => 23,
            Self::Rotr => 24,
            Self::Umulhi => 25,
            Self::Smulhi => 26,
            Self::UaddSat => 27,
            Self::SaddSat => 28,
            Self::UsubSat => 29,
            Self::SsubSat => 30,
            Self::Umin => 31,
            Self::Umax => 32,
            Self::Smin => 33,
            Self::Smax => 34,
            Self::UaddOverflow => 35,
            Self::SaddOverflow => 36,
            Self::UsubOverflow => 37,
            Self::SsubOverflow => 38,
            Self::UmulOverflow => 39,
            Self::SmulOverflow => 40,
            Self::Clz => 41,
            Self::Ctz => 42,
            Self::Popcnt => 43,
            Self::Bswap => 44,
            Self::Bitrev => 45,
            Self::Icmp => 46,
            Self::Fcmp => 47,
            Self::Select => 48,
            Self::Zext => 49,
            Self::Sext => 50,
            Self::Trunc => 51,
            Self::Fpext => 52,
            Self::Fptrunc => 53,
            Self::FptoUi => 54,
            Self::FptoSi => 55,
            Self::UitoFp => 56,
            Self::SitoFp => 57,
            Self::Bitcast => 58,
            Self::Fadd => 59,
            Self::Fsub => 60,
            Self::Fmul => 61,
            Self::Fdiv => 62,
            Self::Frem => 63,
            Self::FminNum => 64,
            Self::FmaxNum => 65,
            Self::Fminimum => 66,
            Self::Fmaximum => 67,
            Self::Fcopysign => 68,
            Self::Fneg => 69,
            Self::Fabs => 70,
            Self::Sqrt => 71,
            Self::Floor => 72,
            Self::Ceil => 73,
            Self::Ftrunc => 74,
            Self::Nearest => 75,
            Self::Fround => 76,
            Self::Fma => 77,
            Self::Fmuladd => 78,
            Self::Freeze => 79,
            Self::Assume => 80,
            Self::PtrAdd => 81,
            Self::PtrAddr => 82,
            Self::Expose => 83,
            Self::FromExposed => 84,
            Self::PtrWithAddr => 85,
            Self::FuncAddr => 86,
            Self::DataAddr => 87,
            Self::TlsAddr => 88,
            Self::SlotAddr => 89,
            Self::SlotLive => 90,
            Self::SlotDead => 91,
            Self::Load => 92,
            Self::Store => 93,
            Self::Memcpy => 94,
            Self::Memmove => 95,
            Self::Memset => 96,
            Self::Memcmp => 97,
            Self::AtomicLoad => 98,
            Self::AtomicStore => 99,
            Self::AtomicRmw => 100,
            Self::Cmpxchg => 101,
            Self::Fence => 102,
            Self::Splat => 103,
            Self::Extract => 104,
            Self::Insert => 105,
            Self::Shuffle => 106,
            Self::Swizzle => 107,
            Self::ReduceAdd => 108,
            Self::ReduceMul => 109,
            Self::ReduceAnd => 110,
            Self::ReduceOr => 111,
            Self::ReduceXor => 112,
            Self::ReduceUmin => 113,
            Self::ReduceUmax => 114,
            Self::ReduceSmin => 115,
            Self::ReduceSmax => 116,
            Self::ReduceFadd => 117,
            Self::ReduceFmul => 118,
            Self::ReduceFmin => 119,
            Self::ReduceFmax => 120,
            Self::Bitmask => 121,
            Self::MaskedLoad => 122,
            Self::MaskedStore => 123,
            Self::Gather => 124,
            Self::Scatter => 125,
            Self::Call => 126,
            Self::CallIndirect => 127,
            Self::TargetIntrinsic => 128,
            Self::Asm => 129,
            Self::Project => 130,
            Self::FrameAddress => 131,
            Self::ReturnAddress => 132,
            Self::StackPointer => 133,
            Self::Jump => 134,
            Self::Br => 135,
            Self::Switch => 136,
            Self::Return => 137,
            Self::Unreachable => 138,
            Self::Trap => 139,
            Self::Resume => 140,
            Self::Invoke => 141,
            Self::InvokeIndirect => 142,
            Self::TailCall => 143,
            Self::TailCallIndirect => 144,
            Self::AsmBr => 145,
            Self::Suspend => 146,
            Self::Cancelled => 147,
            Self::AddrSpaceCast => 148,
            Self::GpuBarrier => 149,
            Self::SubgroupOp => 150,
            Self::GpuBuiltin => 151,
            Self::GpuDiscard => 152,
            Self::GpuDeriv => 153,
            Self::TexSample => 154,
            Self::RayQuery => 155,
            Self::DynAlloca => 156,
            Self::StackSave => 157,
            Self::StackRestore => 158,
        }
    }

    pub fn from_name(name: &str) -> Option<Op> {
        Op::ALL.iter().copied().find(|op| op.name() == name)
    }

    /// Whether the operation ends its block.
    pub fn is_terminator(self) -> bool {
        matches!(self.info().end, End::Yes)
    }

    /// Opcode-level invalidation of memory facts. Check volatile load flags
    /// separately. A proven register-only intrinsic can refine this bound.
    pub(crate) fn may_clobber_memory(self) -> bool {
        match self.memory_effect() {
            MemoryEffect::Clobber | MemoryEffect::ReadAndClobber => true,
            MemoryEffect::None | MemoryEffect::Read => false,
        }
    }

    /// Whether an instruction can observe earlier stores. For dead-store
    /// elimination, synchronization must also be checked via may_clobber_memory.
    pub(crate) fn may_read_memory(self) -> bool {
        match self.memory_effect() {
            MemoryEffect::Read | MemoryEffect::ReadAndClobber => true,
            MemoryEffect::None | MemoryEffect::Clobber => false,
        }
    }

    /// This classifies memory only. It says nothing about traps, provenance,
    /// convergence, or whether an instruction can be dropped or speculated.
    fn memory_effect(self) -> MemoryEffect {
        match self.memory_role() {
            MemoryRole::None => MemoryEffect::None,
            MemoryRole::Load | MemoryRole::MaskedLoad | MemoryRole::Gather
            | MemoryRole::Memcmp => MemoryEffect::Read,
            MemoryRole::Store | MemoryRole::MaskedStore | MemoryRole::Scatter
            | MemoryRole::Memset | MemoryRole::AtomicStore | MemoryRole::Fence
            | MemoryRole::GpuBarrier | MemoryRole::SlotLifetime
            | MemoryRole::FrameAlloc => MemoryEffect::Clobber,
            MemoryRole::Memcpy | MemoryRole::Memmove | MemoryRole::AtomicLoad
            | MemoryRole::AtomicRmw | MemoryRole::Cmpxchg => MemoryEffect::ReadAndClobber,
            MemoryRole::CallOrOpaque => {
                if self == Op::TexSample || self == Op::RayQuery {
                    MemoryEffect::Read
                } else {
                    MemoryEffect::ReadAndClobber
                }
            }
        }
    }

    #[inline]
    pub(crate) const fn call_kind(self) -> CallKind {
        self.class().call
    }

    #[inline]
    pub(crate) const fn pointer_derivation(self) -> PtrDerivation {
        self.class().pointer
    }

    #[inline]
    pub(crate) const fn constant_kind(self) -> ConstKind {
        self.class().constant
    }

    #[inline]
    pub(crate) const fn int_extend_kind(self) -> IntExtendKind {
        self.class().extend
    }

    /// Binary operation used to fold the lanes of a reduction.
    #[inline]
    pub const fn reduction_scalar_op(self) -> Option<Op> {
        self.class().scalar
    }

    #[inline]
    pub(crate) const fn scalar_to_reduction(self) -> Option<Op> {
        self.class().reduction
    }

    #[inline]
    pub(crate) const fn memory_role(self) -> MemoryRole {
        self.class().memory
    }

    #[inline]
    pub(crate) const fn estimated_latency(self) -> u32 {
        self.class().latency
    }

    #[inline]
    const fn class(self) -> Class {
        let root = Class { pointer: PtrDerivation::Root, ..Class::new(0) };
        let opaque = Class { memory: MemoryRole::CallOrOpaque, ..Class::new(10) };
        match self {
            Op::Param => root,
            Op::Iconst => Class { constant: ConstKind::Int, ..Class::new(0) },
            Op::IconstWide => Class { constant: ConstKind::WideInt, ..Class::new(0) },
            Op::Fconst => Class { constant: ConstKind::Float, ..Class::new(0) },
            Op::FconstWide => Class { constant: ConstKind::WideFloat, ..Class::new(0) },
            Op::Vconst => Class { constant: ConstKind::Vector, ..Class::new(0) },
            Op::Uninit => Class { constant: ConstKind::Uninit, ..Class::new(0) },
            Op::Null => Class { constant: ConstKind::Null, ..root },
            Op::FuncAddr => Class { constant: ConstKind::FuncAddr, ..root },
            Op::DataAddr => Class { constant: ConstKind::DataAddr, ..root },
            Op::SlotAddr => Class { constant: ConstKind::SlotAddr, ..root },
            // TlsAddr can call the slow TLS getter on first access.
            Op::TlsAddr => Class {
                constant: ConstKind::TlsAddr,
                memory: MemoryRole::CallOrOpaque,
                ..root
            },
            Op::Freeze | Op::AddrSpaceCast => Class {
                pointer: PtrDerivation::Identity,
                ..Class::new(1)
            },
            Op::PtrAdd => Class { pointer: PtrDerivation::OffsetAdd, ..Class::new(1) },
            Op::PtrWithAddr => Class { pointer: PtrDerivation::WithAddr, ..Class::new(1) },
            Op::Zext => Class { extend: IntExtendKind::Zero, ..Class::new(1) },
            Op::Sext => Class { extend: IntExtendKind::Sign, ..Class::new(1) },

            Op::Add => Class { reduction: Some(Op::ReduceAdd), ..Class::new(1) },
            Op::ReduceAdd => Class { scalar: Some(Op::Add), ..Class::new(1) },
            Op::Mul => Class { reduction: Some(Op::ReduceMul), ..Class::new(3) },
            Op::ReduceMul => Class { scalar: Some(Op::Mul), ..Class::new(3) },
            Op::And => Class { reduction: Some(Op::ReduceAnd), ..Class::new(1) },
            Op::ReduceAnd => Class { scalar: Some(Op::And), ..Class::new(1) },
            Op::Or => Class { reduction: Some(Op::ReduceOr), ..Class::new(1) },
            Op::ReduceOr => Class { scalar: Some(Op::Or), ..Class::new(1) },
            Op::Xor => Class { reduction: Some(Op::ReduceXor), ..Class::new(1) },
            Op::ReduceXor => Class { scalar: Some(Op::Xor), ..Class::new(1) },
            Op::Umin => Class { reduction: Some(Op::ReduceUmin), ..Class::new(1) },
            Op::ReduceUmin => Class { scalar: Some(Op::Umin), ..Class::new(1) },
            Op::Umax => Class { reduction: Some(Op::ReduceUmax), ..Class::new(1) },
            Op::ReduceUmax => Class { scalar: Some(Op::Umax), ..Class::new(1) },
            Op::Smin => Class { reduction: Some(Op::ReduceSmin), ..Class::new(1) },
            Op::ReduceSmin => Class { scalar: Some(Op::Smin), ..Class::new(1) },
            Op::Smax => Class { reduction: Some(Op::ReduceSmax), ..Class::new(1) },
            Op::ReduceSmax => Class { scalar: Some(Op::Smax), ..Class::new(1) },
            Op::Fadd => Class { reduction: Some(Op::ReduceFadd), ..Class::new(3) },
            Op::ReduceFadd => Class { scalar: Some(Op::Fadd), ..Class::new(3) },
            Op::Fmul => Class { reduction: Some(Op::ReduceFmul), ..Class::new(3) },
            Op::ReduceFmul => Class { scalar: Some(Op::Fmul), ..Class::new(3) },
            Op::FminNum => Class { reduction: Some(Op::ReduceFmin), ..Class::new(3) },
            Op::ReduceFmin => Class { scalar: Some(Op::FminNum), ..Class::new(3) },
            Op::FmaxNum => Class { reduction: Some(Op::ReduceFmax), ..Class::new(3) },
            Op::ReduceFmax => Class { scalar: Some(Op::FmaxNum), ..Class::new(3) },

            Op::Load => Class { memory: MemoryRole::Load, ..Class::new(4) },
            Op::Store => Class { memory: MemoryRole::Store, ..Class::new(1) },
            Op::MaskedLoad => Class { memory: MemoryRole::MaskedLoad, ..Class::new(4) },
            Op::MaskedStore => Class { memory: MemoryRole::MaskedStore, ..Class::new(1) },
            Op::Gather => Class { memory: MemoryRole::Gather, ..Class::new(4) },
            Op::Scatter => Class { memory: MemoryRole::Scatter, ..Class::new(1) },
            Op::Memcpy => Class { memory: MemoryRole::Memcpy, ..Class::new(8) },
            Op::Memmove => Class { memory: MemoryRole::Memmove, ..Class::new(8) },
            Op::Memset => Class { memory: MemoryRole::Memset, ..Class::new(8) },
            Op::Memcmp => Class { memory: MemoryRole::Memcmp, ..Class::new(8) },
            Op::AtomicLoad => Class { memory: MemoryRole::AtomicLoad, ..Class::new(8) },
            Op::AtomicStore => Class { memory: MemoryRole::AtomicStore, ..Class::new(8) },
            Op::AtomicRmw => Class { memory: MemoryRole::AtomicRmw, ..Class::new(8) },
            Op::Cmpxchg => Class { memory: MemoryRole::Cmpxchg, ..Class::new(8) },
            Op::Fence => Class { memory: MemoryRole::Fence, ..Class::new(10) },
            Op::GpuBarrier => Class { memory: MemoryRole::GpuBarrier, ..Class::new(10) },
            Op::SlotLive | Op::SlotDead => Class {
                memory: MemoryRole::SlotLifetime,
                ..Class::new(0)
            },
            Op::DynAlloca => Class {
                pointer: PtrDerivation::Root,
                memory: MemoryRole::FrameAlloc,
                ..Class::new(1)
            },
            Op::StackRestore => Class { memory: MemoryRole::FrameAlloc, ..Class::new(1) },

            Op::Call => Class { call: CallKind::DirectCall, ..opaque },
            Op::CallIndirect => Class { call: CallKind::IndirectCall, ..opaque },
            Op::Invoke => Class { call: CallKind::DirectInvoke, ..opaque },
            Op::InvokeIndirect => Class { call: CallKind::IndirectInvoke, ..opaque },
            Op::TailCall => Class { call: CallKind::DirectTailCall, ..opaque },
            Op::TailCallIndirect => Class { call: CallKind::IndirectTailCall, ..opaque },
            Op::TargetIntrinsic | Op::Asm | Op::AsmBr | Op::Suspend => opaque,
            Op::TexSample | Op::RayQuery => Class { latency: 4, ..opaque },

            Op::FrameAddress | Op::ReturnAddress | Op::StackPointer => Class::new(0),
            Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem
            | Op::Fdiv | Op::Frem | Op::Sqrt => Class::new(8),
            Op::Umulhi | Op::Smulhi | Op::UmulOverflow | Op::SmulOverflow
            | Op::Fsub | Op::Fminimum | Op::Fmaximum | Op::Floor | Op::Ceil
            | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd => Class::new(3),
            Op::Sub | Op::Neg | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr
            | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat
            | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
            | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev
            | Op::Icmp | Op::Fcmp | Op::Select | Op::Trunc | Op::Fpext | Op::Fptrunc
            | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast
            | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Assume | Op::PtrAddr | Op::Expose
            | Op::FromExposed | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
            | Op::Bitmask | Op::Project | Op::Jump | Op::Br | Op::Switch | Op::Return
            | Op::Unreachable | Op::Trap | Op::Resume | Op::Cancelled | Op::SubgroupOp
            | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::StackSave => Class::new(1),
        }
    }
}

// Check the bidirectional reduction map and shared cost assumptions at compile time.
const _: () = {
    let mut ops = Op::ALL;
    while let [op, rest @ ..] = ops {
        if let Some(scalar) = op.reduction_scalar_op() {
            assert!(matches!(scalar.scalar_to_reduction(), Some(r) if r.to_byte() == op.to_byte()));
        }
        if let Some(reduction) = op.scalar_to_reduction() {
            let scalar = reduction.reduction_scalar_op();
            assert!(matches!(scalar, Some(s) if s.to_byte() == op.to_byte()));
        }
        if !matches!(op.call_kind(), CallKind::None) {
            assert!(op.estimated_latency() == 10);
        }
        if !matches!(op.int_extend_kind(), IntExtendKind::None) {
            assert!(op.estimated_latency() == 1);
        }
        if matches!(op.constant_kind(), ConstKind::Null | ConstKind::FuncAddr
            | ConstKind::DataAddr | ConstKind::SlotAddr | ConstKind::TlsAddr)
        {
            assert!(matches!(op.pointer_derivation(), PtrDerivation::Root));
        }
        ops = rest;
    }
};

/// A LIR operation, encoded as one byte in the `ops` column.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Op {
    // Values.
    /// A block parameter: only among the block's leading instructions.
    Param,
    /// An integer constant in `data`: of a type of at most 32 bits, its bits (zero above the
    /// width); of `i64` or `i128`, a value that fits an `i32`, sign-extended.
    Iconst,
    /// An `i64` or `i128` constant that does not fit an `i32`.
    IconstWide,
    /// An `f16` or `f32` constant: its bits in `data`.
    Fconst,
    /// An `f64` or `f128` constant: its bits.
    FconstWide,
    /// A fixed vector constant: its bytes.
    Vconst,
    /// The null pointer.
    Null,
    /// A value whose bits are unspecified (`MaybeUninit::uninit()` as a scalar). Every use of
    /// it may see other bits; `freeze` fixes them.
    Uninit,

    // Integers, scalar or lane by lane.
    Add,
    Sub,
    Mul,
    Neg,
    /// Traps on a zero divisor.
    Udiv,
    /// Traps on a zero divisor and on `MIN / -1`.
    Sdiv,
    Urem,
    Srem,
    And,
    Or,
    Xor,
    Not,
    /// Masks its amount to the width, unless `in_range`.
    Shl,
    Lshr,
    Ashr,
    Rotl,
    Rotr,
    Umulhi,
    Smulhi,
    UaddSat,
    SaddSat,
    UsubSat,
    SsubSat,
    Umin,
    Umax,
    Smin,
    Smax,
    /// `{T, i1}`: the wrapped result and whether it overflowed.
    UaddOverflow,
    SaddOverflow,
    UsubOverflow,
    SsubOverflow,
    UmulOverflow,
    SmulOverflow,
    /// The width for 0, unless `nonzero`.
    Clz,
    Ctz,
    Popcnt,
    Bswap,
    Bitrev,
    /// `i1` (or `<n x i1>`) of the condition, then the operands.
    Icmp,
    Fcmp,
    /// The condition (`i1`, or `<n x i1>` lane by lane), then the values if true and false.
    Select,

    // Conversions: the result type is the instruction's.
    Zext,
    Sext,
    Trunc,
    Fpext,
    Fptrunc,
    /// Saturates (Rust's `as`), unless `in_range` (`to_int_unchecked`). NaN is 0.
    FptoUi,
    FptoSi,
    UitoFp,
    SitoFp,
    /// The same bits as another type of the same width: integers, floats and vectors, never
    /// a pointer (`ptr_addr`, `from_exposed`).
    Bitcast,

    // Floats, scalar or lane by lane.
    Fadd,
    Fsub,
    Fmul,
    Fdiv,
    Frem,
    /// IEEE 754-2008 `minNum`: a NaN operand gives the other (`f32::min`).
    FminNum,
    FmaxNum,
    /// IEEE 754-2019 `minimum`: a NaN operand gives NaN (`f32::minimum`).
    Fminimum,
    Fmaximum,
    Fcopysign,
    Fneg,
    Fabs,
    Sqrt,
    Floor,
    Ceil,
    /// Toward zero.
    Ftrunc,
    /// To the nearest, ties to even.
    Nearest,
    /// To the nearest, ties away from zero (`f32::round`).
    Fround,
    /// Fused: `a * b + c` rounded once.
    Fma,
    /// `a * b + c`, fused or not as the consumer finds faster (`fmuladdf32`).
    Fmuladd,

    // Facts as instructions.
    /// The same value, with any unspecified bits fixed.
    Freeze,
    /// The `i1` is true (`assume`, `assert_unchecked`): a promise, droppable.
    Assume,

    // Pointers.
    /// A pointer plus a byte offset of any integer type, signed.
    PtrAdd,
    /// The address, taking no provenance (`addr`): an integer of the pointer's width.
    PtrAddr,
    /// The address, exposing the provenance (`expose_provenance`).
    Expose,
    /// A pointer of an exposed provenance (`with_exposed_provenance`).
    FromExposed,
    /// The pointer with another address, keeping its provenance (`with_addr`).
    PtrWithAddr,
    FuncAddr,
    /// The address of a static or of the function's own data.
    DataAddr,
    /// The address of this thread's instance of a thread-local.
    TlsAddr,
    SlotAddr,
    /// `StorageLive`: the slot's bytes are uninitialized from here.
    SlotLive,
    /// `StorageDead`: the slot is not read again until a `slot_live`.
    SlotDead,

    // Memory.
    /// The address, then a byte offset from it.
    Load,
    /// The value, the address, then a byte offset from it.
    Store,
    /// The destination, the source and the length.
    Memcpy,
    Memmove,
    /// The destination, the byte (`i8`) and the length.
    Memset,
    /// The two addresses and the length: an `i32` below, equal to or above 0.
    Memcmp,
    AtomicLoad,
    /// The value, then the address.
    AtomicStore,
    /// The operation, the address and the operand: the value before.
    AtomicRmw,
    /// The address, the expected and the new value: `{T, i1}`, the value before and whether
    /// it was the expected one.
    Cmpxchg,
    Fence,

    // Vectors.
    Splat,
    /// The vector, then the lane.
    Extract,
    /// The vector, the value, then the lane.
    Insert,
    /// Two vectors and the lanes of their concatenation to take.
    Shuffle,
    /// The lanes of the first vector the second's lanes index (a table lookup); 0 for one out
    /// of range.
    Swizzle,
    ReduceAdd,
    ReduceMul,
    ReduceAnd,
    ReduceOr,
    ReduceXor,
    ReduceUmin,
    ReduceUmax,
    ReduceSmin,
    ReduceSmax,
    /// The start, then the vector: in lane order, unless `reassoc`.
    ReduceFadd,
    ReduceFmul,
    ReduceFmin,
    ReduceFmax,
    /// An integer of each `<n x i1>` lane's bit, lane 0 lowest.
    Bitmask,
    /// The address, the mask and the lanes where it is false.
    MaskedLoad,
    /// The value, the address and the mask.
    MaskedStore,
    /// The addresses (`<n x ptr>`), the mask and the lanes where it is false.
    Gather,
    /// The values, the addresses and the mask.
    Scatter,

    // Calls.
    /// The callee, its signature and the arguments. Unwinds to no handler: a call that may
    /// unwind into one is an `invoke`.
    Call,
    CallIndirect,
    /// A `core::arch` intrinsic and its arguments.
    TargetIntrinsic,
    /// An `asm!` block and its inputs, in operand order: its outputs, in operand order.
    Asm,
    /// Member `k` of a compound value.
    Project,
    FrameAddress,
    ReturnAddress,
    StackPointer,

    // Ends of blocks.
    Jump,
    /// The `i1` condition, the target if true, then if false.
    Br,
    /// The integer scrutinee, the default target, then the cases (MIR's `SwitchInt`).
    Switch,
    /// The function's returns, as its signature has them.
    Return,
    Unreachable,
    /// Traps with the code in `data`.
    Trap,
    /// `UnwindResume`: goes on unwinding with the exception.
    Resume,
    /// A call that may unwind: the callee, its signature, where it returns to, where it
    /// unwinds to (a landing block), then the arguments. Its result is a value of the block it
    /// returns to, whose one predecessor it is.
    Invoke,
    InvokeIndirect,
    /// `become`: the callee, its signature and the arguments.
    TailCall,
    TailCallIndirect,
    /// An `asm!` block with `label` operands: the block, where it falls through to, its labels,
    /// then its inputs. Its outputs are a value of the block it falls through to, whose one
    /// predecessor it is.
    AsmBr,

    // Coroutines (decision D73; docs/plan/design/coroutines.md). Both exist only between
    // the builder and the coroutine pass (`crate::coroutine::split`), whose two outputs hold
    // neither: no backend takes one. They are last so every other operation keeps its byte.
    /// A suspension point of a coroutine body: its number, the block the next poll goes on
    /// at, the block the state's drop goes on at when the state is dropped parked here, then
    /// what this poll returns (the function's returns: the builder's `Poll::Pending`). Neither
    /// block has parameters. In the body it is a two-way edge: the next poll's arguments
    /// replace every entry parameter but the state pointer.
    Suspend,
    /// The end of a cancel path (a `suspend`'s second block and what follows it): where the
    /// state's drop glue returns.
    Cancelled,

    // GPU operations (`148..=155`, appended after `Cancelled = 147` for zero existing byte churn).
    /// Address-space pointer conversion between [`crate::ty::AddrSpace`]s.
    AddrSpaceCast,
    /// GPU execution & memory barrier: `imm` holds scope + memory bits; reuses `FlagClass::Fence`.
    GpuBarrier,
    /// Subgroup/warp collective operation (`SubgroupKind` immediate + operand values).
    SubgroupOp,
    /// Reads a GPU stage builtin (`GpuBuiltinKind` immediate).
    GpuBuiltin,
    /// Fragment shader discard terminator (valid only in `Conv::GpuFragment`).
    GpuDiscard,
    /// Fragment quad derivative (`GpuDerivKind` immediate + float scalar/vector value).
    GpuDeriv,
    /// Texture sample/load (`TexSampleKind` immediate, `tex2d`, `sampler`, coordinate/lod/grad values).
    TexSample,
    /// Inline hardware ray query (`RayQueryKind` immediate + values starting with `tlas`).
    RayQuery,

    // Dynamic stack allocation (`156..=158`, appended after `RayQuery = 155` for zero byte churn).
    /// Allocates `size` (`i64` / ptr-width int) bytes on the stack aligned to `align` (power of
    /// two >= 1), probing every 4 KiB page. When `size == 0`, returns a non-null aligned dangling
    /// pointer without moving `SP`.
    DynAlloca,
    /// Captures the current stack pointer (`ptr`) for a matching [`Op::StackRestore`].
    StackSave,
    /// Restores the stack pointer to a pointer previously returned by [`Op::StackSave`].
    StackRestore,
}

/// The wire-order vocabulary shared by the encoder and lowering tests.
pub const ALL_OPS: &[Op] = Op::ALL;

/// Unary operations whose lowering depends on both source and destination types.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ConversionOp {
    Bitcast, Sext, Zext, Trunc, SitoFp, UitoFp, FptoSi, FptoUi, Fpext, Fptrunc,
}

impl ConversionOp {
    pub const fn from_op(op: Op) -> Option<Self> {
        if let LegalOp::Conversion(conversion) = op.legal_op() {
            Some(conversion)
        } else {
            None
        }
    }
}

/// Operations for another target or an earlier legalization pass.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NonCpuOp {
    Suspend, Cancelled,
    MaskedLoad, MaskedStore, Gather, Scatter,
    AddrSpaceCast, GpuBarrier, SubgroupOp, GpuBuiltin, GpuDiscard, GpuDeriv, TexSample, RayQuery,
}

/// Lossless instruction-selection vocabulary. CPU operations remain individually
/// matchable except for the conversions, which share one typed planner.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LegalOp {
    // Constants.
    Iconst, IconstWide, Fconst, FconstWide, Vconst, Null, Uninit,
    // Integer arithmetic and bit operations.
    Add, Sub, Mul, Neg, And, Or, Xor, Not, Shl, Lshr, Ashr, Rotl, Rotr, Clz, Ctz, Popcnt,
    Bswap, Bitrev, Udiv, Sdiv, Urem, Srem, UaddSat, SaddSat, UsubSat, SsubSat, Umin, Umax, Smin, Smax,
    // High products.
    Umulhi, Smulhi,
    // Arithmetic returning a result and an overflow flag.
    UaddOverflow, SaddOverflow, UsubOverflow, SsubOverflow, UmulOverflow, SmulOverflow,
    // Floating-point arithmetic.
    Fadd, Fsub, Fmul, Fdiv, FminNum, FmaxNum, Fminimum, Fmaximum, Fneg, Fabs, Sqrt, Floor,
    Ceil, Ftrunc, Nearest, Fround, Fma, Fmuladd,
    // Special floating-point operations.
    Frem, Fcopysign,
    Conversion(ConversionOp),
    // Comparisons and selection.
    Icmp, Fcmp, Select,
    // Addresses, provenance and slot lifetime.
    PtrAdd, PtrAddr, Expose, FromExposed, PtrWithAddr, FuncAddr, DataAddr, TlsAddr, SlotAddr,
    SlotLive, SlotDead,
    // Memory and bulk memory.
    Load, Store, Memcpy, Memmove, Memset, Memcmp,
    // Atomics.
    AtomicLoad, AtomicStore, AtomicRmw, Cmpxchg, Fence,
    // SIMD lanes, masks and reductions.
    Splat, Extract, Insert, Shuffle, Swizzle, Bitmask,
    ReduceAdd, ReduceMul, ReduceAnd, ReduceOr, ReduceXor, ReduceUmin, ReduceUmax, ReduceSmin,
    ReduceSmax, ReduceFadd, ReduceFmul, ReduceFmin, ReduceFmax,
    // Calls and projections.
    Call, CallIndirect, TailCall, TailCallIndirect, Invoke, InvokeIndirect, Project,
    // Control flow, traps and facts.
    Param, Jump, Br, Switch, Return, Unreachable, Trap, Resume, Freeze, Assume,
    // Stack, frame, assembly and intrinsics.
    StackSave, StackRestore, DynAlloca, TargetIntrinsic, Asm, AsmBr, FrameAddress, ReturnAddress,
    StackPointer,
    NonCpu(NonCpuOp),
}

impl LegalOp {
    /// Recover the original opcode for diagnostics and instruction metadata.
    pub const fn op(self) -> Op {
        match self {
            Self::Param => Op::Param,
            Self::Iconst => Op::Iconst,
            Self::IconstWide => Op::IconstWide,
            Self::Fconst => Op::Fconst,
            Self::FconstWide => Op::FconstWide,
            Self::Vconst => Op::Vconst,
            Self::Null => Op::Null,
            Self::Uninit => Op::Uninit,
            Self::Add => Op::Add,
            Self::Sub => Op::Sub,
            Self::Mul => Op::Mul,
            Self::Neg => Op::Neg,
            Self::Udiv => Op::Udiv,
            Self::Sdiv => Op::Sdiv,
            Self::Urem => Op::Urem,
            Self::Srem => Op::Srem,
            Self::And => Op::And,
            Self::Or => Op::Or,
            Self::Xor => Op::Xor,
            Self::Not => Op::Not,
            Self::Shl => Op::Shl,
            Self::Lshr => Op::Lshr,
            Self::Ashr => Op::Ashr,
            Self::Rotl => Op::Rotl,
            Self::Rotr => Op::Rotr,
            Self::Umulhi => Op::Umulhi,
            Self::Smulhi => Op::Smulhi,
            Self::UaddSat => Op::UaddSat,
            Self::SaddSat => Op::SaddSat,
            Self::UsubSat => Op::UsubSat,
            Self::SsubSat => Op::SsubSat,
            Self::Umin => Op::Umin,
            Self::Umax => Op::Umax,
            Self::Smin => Op::Smin,
            Self::Smax => Op::Smax,
            Self::UaddOverflow => Op::UaddOverflow,
            Self::SaddOverflow => Op::SaddOverflow,
            Self::UsubOverflow => Op::UsubOverflow,
            Self::SsubOverflow => Op::SsubOverflow,
            Self::UmulOverflow => Op::UmulOverflow,
            Self::SmulOverflow => Op::SmulOverflow,
            Self::Clz => Op::Clz,
            Self::Ctz => Op::Ctz,
            Self::Popcnt => Op::Popcnt,
            Self::Bswap => Op::Bswap,
            Self::Bitrev => Op::Bitrev,
            Self::Icmp => Op::Icmp,
            Self::Fcmp => Op::Fcmp,
            Self::Select => Op::Select,
            Self::Conversion(ConversionOp::Zext) => Op::Zext,
            Self::Conversion(ConversionOp::Sext) => Op::Sext,
            Self::Conversion(ConversionOp::Trunc) => Op::Trunc,
            Self::Conversion(ConversionOp::Fpext) => Op::Fpext,
            Self::Conversion(ConversionOp::Fptrunc) => Op::Fptrunc,
            Self::Conversion(ConversionOp::FptoUi) => Op::FptoUi,
            Self::Conversion(ConversionOp::FptoSi) => Op::FptoSi,
            Self::Conversion(ConversionOp::UitoFp) => Op::UitoFp,
            Self::Conversion(ConversionOp::SitoFp) => Op::SitoFp,
            Self::Conversion(ConversionOp::Bitcast) => Op::Bitcast,
            Self::Fadd => Op::Fadd,
            Self::Fsub => Op::Fsub,
            Self::Fmul => Op::Fmul,
            Self::Fdiv => Op::Fdiv,
            Self::Frem => Op::Frem,
            Self::FminNum => Op::FminNum,
            Self::FmaxNum => Op::FmaxNum,
            Self::Fminimum => Op::Fminimum,
            Self::Fmaximum => Op::Fmaximum,
            Self::Fcopysign => Op::Fcopysign,
            Self::Fneg => Op::Fneg,
            Self::Fabs => Op::Fabs,
            Self::Sqrt => Op::Sqrt,
            Self::Floor => Op::Floor,
            Self::Ceil => Op::Ceil,
            Self::Ftrunc => Op::Ftrunc,
            Self::Nearest => Op::Nearest,
            Self::Fround => Op::Fround,
            Self::Fma => Op::Fma,
            Self::Fmuladd => Op::Fmuladd,
            Self::Freeze => Op::Freeze,
            Self::Assume => Op::Assume,
            Self::PtrAdd => Op::PtrAdd,
            Self::PtrAddr => Op::PtrAddr,
            Self::Expose => Op::Expose,
            Self::FromExposed => Op::FromExposed,
            Self::PtrWithAddr => Op::PtrWithAddr,
            Self::FuncAddr => Op::FuncAddr,
            Self::DataAddr => Op::DataAddr,
            Self::TlsAddr => Op::TlsAddr,
            Self::SlotAddr => Op::SlotAddr,
            Self::SlotLive => Op::SlotLive,
            Self::SlotDead => Op::SlotDead,
            Self::Load => Op::Load,
            Self::Store => Op::Store,
            Self::Memcpy => Op::Memcpy,
            Self::Memmove => Op::Memmove,
            Self::Memset => Op::Memset,
            Self::Memcmp => Op::Memcmp,
            Self::AtomicLoad => Op::AtomicLoad,
            Self::AtomicStore => Op::AtomicStore,
            Self::AtomicRmw => Op::AtomicRmw,
            Self::Cmpxchg => Op::Cmpxchg,
            Self::Fence => Op::Fence,
            Self::Splat => Op::Splat,
            Self::Extract => Op::Extract,
            Self::Insert => Op::Insert,
            Self::Shuffle => Op::Shuffle,
            Self::Swizzle => Op::Swizzle,
            Self::ReduceAdd => Op::ReduceAdd,
            Self::ReduceMul => Op::ReduceMul,
            Self::ReduceAnd => Op::ReduceAnd,
            Self::ReduceOr => Op::ReduceOr,
            Self::ReduceXor => Op::ReduceXor,
            Self::ReduceUmin => Op::ReduceUmin,
            Self::ReduceUmax => Op::ReduceUmax,
            Self::ReduceSmin => Op::ReduceSmin,
            Self::ReduceSmax => Op::ReduceSmax,
            Self::ReduceFadd => Op::ReduceFadd,
            Self::ReduceFmul => Op::ReduceFmul,
            Self::ReduceFmin => Op::ReduceFmin,
            Self::ReduceFmax => Op::ReduceFmax,
            Self::Bitmask => Op::Bitmask,
            Self::NonCpu(NonCpuOp::MaskedLoad) => Op::MaskedLoad,
            Self::NonCpu(NonCpuOp::MaskedStore) => Op::MaskedStore,
            Self::NonCpu(NonCpuOp::Gather) => Op::Gather,
            Self::NonCpu(NonCpuOp::Scatter) => Op::Scatter,
            Self::Call => Op::Call,
            Self::CallIndirect => Op::CallIndirect,
            Self::TargetIntrinsic => Op::TargetIntrinsic,
            Self::Asm => Op::Asm,
            Self::Project => Op::Project,
            Self::FrameAddress => Op::FrameAddress,
            Self::ReturnAddress => Op::ReturnAddress,
            Self::StackPointer => Op::StackPointer,
            Self::Jump => Op::Jump,
            Self::Br => Op::Br,
            Self::Switch => Op::Switch,
            Self::Return => Op::Return,
            Self::Unreachable => Op::Unreachable,
            Self::Trap => Op::Trap,
            Self::Resume => Op::Resume,
            Self::Invoke => Op::Invoke,
            Self::InvokeIndirect => Op::InvokeIndirect,
            Self::TailCall => Op::TailCall,
            Self::TailCallIndirect => Op::TailCallIndirect,
            Self::AsmBr => Op::AsmBr,
            Self::NonCpu(NonCpuOp::Suspend) => Op::Suspend,
            Self::NonCpu(NonCpuOp::Cancelled) => Op::Cancelled,
            Self::NonCpu(NonCpuOp::AddrSpaceCast) => Op::AddrSpaceCast,
            Self::NonCpu(NonCpuOp::GpuBarrier) => Op::GpuBarrier,
            Self::NonCpu(NonCpuOp::SubgroupOp) => Op::SubgroupOp,
            Self::NonCpu(NonCpuOp::GpuBuiltin) => Op::GpuBuiltin,
            Self::NonCpu(NonCpuOp::GpuDiscard) => Op::GpuDiscard,
            Self::NonCpu(NonCpuOp::GpuDeriv) => Op::GpuDeriv,
            Self::NonCpu(NonCpuOp::TexSample) => Op::TexSample,
            Self::NonCpu(NonCpuOp::RayQuery) => Op::RayQuery,
            Self::DynAlloca => Op::DynAlloca,
            Self::StackSave => Op::StackSave,
            Self::StackRestore => Op::StackRestore,
        }
    }
}

impl Op {
    /// Classify every wire opcode before target-specific admission.
    pub const fn legal_op(self) -> LegalOp {
        match self {
            Self::Param => LegalOp::Param,
            Self::Iconst => LegalOp::Iconst,
            Self::IconstWide => LegalOp::IconstWide,
            Self::Fconst => LegalOp::Fconst,
            Self::FconstWide => LegalOp::FconstWide,
            Self::Vconst => LegalOp::Vconst,
            Self::Null => LegalOp::Null,
            Self::Uninit => LegalOp::Uninit,
            Self::Add => LegalOp::Add,
            Self::Sub => LegalOp::Sub,
            Self::Mul => LegalOp::Mul,
            Self::Neg => LegalOp::Neg,
            Self::Udiv => LegalOp::Udiv,
            Self::Sdiv => LegalOp::Sdiv,
            Self::Urem => LegalOp::Urem,
            Self::Srem => LegalOp::Srem,
            Self::And => LegalOp::And,
            Self::Or => LegalOp::Or,
            Self::Xor => LegalOp::Xor,
            Self::Not => LegalOp::Not,
            Self::Shl => LegalOp::Shl,
            Self::Lshr => LegalOp::Lshr,
            Self::Ashr => LegalOp::Ashr,
            Self::Rotl => LegalOp::Rotl,
            Self::Rotr => LegalOp::Rotr,
            Self::Umulhi => LegalOp::Umulhi,
            Self::Smulhi => LegalOp::Smulhi,
            Self::UaddSat => LegalOp::UaddSat,
            Self::SaddSat => LegalOp::SaddSat,
            Self::UsubSat => LegalOp::UsubSat,
            Self::SsubSat => LegalOp::SsubSat,
            Self::Umin => LegalOp::Umin,
            Self::Umax => LegalOp::Umax,
            Self::Smin => LegalOp::Smin,
            Self::Smax => LegalOp::Smax,
            Self::UaddOverflow => LegalOp::UaddOverflow,
            Self::SaddOverflow => LegalOp::SaddOverflow,
            Self::UsubOverflow => LegalOp::UsubOverflow,
            Self::SsubOverflow => LegalOp::SsubOverflow,
            Self::UmulOverflow => LegalOp::UmulOverflow,
            Self::SmulOverflow => LegalOp::SmulOverflow,
            Self::Clz => LegalOp::Clz,
            Self::Ctz => LegalOp::Ctz,
            Self::Popcnt => LegalOp::Popcnt,
            Self::Bswap => LegalOp::Bswap,
            Self::Bitrev => LegalOp::Bitrev,
            Self::Icmp => LegalOp::Icmp,
            Self::Fcmp => LegalOp::Fcmp,
            Self::Select => LegalOp::Select,
            Self::Zext => LegalOp::Conversion(ConversionOp::Zext),
            Self::Sext => LegalOp::Conversion(ConversionOp::Sext),
            Self::Trunc => LegalOp::Conversion(ConversionOp::Trunc),
            Self::Fpext => LegalOp::Conversion(ConversionOp::Fpext),
            Self::Fptrunc => LegalOp::Conversion(ConversionOp::Fptrunc),
            Self::FptoUi => LegalOp::Conversion(ConversionOp::FptoUi),
            Self::FptoSi => LegalOp::Conversion(ConversionOp::FptoSi),
            Self::UitoFp => LegalOp::Conversion(ConversionOp::UitoFp),
            Self::SitoFp => LegalOp::Conversion(ConversionOp::SitoFp),
            Self::Bitcast => LegalOp::Conversion(ConversionOp::Bitcast),
            Self::Fadd => LegalOp::Fadd,
            Self::Fsub => LegalOp::Fsub,
            Self::Fmul => LegalOp::Fmul,
            Self::Fdiv => LegalOp::Fdiv,
            Self::Frem => LegalOp::Frem,
            Self::FminNum => LegalOp::FminNum,
            Self::FmaxNum => LegalOp::FmaxNum,
            Self::Fminimum => LegalOp::Fminimum,
            Self::Fmaximum => LegalOp::Fmaximum,
            Self::Fcopysign => LegalOp::Fcopysign,
            Self::Fneg => LegalOp::Fneg,
            Self::Fabs => LegalOp::Fabs,
            Self::Sqrt => LegalOp::Sqrt,
            Self::Floor => LegalOp::Floor,
            Self::Ceil => LegalOp::Ceil,
            Self::Ftrunc => LegalOp::Ftrunc,
            Self::Nearest => LegalOp::Nearest,
            Self::Fround => LegalOp::Fround,
            Self::Fma => LegalOp::Fma,
            Self::Fmuladd => LegalOp::Fmuladd,
            Self::Freeze => LegalOp::Freeze,
            Self::Assume => LegalOp::Assume,
            Self::PtrAdd => LegalOp::PtrAdd,
            Self::PtrAddr => LegalOp::PtrAddr,
            Self::Expose => LegalOp::Expose,
            Self::FromExposed => LegalOp::FromExposed,
            Self::PtrWithAddr => LegalOp::PtrWithAddr,
            Self::FuncAddr => LegalOp::FuncAddr,
            Self::DataAddr => LegalOp::DataAddr,
            Self::TlsAddr => LegalOp::TlsAddr,
            Self::SlotAddr => LegalOp::SlotAddr,
            Self::SlotLive => LegalOp::SlotLive,
            Self::SlotDead => LegalOp::SlotDead,
            Self::Load => LegalOp::Load,
            Self::Store => LegalOp::Store,
            Self::Memcpy => LegalOp::Memcpy,
            Self::Memmove => LegalOp::Memmove,
            Self::Memset => LegalOp::Memset,
            Self::Memcmp => LegalOp::Memcmp,
            Self::AtomicLoad => LegalOp::AtomicLoad,
            Self::AtomicStore => LegalOp::AtomicStore,
            Self::AtomicRmw => LegalOp::AtomicRmw,
            Self::Cmpxchg => LegalOp::Cmpxchg,
            Self::Fence => LegalOp::Fence,
            Self::Splat => LegalOp::Splat,
            Self::Extract => LegalOp::Extract,
            Self::Insert => LegalOp::Insert,
            Self::Shuffle => LegalOp::Shuffle,
            Self::Swizzle => LegalOp::Swizzle,
            Self::ReduceAdd => LegalOp::ReduceAdd,
            Self::ReduceMul => LegalOp::ReduceMul,
            Self::ReduceAnd => LegalOp::ReduceAnd,
            Self::ReduceOr => LegalOp::ReduceOr,
            Self::ReduceXor => LegalOp::ReduceXor,
            Self::ReduceUmin => LegalOp::ReduceUmin,
            Self::ReduceUmax => LegalOp::ReduceUmax,
            Self::ReduceSmin => LegalOp::ReduceSmin,
            Self::ReduceSmax => LegalOp::ReduceSmax,
            Self::ReduceFadd => LegalOp::ReduceFadd,
            Self::ReduceFmul => LegalOp::ReduceFmul,
            Self::ReduceFmin => LegalOp::ReduceFmin,
            Self::ReduceFmax => LegalOp::ReduceFmax,
            Self::Bitmask => LegalOp::Bitmask,
            Self::MaskedLoad => LegalOp::NonCpu(NonCpuOp::MaskedLoad),
            Self::MaskedStore => LegalOp::NonCpu(NonCpuOp::MaskedStore),
            Self::Gather => LegalOp::NonCpu(NonCpuOp::Gather),
            Self::Scatter => LegalOp::NonCpu(NonCpuOp::Scatter),
            Self::Call => LegalOp::Call,
            Self::CallIndirect => LegalOp::CallIndirect,
            Self::TargetIntrinsic => LegalOp::TargetIntrinsic,
            Self::Asm => LegalOp::Asm,
            Self::Project => LegalOp::Project,
            Self::FrameAddress => LegalOp::FrameAddress,
            Self::ReturnAddress => LegalOp::ReturnAddress,
            Self::StackPointer => LegalOp::StackPointer,
            Self::Jump => LegalOp::Jump,
            Self::Br => LegalOp::Br,
            Self::Switch => LegalOp::Switch,
            Self::Return => LegalOp::Return,
            Self::Unreachable => LegalOp::Unreachable,
            Self::Trap => LegalOp::Trap,
            Self::Resume => LegalOp::Resume,
            Self::Invoke => LegalOp::Invoke,
            Self::InvokeIndirect => LegalOp::InvokeIndirect,
            Self::TailCall => LegalOp::TailCall,
            Self::TailCallIndirect => LegalOp::TailCallIndirect,
            Self::AsmBr => LegalOp::AsmBr,
            Self::Suspend => LegalOp::NonCpu(NonCpuOp::Suspend),
            Self::Cancelled => LegalOp::NonCpu(NonCpuOp::Cancelled),
            Self::AddrSpaceCast => LegalOp::NonCpu(NonCpuOp::AddrSpaceCast),
            Self::GpuBarrier => LegalOp::NonCpu(NonCpuOp::GpuBarrier),
            Self::SubgroupOp => LegalOp::NonCpu(NonCpuOp::SubgroupOp),
            Self::GpuBuiltin => LegalOp::NonCpu(NonCpuOp::GpuBuiltin),
            Self::GpuDiscard => LegalOp::NonCpu(NonCpuOp::GpuDiscard),
            Self::GpuDeriv => LegalOp::NonCpu(NonCpuOp::GpuDeriv),
            Self::TexSample => LegalOp::NonCpu(NonCpuOp::TexSample),
            Self::RayQuery => LegalOp::NonCpu(NonCpuOp::RayQuery),
            Self::DynAlloca => LegalOp::DynAlloca,
            Self::StackSave => LegalOp::StackSave,
            Self::StackRestore => LegalOp::StackRestore,
        }
    }

    /// Every operation, in wire order.
    pub const ALL: &'static [Op] = &[
        Op::Param, Op::Iconst, Op::IconstWide, Op::Fconst, Op::FconstWide, Op::Vconst,
        Op::Null, Op::Uninit, Op::Add, Op::Sub, Op::Mul, Op::Neg,
        Op::Udiv, Op::Sdiv, Op::Urem, Op::Srem, Op::And, Op::Or,
        Op::Xor, Op::Not, Op::Shl, Op::Lshr, Op::Ashr, Op::Rotl,
        Op::Rotr, Op::Umulhi, Op::Smulhi, Op::UaddSat, Op::SaddSat, Op::UsubSat,
        Op::SsubSat, Op::Umin, Op::Umax, Op::Smin, Op::Smax, Op::UaddOverflow,
        Op::SaddOverflow, Op::UsubOverflow, Op::SsubOverflow, Op::UmulOverflow, Op::SmulOverflow, Op::Clz,
        Op::Ctz, Op::Popcnt, Op::Bswap, Op::Bitrev, Op::Icmp, Op::Fcmp,
        Op::Select, Op::Zext, Op::Sext, Op::Trunc, Op::Fpext, Op::Fptrunc,
        Op::FptoUi, Op::FptoSi, Op::UitoFp, Op::SitoFp, Op::Bitcast, Op::Fadd,
        Op::Fsub, Op::Fmul, Op::Fdiv, Op::Frem, Op::FminNum, Op::FmaxNum,
        Op::Fminimum, Op::Fmaximum, Op::Fcopysign, Op::Fneg, Op::Fabs, Op::Sqrt,
        Op::Floor, Op::Ceil, Op::Ftrunc, Op::Nearest, Op::Fround, Op::Fma,
        Op::Fmuladd, Op::Freeze, Op::Assume, Op::PtrAdd, Op::PtrAddr, Op::Expose,
        Op::FromExposed, Op::PtrWithAddr, Op::FuncAddr, Op::DataAddr, Op::TlsAddr, Op::SlotAddr,
        Op::SlotLive, Op::SlotDead, Op::Load, Op::Store, Op::Memcpy, Op::Memmove,
        Op::Memset, Op::Memcmp, Op::AtomicLoad, Op::AtomicStore, Op::AtomicRmw, Op::Cmpxchg,
        Op::Fence, Op::Splat, Op::Extract, Op::Insert, Op::Shuffle, Op::Swizzle,
        Op::ReduceAdd, Op::ReduceMul, Op::ReduceAnd, Op::ReduceOr, Op::ReduceXor, Op::ReduceUmin,
        Op::ReduceUmax, Op::ReduceSmin, Op::ReduceSmax, Op::ReduceFadd, Op::ReduceFmul, Op::ReduceFmin,
        Op::ReduceFmax, Op::Bitmask, Op::MaskedLoad, Op::MaskedStore, Op::Gather, Op::Scatter,
        Op::Call, Op::CallIndirect, Op::TargetIntrinsic, Op::Asm, Op::Project, Op::FrameAddress,
        Op::ReturnAddress, Op::StackPointer, Op::Jump, Op::Br, Op::Switch, Op::Return,
        Op::Unreachable, Op::Trap, Op::Resume, Op::Invoke, Op::InvokeIndirect, Op::TailCall,
        Op::TailCallIndirect, Op::AsmBr, Op::Suspend, Op::Cancelled, Op::AddrSpaceCast, Op::GpuBarrier,
        Op::SubgroupOp, Op::GpuBuiltin, Op::GpuDiscard, Op::GpuDeriv, Op::TexSample, Op::RayQuery,
        Op::DynAlloca, Op::StackSave, Op::StackRestore,
    ];
    pub const COUNT: usize = Op::ALL.len();

    /// What the operation takes and makes.
    pub const fn info(self) -> &'static Info {
        match self {
            Self::Param => &Info {
                name: "param", layout: NONE, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Iconst => &Info {
                name: "iconst", layout: IMM, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::IconstWide => &Info {
                name: "iconst_wide", layout: CONST, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Fconst => &Info {
                name: "fconst", layout: IMM, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::FconstWide => &Info {
                name: "fconst_wide", layout: CONST, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Vconst => &Info {
                name: "vconst", layout: CONST, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Null => &Info {
                name: "null", layout: NONE, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Uninit => &Info {
                name: "uninit", layout: NONE, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Add => &Info {
                name: "add", layout: VV, result: Res::Some,
                flags: FlagClass::Wrap, attrs: AttrUse::None, end: End::No,
            },
            Self::Sub => &Info {
                name: "sub", layout: VV, result: Res::Some,
                flags: FlagClass::Wrap, attrs: AttrUse::None, end: End::No,
            },
            Self::Mul => &Info {
                name: "mul", layout: VV, result: Res::Some,
                flags: FlagClass::Wrap, attrs: AttrUse::None, end: End::No,
            },
            Self::Neg => &Info {
                name: "neg", layout: V, result: Res::Some,
                flags: FlagClass::Neg, attrs: AttrUse::None, end: End::No,
            },
            Self::Udiv => &Info {
                name: "udiv", layout: VV, result: Res::Some,
                flags: FlagClass::Div, attrs: AttrUse::None, end: End::No,
            },
            Self::Sdiv => &Info {
                name: "sdiv", layout: VV, result: Res::Some,
                flags: FlagClass::Div, attrs: AttrUse::None, end: End::No,
            },
            Self::Urem => &Info {
                name: "urem", layout: VV, result: Res::Some,
                flags: FlagClass::Rem, attrs: AttrUse::None, end: End::No,
            },
            Self::Srem => &Info {
                name: "srem", layout: VV, result: Res::Some,
                flags: FlagClass::Rem, attrs: AttrUse::None, end: End::No,
            },
            Self::And => &Info {
                name: "and", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Or => &Info {
                name: "or", layout: VV, result: Res::Some,
                flags: FlagClass::Or, attrs: AttrUse::None, end: End::No,
            },
            Self::Xor => &Info {
                name: "xor", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Not => &Info {
                name: "not", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Shl => &Info {
                name: "shl", layout: VV, result: Res::Some,
                flags: FlagClass::Shl, attrs: AttrUse::None, end: End::No,
            },
            Self::Lshr => &Info {
                name: "lshr", layout: VV, result: Res::Some,
                flags: FlagClass::Shr, attrs: AttrUse::None, end: End::No,
            },
            Self::Ashr => &Info {
                name: "ashr", layout: VV, result: Res::Some,
                flags: FlagClass::Shr, attrs: AttrUse::None, end: End::No,
            },
            Self::Rotl => &Info {
                name: "rotl", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Rotr => &Info {
                name: "rotr", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Umulhi => &Info {
                name: "umulhi", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Smulhi => &Info {
                name: "smulhi", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::UaddSat => &Info {
                name: "uadd_sat", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::SaddSat => &Info {
                name: "sadd_sat", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::UsubSat => &Info {
                name: "usub_sat", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::SsubSat => &Info {
                name: "ssub_sat", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Umin => &Info {
                name: "umin", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Umax => &Info {
                name: "umax", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Smin => &Info {
                name: "smin", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Smax => &Info {
                name: "smax", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::UaddOverflow => &Info {
                name: "uadd_overflow", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::SaddOverflow => &Info {
                name: "sadd_overflow", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::UsubOverflow => &Info {
                name: "usub_overflow", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::SsubOverflow => &Info {
                name: "ssub_overflow", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::UmulOverflow => &Info {
                name: "umul_overflow", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::SmulOverflow => &Info {
                name: "smul_overflow", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Clz => &Info {
                name: "clz", layout: V, result: Res::Some,
                flags: FlagClass::Count, attrs: AttrUse::None, end: End::No,
            },
            Self::Ctz => &Info {
                name: "ctz", layout: V, result: Res::Some,
                flags: FlagClass::Count, attrs: AttrUse::None, end: End::No,
            },
            Self::Popcnt => &Info {
                name: "popcnt", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Bswap => &Info {
                name: "bswap", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Bitrev => &Info {
                name: "bitrev", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Icmp => &Info {
                name: "icmp", layout: Layout::Extra(&[Field::IntCond, Field::Value, Field::Value]), result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Fcmp => &Info {
                name: "fcmp", layout: Layout::Extra(&[Field::FloatCond, Field::Value, Field::Value]), result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Select => &Info {
                name: "select", layout: VVV, result: Res::Some,
                flags: FlagClass::Select, attrs: AttrUse::None, end: End::No,
            },
            Self::Zext => &Info {
                name: "zext", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Sext => &Info {
                name: "sext", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Trunc => &Info {
                name: "trunc", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Fpext => &Info {
                name: "fpext", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Fptrunc => &Info {
                name: "fptrunc", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::FptoUi => &Info {
                name: "fptoui", layout: V, result: Res::Some,
                flags: FlagClass::Cvt, attrs: AttrUse::None, end: End::No,
            },
            Self::FptoSi => &Info {
                name: "fptosi", layout: V, result: Res::Some,
                flags: FlagClass::Cvt, attrs: AttrUse::None, end: End::No,
            },
            Self::UitoFp => &Info {
                name: "uitofp", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::SitoFp => &Info {
                name: "sitofp", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Bitcast => &Info {
                name: "bitcast", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Fadd => &Info {
                name: "fadd", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fsub => &Info {
                name: "fsub", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fmul => &Info {
                name: "fmul", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fdiv => &Info {
                name: "fdiv", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Frem => &Info {
                name: "frem", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::FminNum => &Info {
                name: "fmin_num", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::FmaxNum => &Info {
                name: "fmax_num", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fminimum => &Info {
                name: "fminimum", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fmaximum => &Info {
                name: "fmaximum", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fcopysign => &Info {
                name: "fcopysign", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fneg => &Info {
                name: "fneg", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fabs => &Info {
                name: "fabs", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Sqrt => &Info {
                name: "sqrt", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Floor => &Info {
                name: "floor", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Ceil => &Info {
                name: "ceil", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Ftrunc => &Info {
                name: "ftrunc", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Nearest => &Info {
                name: "nearest", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fround => &Info {
                name: "fround", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fma => &Info {
                name: "fma", layout: VVV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Fmuladd => &Info {
                name: "fmuladd", layout: VVV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Freeze => &Info {
                name: "freeze", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Assume => &Info {
                name: "assume", layout: V, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::PtrAdd => &Info {
                name: "ptr_add", layout: VV, result: Res::Some,
                flags: FlagClass::PtrAdd, attrs: AttrUse::None, end: End::No,
            },
            Self::PtrAddr => &Info {
                name: "ptr_addr", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Expose => &Info {
                name: "expose", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::FromExposed => &Info {
                name: "from_exposed", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::PtrWithAddr => &Info {
                name: "ptr_with_addr", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::FuncAddr => &Info {
                name: "func_addr", layout: REF, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::DataAddr => &Info {
                name: "data_addr", layout: REF, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::TlsAddr => &Info {
                name: "tls_addr", layout: REF, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::SlotAddr => &Info {
                name: "slot_addr", layout: SLOT, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::SlotLive => &Info {
                name: "slot_live", layout: SLOT, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::SlotDead => &Info {
                name: "slot_dead", layout: SLOT, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Load => &Info {
                name: "load", layout: Layout::Extra(&[Field::Value, Field::Offset]), result: Res::Some,
                flags: FlagClass::Mem, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Store => &Info {
                name: "store", layout: Layout::Extra(&[Field::Value, Field::Value, Field::Offset]), result: Res::None,
                flags: FlagClass::Mem, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Memcpy => &Info {
                name: "memcpy", layout: VVV, result: Res::None,
                flags: FlagClass::Bulk, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Memmove => &Info {
                name: "memmove", layout: VVV, result: Res::None,
                flags: FlagClass::Bulk, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Memset => &Info {
                name: "memset", layout: VVV, result: Res::None,
                flags: FlagClass::Bulk, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Memcmp => &Info {
                name: "memcmp", layout: VVV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::Mem, end: End::No,
            },
            Self::AtomicLoad => &Info {
                name: "atomic_load", layout: V, result: Res::Some,
                flags: FlagClass::Atomic, attrs: AttrUse::Mem, end: End::No,
            },
            Self::AtomicStore => &Info {
                name: "atomic_store", layout: VV, result: Res::None,
                flags: FlagClass::Atomic, attrs: AttrUse::Mem, end: End::No,
            },
            Self::AtomicRmw => &Info {
                name: "atomic_rmw", layout: Layout::Extra(&[Field::Rmw, Field::Value, Field::Value]), result: Res::Some,
                flags: FlagClass::Atomic, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Cmpxchg => &Info {
                name: "cmpxchg", layout: VVV, result: Res::Some,
                flags: FlagClass::Cmpxchg, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Fence => &Info {
                name: "fence", layout: NONE, result: Res::None,
                flags: FlagClass::Fence, attrs: AttrUse::None, end: End::No,
            },
            Self::Splat => &Info {
                name: "splat", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Extract => &Info {
                name: "extract", layout: Layout::Extra(&[Field::Value, Field::Imm]), result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Insert => &Info {
                name: "insert", layout: Layout::Extra(&[Field::Value, Field::Value, Field::Imm]), result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Shuffle => &Info {
                name: "shuffle", layout: Layout::Extra(&[Field::Value, Field::Value, Field::Mask]), result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Swizzle => &Info {
                name: "swizzle", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceAdd => &Info {
                name: "reduce_add", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceMul => &Info {
                name: "reduce_mul", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceAnd => &Info {
                name: "reduce_and", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceOr => &Info {
                name: "reduce_or", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceXor => &Info {
                name: "reduce_xor", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceUmin => &Info {
                name: "reduce_umin", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceUmax => &Info {
                name: "reduce_umax", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceSmin => &Info {
                name: "reduce_smin", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceSmax => &Info {
                name: "reduce_smax", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceFadd => &Info {
                name: "reduce_fadd", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceFmul => &Info {
                name: "reduce_fmul", layout: VV, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceFmin => &Info {
                name: "reduce_fmin", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::ReduceFmax => &Info {
                name: "reduce_fmax", layout: V, result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::Bitmask => &Info {
                name: "bitmask", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::MaskedLoad => &Info {
                name: "masked_load", layout: VVV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::Mem, end: End::No,
            },
            Self::MaskedStore => &Info {
                name: "masked_store", layout: VVV, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Gather => &Info {
                name: "gather", layout: VVV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Scatter => &Info {
                name: "scatter", layout: VVV, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::Mem, end: End::No,
            },
            Self::Call => &Info {
                name: "call", layout: Layout::Extra(&[Field::Ref, Field::Sig, Field::Values]), result: Res::Any,
                flags: FlagClass::Call, attrs: AttrUse::None, end: End::No,
            },
            Self::CallIndirect => &Info {
                name: "call_indirect", layout: Layout::Extra(&[Field::Value, Field::Sig, Field::Values]), result: Res::Any,
                flags: FlagClass::Call, attrs: AttrUse::None, end: End::No,
            },
            Self::TargetIntrinsic => &Info {
                name: "target_intrinsic", layout: Layout::Extra(&[Field::Intrinsic, Field::Values]), result: Res::Any,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Asm => &Info {
                name: "asm", layout: Layout::Extra(&[Field::Asm, Field::Values]), result: Res::Any,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Project => &Info {
                name: "project", layout: Layout::Extra(&[Field::Value, Field::Imm]), result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::FrameAddress => &Info {
                name: "frame_address", layout: NONE, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::ReturnAddress => &Info {
                name: "return_address", layout: NONE, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::StackPointer => &Info {
                name: "stack_pointer", layout: NONE, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::Jump => &Info {
                name: "jump", layout: Layout::Extra(&[Field::Target]), result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::Br => &Info {
                name: "br", layout: Layout::Extra(&[Field::Value, Field::Target, Field::Target]), result: Res::None,
                flags: FlagClass::Br, attrs: AttrUse::None, end: End::Yes,
            },
            Self::Switch => &Info {
                name: "switch", layout: Layout::Extra(&[Field::Value, Field::Target, Field::Cases]), result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::Return => &Info {
                name: "return", layout: Layout::Extra(&[Field::Values]), result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::Unreachable => &Info {
                name: "unreachable", layout: NONE, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::Trap => &Info {
                name: "trap", layout: IMM, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::Resume => &Info {
                name: "resume", layout: V, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::Invoke => &Info {
                name: "invoke", layout: Layout::Extra(&[Field::Ref, Field::Sig, Field::Block, Field::Block, Field::Values]), result: Res::Any,
                flags: FlagClass::Call, attrs: AttrUse::None, end: End::Yes,
            },
            Self::InvokeIndirect => &Info {
                name: "invoke_indirect", layout: Layout::Extra(&[Field::Value, Field::Sig, Field::Block, Field::Block, Field::Values]), result: Res::Any,
                flags: FlagClass::Call, attrs: AttrUse::None, end: End::Yes,
            },
            Self::TailCall => &Info {
                name: "tail_call", layout: Layout::Extra(&[Field::Ref, Field::Sig, Field::Values]), result: Res::None,
                flags: FlagClass::Call, attrs: AttrUse::None, end: End::Yes,
            },
            Self::TailCallIndirect => &Info {
                name: "tail_call_indirect", layout: Layout::Extra(&[Field::Value, Field::Sig, Field::Values]), result: Res::None,
                flags: FlagClass::Call, attrs: AttrUse::None, end: End::Yes,
            },
            Self::AsmBr => &Info {
                name: "asm_br", layout: Layout::Extra(&[Field::Asm, Field::Block, Field::Blocks, Field::Values]), result: Res::Any,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::Suspend => &Info {
                name: "suspend", layout: Layout::Extra(&[Field::Imm, Field::Block, Field::Block, Field::Values]), result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::Cancelled => &Info {
                name: "cancelled", layout: NONE, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::AddrSpaceCast => &Info {
                name: "addrspace_cast", layout: V, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::GpuBarrier => &Info {
                name: "gpu_barrier", layout: IMM, result: Res::None,
                flags: FlagClass::Fence, attrs: AttrUse::None, end: End::No,
            },
            Self::SubgroupOp => &Info {
                name: "subgroup_op", layout: Layout::Extra(&[Field::Imm, Field::Values]), result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::GpuBuiltin => &Info {
                name: "gpu_builtin", layout: IMM, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::GpuDiscard => &Info {
                name: "gpu_discard", layout: NONE, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::Yes,
            },
            Self::GpuDeriv => &Info {
                name: "gpu_deriv", layout: Layout::Extra(&[Field::Imm, Field::Value]), result: Res::Some,
                flags: FlagClass::Float, attrs: AttrUse::None, end: End::No,
            },
            Self::TexSample => &Info {
                name: "tex_sample", layout: Layout::Extra(&[Field::Imm, Field::Value, Field::Value, Field::Values]), result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::RayQuery => &Info {
                name: "ray_query", layout: Layout::Extra(&[Field::Imm, Field::Values]), result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::DynAlloca => &Info {
                name: "dyn_alloca", layout: VV, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::StackSave => &Info {
                name: "stack_save", layout: NONE, result: Res::Some,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
            Self::StackRestore => &Info {
                name: "stack_restore", layout: V, result: Res::None,
                flags: FlagClass::None, attrs: AttrUse::None, end: End::No,
            },
        }
    }
}

const PURE_BLAZE_INTRINSICS: &[&str] = &[
    "a64.crc32b",
    "a64.crc32cb",
    "a64.crc32ch",
    "a64.crc32cw",
    "a64.crc32cx",
    "a64.crc32h",
    "a64.crc32w",
    "a64.crc32x",
    "a64.sha256h",
    "a64.sha256h2",
    "a64.sha256su0",
    "a64.sha256su1",
    "neon.bf16.widen.hi",
    "neon.bf16.widen.lo",
    "neon.bfcvtn.4s",
    "neon.fcvtl.4h",
    "neon.fcvtl2.8h",
    "neon.fcvtn.4s",
    "neon.sdot",
    "neon.tbl16",
    "neon.tbl64",
    "neon.udot",
    "neon.unpack.i4.hi",
    "neon.unpack.i4.lo",
    "neon.unpack.u4.hi",
    "neon.unpack.u4.lo",
];

const PURE_AARCH64_EXACT: &[&str] = &[
    "crc32b",
    "crc32cb",
    "crc32ch",
    "crc32cw",
    "crc32cx",
    "crc32h",
    "crc32w",
    "crc32x",
    "crypto.aesd",
    "crypto.aese",
    "crypto.aesimc",
    "crypto.aesmc",
    "crypto.rax1",
    "crypto.sha1c",
    "crypto.sha1h",
    "crypto.sha1m",
    "crypto.sha1p",
    "crypto.sha1su0",
    "crypto.sha1su1",
    "crypto.sha256h",
    "crypto.sha256h2",
    "crypto.sha256su0",
    "crypto.sha256su1",
    "crypto.sha512h",
    "crypto.sha512h2",
    "crypto.sha512su0",
    "crypto.sha512su1",
    "crypto.xar",
    "neon.pmull.v8i16",
    "neon.pmull64",
    "neon.sdot.v2i32.v8i8",
    "neon.sdot.v4i32.v16i8",
    "neon.udot.v2i32.v8i8",
    "neon.udot.v4i32.v16i8",
];

const PURE_X86_EXACT: &[&str] = &[
    "aesni.aesimc",
    "aesni.aeskeygenassist",
    "avx.vpermilvar.pd",
    "avx.vpermilvar.pd.256",
    "avx.vpermilvar.ps",
    "avx.vpermilvar.ps.256",
    "avx2.mpsadbw",
    "avx2.packssdw",
    "avx2.packsswb",
    "avx2.packusdw",
    "avx2.packuswb",
    "avx2.permd",
    "avx2.permps",
    "avx2.pmadd.ub.sw",
    "avx2.pmul.hr.sw",
    "avx2.pshuf.b",
    "avx2.psign.b",
    "avx2.psign.d",
    "avx2.psign.w",
    "avx2.psllv.d",
    "avx2.psllv.d.256",
    "avx2.psllv.q",
    "avx2.psllv.q.256",
    "avx2.psrav.d",
    "avx2.psrav.d.256",
    "avx2.psrlv.d",
    "avx2.psrlv.d.256",
    "avx2.psrlv.q",
    "avx2.psrlv.q.256",
    "pclmulqdq",
    "pclmulqdq.256",
    "pclmulqdq.512",
    "sha1msg1",
    "sha1msg2",
    "sha1nexte",
    "sha1rnds4",
    "sha256msg1",
    "sha256msg2",
    "sha256rnds2",
    "sse2.packssdw.128",
    "sse2.packsswb.128",
    "sse2.packuswb.128",
    "sse41.insertps",
    "sse41.mpsadbw",
    "sse41.packusdw",
    "sse41.phminposuw",
    "sse41.ptestnzc",
    "sse42.crc32.32.16",
    "sse42.crc32.32.32",
    "sse42.crc32.32.8",
    "sse42.crc32.64.64",
    "ssse3.pmadd.ub.sw.128",
    "ssse3.pmul.hr.sw.128",
    "ssse3.pshuf.b.128",
    "ssse3.psign.b.128",
    "ssse3.psign.d.128",
    "ssse3.psign.w.128",
];

const PURE_X86_BMI: &[&str] = &[
    "bextr.32", "bextr.64", "bzhi.32", "bzhi.64", "pdep.32", "pdep.64", "pext.32", "pext.64",
];

const PURE_X86_AESNI: &[&str] = &[
    "aesdec",
    "aesdec.256",
    "aesdec.512",
    "aesdeclast",
    "aesdeclast.256",
    "aesdeclast.512",
    "aesenc",
    "aesenc.256",
    "aesenc.512",
    "aesenclast",
    "aesenclast.256",
    "aesenclast.512",
];

const PURE_X86_SSE2_AVX2: &[&str] = &[
    "pavg.b", "pavg.w", "pmadd.wd", "pmulh.w", "pmulhu.w", "psad.bw", "psll.d", "psll.q", "psll.w",
    "psra.d", "psra.w", "psrl.d", "psrl.q", "psrl.w",
];

const PURE_LLVM_FP_STEMS: &[&str] = &[
    "llvm.ceil",
    "llvm.copysign",
    "llvm.fabs",
    "llvm.floor",
    "llvm.fma",
    "llvm.maximum",
    "llvm.maxnum",
    "llvm.minimum",
    "llvm.minnum",
    "llvm.round",
    "llvm.roundeven",
    "llvm.sqrt",
    "llvm.trunc",
];

const PURE_LLVM_FP_SUFFIXES: &[&str] = &["f32", "f64", "v1f64", "v2f32", "v2f64", "v4f32"];

const PURE_AARCH64_V8_V16_V4_V2_I: &[&str] = &["v16i8", "v2i32", "v4i16", "v4i32", "v8i16", "v8i8"];
const PURE_AARCH64_SHIFT_I: &[&str] = &[
    "v16i8", "v1i64", "v2i32", "v2i64", "v4i16", "v4i32", "v8i16", "v8i8",
];
const PURE_AARCH64_VEC_ALL: &[&str] = &["v16i8", "v2i64", "v4i32", "v8i16"];
const PURE_AARCH64_NARROW_V: &[&str] = &["v2i32", "v4i16", "v8i8"];
const PURE_AARCH64_MULH_V: &[&str] = &["v2i32", "v4i16", "v4i32", "v8i16"];

#[inline]
fn has_sorted(table: &[&str], key: &str) -> bool {
    table.binary_search(&key).is_ok()
}

/// Whether a target operation can be speculated and reused solely by its inputs.
/// Match whole link names, including overloads. SIMD families include memory
/// accesses, and Blaze kernels can write through pointer arguments.
pub fn is_pure_target_intrinsic(name: &str) -> bool {
    if let Some(op) = name.strip_prefix("blaze.") {
        return has_sorted(PURE_BLAZE_INTRINSICS, op);
    }
    if let Some(op) = name.strip_prefix("llvm.aarch64.") {
        if has_sorted(PURE_AARCH64_EXACT, op) {
            return true;
        }
        let Some((stem, suffix)) = op.rsplit_once('.') else {
            return false;
        };
        if has_sorted(&["crypto.bcaxs", "crypto.bcaxu", "crypto.eor3s", "crypto.eor3u"], stem) {
            return has_sorted(PURE_AARCH64_VEC_ALL, suffix);
        }
        if has_sorted(
            &[
                "neon.tbl1", "neon.tbl2", "neon.tbl3", "neon.tbl4", "neon.tbx1", "neon.tbx2",
                "neon.tbx3", "neon.tbx4",
            ],
            stem,
        ) {
            return suffix == "v8i8" || suffix == "v16i8";
        }
        if stem == "neon.ushl" || stem == "neon.sshl" {
            return has_sorted(PURE_AARCH64_SHIFT_I, suffix);
        }
        if has_sorted(&["neon.smaxp", "neon.sminp", "neon.umaxp", "neon.uminp"], stem) {
            return has_sorted(PURE_AARCH64_V8_V16_V4_V2_I, suffix);
        }
        if stem == "neon.sqdmulh" || stem == "neon.sqrdmulh" {
            return has_sorted(PURE_AARCH64_MULH_V, suffix);
        }
        if stem == "neon.sqshrn" || stem == "neon.uqshrn" {
            return suffix == "i32" || has_sorted(PURE_AARCH64_NARROW_V, suffix);
        }
        if has_sorted(
            &["neon.rshrn", "neon.sqrshrn", "neon.sqrshrun", "neon.sqshrun", "neon.uqrshrn"],
            stem,
        ) {
            return has_sorted(PURE_AARCH64_NARROW_V, suffix);
        }
        return false;
    }
    if let Some(op) = name.strip_prefix("llvm.x86.") {
        if has_sorted(PURE_X86_EXACT, op) {
            return true;
        }
        let Some((family, rest)) = op.split_once('.') else {
            return false;
        };
        if family == "bmi" {
            return has_sorted(PURE_X86_BMI, rest);
        }
        if family == "aesni" {
            return has_sorted(PURE_X86_AESNI, rest);
        }
        if family == "sse2" || family == "avx2" {
            return has_sorted(PURE_X86_SSE2_AVX2, rest);
        }
        return false;
    }
    // Generic, unconstrained FP operations in the frontend's float table.
    // Keep operations that read the active rounding mode (rint, nearbyint) opaque.
    let Some((stem, suffix)) = name.rsplit_once('.') else {
        return false;
    };
    has_sorted(PURE_LLVM_FP_STEMS, stem) && has_sorted(PURE_LLVM_FP_SUFFIXES, suffix)
}

impl View<'_> {
    /// Decode the intrinsic operand only for a checked target instruction.
    pub(crate) fn is_pure_target_intrinsic(&self, inst: usize) -> bool {
        if self.op(inst) != Op::TargetIntrinsic {
            return false;
        }
        let name = self.intrinsic_name(self.operands(inst).intrinsic());
        core::str::from_utf8(name).is_ok_and(is_pure_target_intrinsic)
    }
}

/// Immediate sub-op for [`Op::SubgroupOp`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u32)]
pub enum SubgroupKind {
    Ballot = 0,
    Shuffle = 1,
    ShuffleXor = 2,
    ReduceAdd = 3,
    ReduceMin = 4,
    ReduceMax = 5,
    PrefixAdd = 6,
    BroadcastFirst = 7,
    Elect = 8,
}

impl SubgroupKind {
    pub(crate) const fn to_word(self) -> u32 {
        match self {
            Self::Ballot => 0,
            Self::Shuffle => 1,
            Self::ShuffleXor => 2,
            Self::ReduceAdd => 3,
            Self::ReduceMin => 4,
            Self::ReduceMax => 5,
            Self::PrefixAdd => 6,
            Self::BroadcastFirst => 7,
            Self::Elect => 8,
        }
    }

    pub const fn from_word(w: u32) -> Option<Self> {
        Some(match w {
            0 => Self::Ballot,
            1 => Self::Shuffle,
            2 => Self::ShuffleXor,
            3 => Self::ReduceAdd,
            4 => Self::ReduceMin,
            5 => Self::ReduceMax,
            6 => Self::PrefixAdd,
            7 => Self::BroadcastFirst,
            8 => Self::Elect,
            _ => return None,
        })
    }
}

/// Immediate builtin selector for [`Op::GpuBuiltin`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u32)]
pub enum GpuBuiltinKind {
    GlobalId = 0,
    LocalId = 1,
    WorkgroupId = 2,
    SubgroupId = 3,
    SubgroupLane = 4,
    VertexId = 5,
    InstanceId = 6,
    FragCoord = 7,
    FrontFacing = 8,
}

impl GpuBuiltinKind {
    pub(crate) const fn to_word(self) -> u32 {
        match self {
            Self::GlobalId => 0,
            Self::LocalId => 1,
            Self::WorkgroupId => 2,
            Self::SubgroupId => 3,
            Self::SubgroupLane => 4,
            Self::VertexId => 5,
            Self::InstanceId => 6,
            Self::FragCoord => 7,
            Self::FrontFacing => 8,
        }
    }

    pub const fn from_word(w: u32) -> Option<Self> {
        Some(match w {
            0 => Self::GlobalId,
            1 => Self::LocalId,
            2 => Self::WorkgroupId,
            3 => Self::SubgroupId,
            4 => Self::SubgroupLane,
            5 => Self::VertexId,
            6 => Self::InstanceId,
            7 => Self::FragCoord,
            8 => Self::FrontFacing,
            _ => return None,
        })
    }

    /// Whether this builtin produces a workgroup-uniform value (same across all threads in a
    /// workgroup).
    pub const fn is_workgroup_uniform(self) -> bool {
        matches!(self, Self::WorkgroupId)
    }

    /// Whether this builtin produces a subgroup-uniform value (same across all lanes in a
    /// subgroup).
    pub const fn is_subgroup_uniform(self) -> bool {
        matches!(self, Self::WorkgroupId | Self::SubgroupId)
    }
}

/// Immediate derivative mode for [`Op::GpuDeriv`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u32)]
pub enum GpuDerivKind {
    Dpdx = 0,
    Dpdy = 1,
    Fwidth = 2,
    DpdxFine = 3,
    DpdyFine = 4,
    FwidthFine = 5,
}

impl GpuDerivKind {
    pub(crate) const fn to_word(self) -> u32 {
        match self {
            Self::Dpdx => 0,
            Self::Dpdy => 1,
            Self::Fwidth => 2,
            Self::DpdxFine => 3,
            Self::DpdyFine => 4,
            Self::FwidthFine => 5,
        }
    }

    pub const fn from_word(w: u32) -> Option<Self> {
        Some(match w {
            0 => Self::Dpdx,
            1 => Self::Dpdy,
            2 => Self::Fwidth,
            3 => Self::DpdxFine,
            4 => Self::DpdyFine,
            5 => Self::FwidthFine,
            _ => return None,
        })
    }
}

/// Immediate sampling mode for [`Op::TexSample`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u32)]
pub enum TexSampleKind {
    /// Implicit screen-space LOD derivatives (requires convergent control flow).
    Implicit = 0,
    /// Explicit LOD level (non-convergent).
    Lod = 1,
    /// Explicit gradients `(ddx, ddy)` (non-convergent).
    Grad = 2,
    /// Integer texel load (non-convergent).
    Load = 3,
}

impl TexSampleKind {
    pub(crate) const fn to_word(self) -> u32 {
        match self {
            Self::Implicit => 0,
            Self::Lod => 1,
            Self::Grad => 2,
            Self::Load => 3,
        }
    }

    pub const fn from_word(w: u32) -> Option<Self> {
        Some(match w {
            0 => Self::Implicit,
            1 => Self::Lod,
            2 => Self::Grad,
            3 => Self::Load,
            _ => return None,
        })
    }
}

/// Immediate query kind for [`Op::RayQuery`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u32)]
pub enum RayQueryKind {
    Trace = 0,
    Occluded = 1,
}

impl RayQueryKind {
    pub(crate) const fn to_word(self) -> u32 {
        match self {
            Self::Trace => 0,
            Self::Occluded => 1,
        }
    }

    pub const fn from_word(w: u32) -> Option<Self> {
        Some(match w {
            0 => Self::Trace,
            1 => Self::Occluded,
            _ => return None,
        })
    }
}

/// Bitmask layout for [`Op::GpuBarrier`]'s immediate operand (scope in bits `0..2`, memory space
/// bits in `2..5`).
pub mod gpu_barrier {
    pub const SCOPE_SUBGROUP: u32 = 0;
    pub const SCOPE_WORKGROUP: u32 = 1;
    pub const SCOPE_DEVICE: u32 = 2;
    pub const SCOPE_MASK: u32 = 0x3;
    pub const MEM_SHARED: u32 = 1 << 2;
    pub const MEM_GLOBAL: u32 = 1 << 3;
    pub const MEM_TEXTURE: u32 = 1 << 4;
    pub const VALID_MASK: u32 = (1 << 5) - 1;
}

/// A code of the operation table: its name, layout, result, flags, attributes and end, so a
/// change to any is a change of the record's schema ([`crate::persist::SCHEMA`]).
pub const fn table_code() -> [u64; Op::COUNT] {
    let mut codes = [0; Op::COUNT];
    let mut slots: &mut [u64] = &mut codes;
    let mut infos: &[Info] = &INFOS;
    while let ([info, rest @ ..], [slot, tail @ ..]) = (infos, slots) {
        let mut fields = info.layout.fields();
        let mut code: u64 = match info.layout {
            Layout::None => 1,
            Layout::Data(_) => 2,
            Layout::Extra(_) => 3,
        };
        while let [field, remaining @ ..] = fields {
            code = code.wrapping_mul(37).wrapping_add(field.schema_code() + 1);
            fields = remaining;
        }
        code = code.wrapping_mul(37).wrapping_add(info.result.schema_code());
        code = code.wrapping_mul(37).wrapping_add(info.flags.schema_code());
        code = code.wrapping_mul(37).wrapping_add(info.attrs.schema_code());
        code = code.wrapping_mul(37).wrapping_add(info.end.schema_code());
        let mut name = info.name.as_bytes();
        while let [byte, remaining @ ..] = name {
            code = code.wrapping_mul(131).wrapping_add(u64::from_le_bytes([*byte, 0, 0, 0, 0, 0, 0, 0]));
            name = remaining;
        }
        *slot = code;
        infos = rest;
        slots = tail;
    }
    codes
}

/// A list of values in `extra`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Values<'a>(pub &'a [u32]);

impl<'a> Values<'a> {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn try_get(&self, at: usize) -> Option<Value> {
        self.0.get(at).copied().map(Value)
    }

    pub fn get(&self, at: usize) -> Value {
        self.try_get(at).unwrap_or(Value(crate::func::NONE))
    }

    pub fn iter(self) -> impl ExactSizeIterator<Item = Value> + 'a {
        self.0.iter().map(|&it| Value(it))
    }
}

/// A block and the arguments its parameters take.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Target<'a> {
    pub block: Block,
    pub args: Values<'a>,
}

/// A `switch`'s cases, in order: each value's words and its target.
#[derive(Clone, Copy, Debug)]
pub struct Cases<'a> {
    words: &'a [u32],
    width: usize,
    left: u32,
}

impl<'a> Iterator for Cases<'a> {
    type Item = (&'a [u32], Target<'a>);

    fn next(&mut self) -> Option<Self::Item> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        if self.words.len() < self.width {
            return None;
        }
        let (value, rest) = self.words.split_at(self.width);
        let (&block, rest) = rest.split_first()?;
        let (&n, rest) = rest.split_first()?;
        if rest.len() < crate::index(n) {
            return None;
        }
        let (args, rest) = rest.split_at(crate::index(n));
        self.words = rest;
        Some((value, Target { block: Block(block), args: Values(args) }))
    }
}

/// An instruction's operands, read in layout order after [verification](crate::verify::structure).
/// For raw payloads use [walk] to check lengths. Exhausted cursors yield [crate::func::NONE]
/// or empty lists. The infallible enum accessors are only for the corresponding verified
/// operation, whose tag [View::checked_op] also checks. Use the fallible variants for raw tags.
#[derive(Clone, Copy, Debug)]
pub struct Operands<'a> {
    words: &'a [u32],
    at: usize,
    tys: &'a [u16],
    ty: Ty,
}

impl<'a> Operands<'a> {
    pub(crate) fn from_words(words: &'a [u32], tys: &'a [u16], ty: Ty) -> Self {
        Self { words, at: 0, tys, ty }
    }

    pub(crate) fn try_of(view: View<'a>, inst: usize) -> Option<Self> {
        let op = view.checked_op(inst)?;
        let data = view.data.get(inst)?;
        let words: &'a [u32] = match op.info().layout {
            Layout::None => &[],
            Layout::Data(_) => core::slice::from_ref(data),
            Layout::Extra(_) => view.extra.get(crate::index(*data)..)?,
        };
        Some(Self::from_words(words, view.tys, Ty(*view.tys.get(inst)?)))
    }

    /// How many words have been read.
    pub fn taken(&self) -> usize {
        self.at
    }

    pub fn try_word(&mut self) -> Option<u32> {
        let word = *self.words.get(self.at)?;
        self.at += 1;
        Some(word)
    }

    pub fn word(&mut self) -> u32 {
        self.try_word().unwrap_or(crate::func::NONE)
    }

    fn try_take_words(&mut self, n: usize) -> Option<&'a [u32]> {
        let list = self.words.get(self.at..)?.get(..n)?;
        self.at += n;
        Some(list)
    }

    fn try_list(&mut self) -> Option<&'a [u32]> {
        let n = crate::index(self.try_word()?);
        self.try_take_words(n)
    }

    fn list(&mut self) -> &'a [u32] {
        self.try_list().unwrap_or_else(|| {
            self.at = self.words.len();
            &[]
        })
    }

    pub fn try_value(&mut self) -> Option<Value> {
        let value = Value(self.try_word()?);
        self.tys.get(value.index())?;
        Some(value)
    }

    pub fn value(&mut self) -> Value {
        Value(self.word())
    }

    pub fn try_imm(&mut self) -> Option<u32> {
        self.try_word()
    }

    pub fn imm(&mut self) -> u32 {
        self.word()
    }

    pub fn try_offset(&mut self) -> Option<i32> {
        Some(i32::from_ne_bytes(self.try_word()?.to_ne_bytes()))
    }

    pub fn offset(&mut self) -> i32 {
        i32::from_ne_bytes(self.word().to_ne_bytes())
    }

    pub fn try_int_cond(&mut self) -> Option<IntCond> {
        IntCond::from_word(self.try_word()?)
    }

    pub fn int_cond(&mut self) -> IntCond {
        self.try_int_cond().unwrap_or(IntCond::Eq)
    }

    pub fn try_float_cond(&mut self) -> Option<FloatCond> {
        FloatCond::from_word(self.try_word()?)
    }

    pub fn float_cond(&mut self) -> FloatCond {
        self.try_float_cond().unwrap_or(FloatCond::False)
    }

    pub fn try_rmw(&mut self) -> Option<AtomicRmw> {
        AtomicRmw::from_word(self.try_word()?)
    }

    pub fn rmw(&mut self) -> AtomicRmw {
        self.try_rmw().unwrap_or(AtomicRmw::Xchg)
    }

    pub fn try_reference(&mut self) -> Option<RefId> {
        Some(RefId(self.try_word()?))
    }

    pub fn reference(&mut self) -> RefId {
        RefId(self.word())
    }

    pub fn try_sig(&mut self) -> Option<SigId> {
        Some(SigId(self.try_word()?))
    }

    pub fn sig(&mut self) -> SigId {
        SigId(self.word())
    }

    pub fn try_slot(&mut self) -> Option<SlotId> {
        Some(SlotId(self.try_word()?))
    }

    pub fn slot(&mut self) -> SlotId {
        SlotId(self.word())
    }

    pub fn try_intrinsic(&mut self) -> Option<IntrinsicId> {
        Some(IntrinsicId(self.try_word()?))
    }

    pub fn intrinsic(&mut self) -> IntrinsicId {
        IntrinsicId(self.word())
    }

    pub fn try_asm(&mut self) -> Option<AsmId> {
        Some(AsmId(self.try_word()?))
    }

    pub fn asm(&mut self) -> AsmId {
        AsmId(self.word())
    }

    pub fn try_block(&mut self) -> Option<Block> {
        Some(Block(self.try_word()?))
    }

    pub fn block(&mut self) -> Block {
        Block(self.word())
    }

    /// Check the encoded span. The caller checks the destination against its CFG.
    pub fn try_target(&mut self) -> Option<Target<'a>> {
        Some(Target { block: self.try_block()?, args: self.try_values()? })
    }

    pub fn target(&mut self) -> Target<'a> {
        let block = self.block();
        Target { block, args: self.values() }
    }

    pub fn try_values(&mut self) -> Option<Values<'a>> {
        let values = Values(self.try_list()?);
        values.iter().all(|v| v.index() < self.tys.len()).then_some(values)
    }

    pub fn values(&mut self) -> Values<'a> {
        Values(self.list())
    }

    pub fn try_blocks(&mut self) -> Option<&'a [u32]> {
        self.try_list()
    }

    pub fn blocks(&mut self) -> &'a [u32] {
        self.list()
    }

    pub fn try_mask(&mut self) -> Option<&'a [u32]> {
        self.try_list()
    }

    pub fn mask(&mut self) -> &'a [u32] {
        self.list()
    }

    pub fn try_constant(&mut self) -> Option<&'a [u32]> {
        let n = crate::index(self.ty.const_words());
        if n == 0 {
            return None;
        }
        self.try_take_words(n)
    }

    /// A constant of the instruction's result type, its words little-endian.
    pub fn constant(&mut self) -> &'a [u32] {
        self.try_constant().unwrap_or_else(|| {
            self.at = self.words.len();
            &[]
        })
    }

    fn read_cases(&mut self, scrutinee: Value, check_values: bool) -> Option<Cases<'a>> {
        let ty = Ty(*self.tys.get(scrutinee.index())?);
        let width = crate::index(ty.const_words());
        if check_values && (width == 0 || !ty.is_int() || !ty.is_scalar()) {
            return None;
        }
        let left = self.try_word()?;
        let words = self.words.get(self.at..)?;
        let mut cursor = Cases { words, width, left };
        while cursor.left != 0 {
            let (_, target) = cursor.next()?;
            if check_values && target.args.iter().any(|v| v.index() >= self.tys.len()) {
                return None;
            }
        }
        let used = words.len() - cursor.words.len();
        Some(Cases { words: self.try_take_words(used)?, width, left })
    }

    /// Check all declared cases and argument IDs before returning an iterator.
    pub fn try_cases(&mut self, scrutinee: Value) -> Option<Cases<'a>> {
        self.read_cases(scrutinee, true)
    }

    /// A `switch`'s cases, of the scrutinee `scrutinee` (its first operand).
    pub fn cases(&mut self, scrutinee: Value) -> Cases<'a> {
        self.read_cases(scrutinee, false).unwrap_or_else(|| {
            self.at = self.words.len();
            Cases { words: &[], width: 0, left: 0 }
        })
    }
}

/// One word of an operand, as [`walk`] hands it on: what it names and the word.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Word {
    /// A value (an operand, an argument).
    Value(u32),
    /// A block (a target, an edge, a label).
    Block(u32),
    /// A word of another field: an immediate, an enum, a row of a table, a mask's lane, a
    /// constant's or a case value's word.
    Of(Field, u32),
}

/// Walks the operands `fields` from `words`, checking each list and constant lies in
/// `words`, handing `visit` every word with what it is. Returns how many words they take,
/// or why they do not fit. `ty` is the instruction's result type and `tys` the function's
/// type column (a `switch`'s case width is its scrutinee's, the value before).
pub fn walk<E>(
    words: &[u32],
    fields: &[Field],
    ty: Ty,
    tys: &[u16],
    visit: &mut impl FnMut(Word) -> Result<(), E>,
) -> Result<usize, WalkError<E>> {
    let mut at = 0;
    let mut last_value = None;
    let take = |at: &mut usize| -> Result<u32, WalkError<E>> {
        let word = *words.get(*at).ok_or(WalkError::Short)?;
        *at += 1;
        Ok(word)
    };
    for &field in fields {
        match field {
            Field::Value => {
                let word = take(&mut at)?;
                last_value = Some(word);
                visit(Word::Value(word)).map_err(WalkError::Visit)?;
            }
            Field::Block => {
                let word = take(&mut at)?;
                visit(Word::Block(word)).map_err(WalkError::Visit)?;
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
                let word = take(&mut at)?;
                visit(Word::Of(field, word)).map_err(WalkError::Visit)?;
            }
            Field::Target => walk_target(words, &mut at, visit)?,
            Field::Values => walk_list(words, &mut at, visit, Word::Value)?,
            Field::Blocks => walk_list(words, &mut at, visit, Word::Block)?,
            Field::Mask => walk_list(words, &mut at, visit, |it| Word::Of(Field::Mask, it))?,
            Field::Const => {
                for _ in 0..ty.const_words() {
                    let word = take(&mut at)?;
                    visit(Word::Of(Field::Const, word)).map_err(WalkError::Visit)?;
                }
            }
            Field::Cases => {
                let scrutinee = last_value.ok_or(WalkError::NoScrutinee)?;
                let ty = Ty(*tys.get(crate::index(scrutinee)).ok_or(WalkError::NoScrutinee)?);
                let n = crate::index(take(&mut at)?);
                if n > words.len() - at {
                    return Err(WalkError::Short);
                }
                for _ in 0..n {
                    for _ in 0..ty.const_words() {
                        let word = take(&mut at)?;
                        visit(Word::Of(Field::Cases, word)).map_err(WalkError::Visit)?;
                    }
                    walk_target(words, &mut at, visit)?;
                }
            }
        }
    }
    Ok(at)
}

fn walk_list<E>(
    words: &[u32],
    at: &mut usize,
    visit: &mut impl FnMut(Word) -> Result<(), E>,
    make: impl Fn(u32) -> Word,
) -> Result<(), WalkError<E>> {
    let n = crate::index(*words.get(*at).ok_or(WalkError::Short)?);
    *at += 1;
    let list = words.get(*at..).and_then(|tail| tail.get(..n)).ok_or(WalkError::Short)?;
    for &word in list {
        visit(make(word)).map_err(WalkError::Visit)?;
    }
    *at += n;
    Ok(())
}

fn walk_target<E>(
    words: &[u32],
    at: &mut usize,
    visit: &mut impl FnMut(Word) -> Result<(), E>,
) -> Result<(), WalkError<E>> {
    let block = *words.get(*at).ok_or(WalkError::Short)?;
    *at += 1;
    visit(Word::Block(block)).map_err(WalkError::Visit)?;
    walk_list(words, at, visit, Word::Value)
}

/// Why [`walk`] stopped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WalkError<E> {
    /// The operands run past their words.
    Short,
    /// A `switch`'s cases with no value before them, or one past the type column.
    NoScrutinee,
    /// What the visitor refused.
    Visit(E),
}

/// Sink for [`rewrite_fields`]: appends an instruction's rewritten `extra` operands.
pub(crate) trait RewriteSink {
    type Error;

    fn put_value(&mut self, value: u32) -> Result<(), Self::Error>;
    fn put_block(&mut self, block: u32) -> Result<(), Self::Error>;
    fn put_slot(&mut self, slot: u32) -> Result<(), Self::Error>;

    /// One argument-bearing edge, including a switch default or case.
    fn put_target(&mut self, block: u32, args: &[u32]) -> Result<(), Self::Error> {
        self.put_block(block)?;
        self.push_word(encoded_count(args));
        for &arg in args {
            self.put_value(arg)?;
        }
        Ok(())
    }

    fn push_word(&mut self, word: u32);
    fn push_words(&mut self, words: &[u32]);
}

/// Appends the operands `fields` from `words` to `sink`, rewriting each value, block and slot.
/// The mirror of [`walk`] (which hands no list's count), on a verified function.
pub(crate) fn rewrite_fields<S: RewriteSink>(
    words: &[u32],
    fields: &[Field],
    ty: Ty,
    tys: &[u16],
    sink: &mut S,
) -> Result<(), S::Error> {
    let mut input = Operands::from_words(words, tys, ty);
    let mut scrutinee = Value(crate::func::NONE);
    for &field in fields {
        match field {
            Field::Value => {
                scrutinee = input.value();
                sink.put_value(scrutinee.0)?;
            }
            Field::Block => sink.put_block(input.word())?,
            Field::Slot => sink.put_slot(input.word())?,
            Field::Imm
            | Field::Offset
            | Field::IntCond
            | Field::FloatCond
            | Field::Rmw
            | Field::Ref
            | Field::Sig
            | Field::Intrinsic
            | Field::Asm => sink.push_word(input.word()),
            Field::Target => {
                let target = input.target();
                sink.put_target(target.block.0, target.args.0)?;
            }
            Field::Values => {
                let values = input.list();
                sink.push_word(encoded_count(values));
                for &value in values {
                    sink.put_value(value)?;
                }
            }
            Field::Blocks => {
                let blocks = input.blocks();
                sink.push_word(encoded_count(blocks));
                for &block in blocks {
                    sink.put_block(block)?;
                }
            }
            Field::Mask => {
                let mask = input.mask();
                sink.push_word(encoded_count(mask));
                sink.push_words(mask);
            }
            Field::Const => sink.push_words(input.constant()),
            Field::Cases => {
                let cases = input.cases(scrutinee);
                sink.push_word(cases.left);
                for (value, target) in cases {
                    sink.push_words(value);
                    sink.put_target(target.block.0, target.args.0)?;
                }
            }
        }
    }
    Ok(())
}

/// These lists are slices selected by a single u32 count in the input, so the
/// conversion is exact for every operand returned by the cursor.
fn encoded_count(list: &[u32]) -> u32 {
    u32::try_from(list.len()).unwrap_or(crate::func::NONE)
}

#[cfg(test)]
mod tests {
    use super::{INFOS, Layout, Op, is_pure_target_intrinsic};

    #[test]
    fn checked_operands_distinguish_empty_lists_from_truncation() {
        use super::{Operands, Ty, Value};
        let tys = [Ty::I32.0];
        let mut empty = Operands::from_words(&[0, 0, 0], &tys, Ty::NONE);
        assert_eq!(empty.try_target().map(|t| t.args.len()), Some(0));
        assert_eq!(empty.try_cases(Value(0)).map(|cases| cases.count()), Some(0));
        assert_eq!(empty.try_word(), None);
        let mut short = Operands::from_words(&[0, 1], &tys, Ty::NONE);
        assert!(short.try_target().is_none());
        let mut cases = Operands::from_words(&[2, 7, 0, 0, 8, 0, 1], &tys, Ty::NONE);
        assert!(cases.try_cases(Value(0)).is_none());
    }

    #[test]
    fn register_intrinsics_accept_only_known_overloads() {
        for table in [
            super::PURE_BLAZE_INTRINSICS,
            super::PURE_AARCH64_EXACT,
            super::PURE_X86_EXACT,
            super::PURE_X86_BMI,
            super::PURE_X86_AESNI,
            super::PURE_X86_SSE2_AVX2,
            super::PURE_LLVM_FP_STEMS,
            super::PURE_LLVM_FP_SUFFIXES,
            super::PURE_AARCH64_V8_V16_V4_V2_I,
            super::PURE_AARCH64_SHIFT_I,
            super::PURE_AARCH64_VEC_ALL,
            super::PURE_AARCH64_NARROW_V,
            super::PURE_AARCH64_MULH_V,
        ] {
            for pair in table.windows(2) {
                assert!(pair[0] < pair[1], "unsorted intrinsic table: {} >= {}", pair[0], pair[1]);
            }
        }
        for name in [
            "blaze.a64.crc32cx", "blaze.a64.sha256su1", "blaze.neon.tbl64", "blaze.neon.sdot",
            "blaze.neon.bf16.widen.hi", "llvm.aarch64.neon.pmull64", "llvm.aarch64.neon.tbl1.v16i8",
            "llvm.aarch64.neon.sqshrn.i32", "llvm.aarch64.crypto.aese", "llvm.aarch64.crypto.sha256h",
            "llvm.aarch64.crypto.bcaxu.v2i64", "llvm.x86.sse42.crc32.32.8", "llvm.x86.ssse3.pshuf.b.128",
            "llvm.x86.avx2.pshuf.b", "llvm.x86.aesni.aesenc.256", "llvm.x86.bmi.pext.64", "llvm.fabs.v4f32",
        ] {
            assert!(is_pure_target_intrinsic(name), "{name}");
        }
    }

    #[test]
    fn target_effects_and_unrecognized_spellings_stay_opaque() {
        for name in [
            "llvm.aarch64.neon.ld1.v16i8", "llvm.aarch64.neon.st1.v16i8", "llvm.x86.avx2.gather.d.d",
            "llvm.x86.avx512.scatter.dpi.512", "llvm.masked.load.v4i32.p0", "llvm.masked.store.v4i32.p0",
            "llvm.x86.sse2.maskmov.dqu", "llvm.atomic.load.add.i32", "llvm.aarch64.dmb", "llvm.aarch64.isb",
            "llvm.aarch64.dsb", "llvm.x86.sse2.mfence", "llvm.trap", "llvm.aarch64.brk", "llvm.x86.ud2",
            "llvm.prefetch.p0", "blaze.prefetch.r1", "llvm.x86.sse2.clflush", "llvm.x86.sse2.pause",
            "llvm.aarch64.hint", "llvm.aarch64.yield", "llvm.x86.cpuid", "llvm.x86.xgetbv", "llvm.read_register.i64",
            "llvm.x86.rdrand.64", "llvm.x86.rdseed.32", "llvm.x86.rdtsc", "llvm.aarch64.cntvct",
            "blaze.sme2.gemm_f32", "blaze.va_start", "llvm.nearbyint.f32", "llvm.rint.v4f32",
            "llvm.aarch64.neon.tbl1.v4i16", "llvm.aarch64.crypto.eor3u.v1i64", "llvm.x86.aesni.aesenc.load",
            "llvm.x86.avx2.unknown", "blaze.a64.crc32cx.extra", "unknown", "",
        ] {
            assert!(!is_pure_target_intrinsic(name), "{name}");
        }
    }

    #[test]
    fn every_op_is_named_once_and_found_by_its_name() {
        for (byte, &op) in Op::ALL.iter().enumerate() {
            assert_eq!(usize::from(op.to_byte()), byte);
            assert_eq!(Op::from_name(op.name()), Some(op), "{}", op.name());
            assert!(!op.name().contains('.'), "{} has a dot, which the text form splits flags at", op.name());
        }
        assert!(Op::COUNT <= usize::from(u8::MAX));
    }

    #[test]
    fn data_layouts_are_one_word() {
        for info in INFOS {
            if let Layout::Data(_) = info.layout {
                assert_eq!(info.layout.fields().len(), 1, "{}", info.name);
            }
        }
    }
}
