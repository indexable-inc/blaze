//! Rung 1 AIR: typed columns, an allocation-preserving stage transition, and a
//! check-once interpreter. Unsupported source constructs are explicit errors.
#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![deny(unsafe_code)]

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};
use core::{fmt, marker::PhantomData};

#[path = "compile/mod.rs"]
mod compiler;
pub mod borrow;
#[cfg(feature = "c-import")]
pub mod c_to_air;
pub mod gpu;
pub mod interp;
pub mod lower_stage_b;
#[cfg(feature = "emit")]
pub mod native;
#[cfg(feature = "jit-runner")]
pub mod native_host;
pub mod no_panic;
pub mod opt;
pub mod osr_queue;
pub mod polyhedral;
pub mod progen;
pub mod rule_data;
mod record;
pub mod secret_ct;
mod sink;
#[cfg(feature = "emit")]
pub mod sink_bridge;
pub mod tier_policy;
pub mod transform;
pub mod tys;
pub mod verified_rules;
mod verifier;

pub use compiler::compile;
pub use record::AirRecordError;
pub use sink::{AirInstruction, AirLayout, AirToSink, SsaSink};
pub use tys::{LoweringHints, LoweringView, VerifiedLowering, verify_lowering, verify_lowering_in};

/// High-level ownership operations are legal in this stage.
#[derive(Debug)]
pub enum StageA {}
/// Only checked machine-level operations are legal in this stage.
#[derive(Debug)]
pub enum StageB {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Ty {
    Unit,
    I64,
    U64,
    Bool,
    SharedRef,
    MutRef,
    /// Arrays contain only i64 elements; the length is part of their type.
    Array(u32),
    Slice,
    MutSlice,
    RawConst,
    RawMut,
    /// File-local enum declaration identity.
    Enum(u32),
    /// Explicit capability parameter, identified by its declared type.
    Capability(u32),
    /// File-local identity of a single-field i64 struct.
    Newtype(u32),
    SharedNewtypeRef(u32),
    MutNewtypeRef(u32),
}

impl Ty {
    pub(crate) fn scalar(self) -> bool {
        matches!(self, Self::I64 | Self::U64 | Self::Bool)
    }

    pub(crate) fn capability(self) -> bool {
        matches!(self, Self::SharedRef | Self::MutRef | Self::Slice | Self::MutSlice | Self::RawConst | Self::RawMut
            | Self::SharedNewtypeRef(_) | Self::MutNewtypeRef(_))
    }

    pub(crate) fn exclusive(self) -> bool {
        matches!(self, Self::MutRef | Self::MutSlice | Self::RawMut | Self::MutNewtypeRef(_))
    }
}

macro_rules! opcodes {
    ($($op:ident $(= $value:literal)?,)*) => {
        /// Operands live in `extra`, addressed by the corresponding `data` entry.
        /// Branch destinations are instruction indices, never byte offsets.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(u8)]
        pub enum Op {
            $($op $(= $value)?,)*
        }

        impl Op {
            fn from_byte(byte: u8) -> Option<Self> {
                match byte {
                    $(code if code == Self::$op as u8 => Some(Self::$op),)*
                    _ => None,
                }
            }
        }
    };
}

opcodes! {
    Nop,
    Const,
    Param,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Neg,
    Not,
    Load,
    Store,
    Address,
    Read,
    Write,
    Jump,
    Branch,
    Return,
    Drop,
    Live,
    Dead,
    Take,
    ArrayEmpty,
    ArrayAppend,
    ArrayRepeat,
    Index,
    SetIndex,
    Slice,
    Len,
    RawAddress,
    RefToRaw,
    RawRead,
    RawWrite,
    UnsafeEnter,
    UnsafeExit,
    EnumStart,
    EnumAppend,
    Discriminant,
    Payload,
    CallArg,
    CapabilityValue,
    NewtypePack,
    NewtypeField,
    LoadPlace = 0x80,
    StorePlace,
    BorrowPlace,
    DropPlace,
    StorageLive,
    StorageDead,
    MovePlace,
}

impl Op {
    pub(crate) fn arity(self) -> usize {
        match self {
            Self::Nop | Self::ArrayEmpty | Self::UnsafeEnter | Self::UnsafeExit => 0,
            Self::Const => 2,
            Self::Add
            | Self::Sub
            | Self::Mul
            | Self::Div
            | Self::Rem
            | Self::Eq
            | Self::Ne
            | Self::Lt
            | Self::Le
            | Self::Gt
            | Self::Ge
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor
            | Self::Shl
            | Self::Shr
            | Self::Store
            | Self::StorePlace
            | Self::Write
            | Self::RawWrite
            | Self::ArrayAppend
            | Self::ArrayRepeat
            | Self::EnumAppend
            | Self::Payload
            | Self::Index => 2,
            Self::Branch | Self::SetIndex | Self::Slice | Self::CallArg => 3,
            Self::Param
            | Self::Neg
            | Self::Not
            | Self::Load
            | Self::Address
            | Self::Read
            | Self::Jump
            | Self::Return
            | Self::Drop
            | Self::Live
            | Self::Dead
            | Self::Take
            | Self::Len
            | Self::RawAddress
            | Self::RefToRaw
            | Self::RawRead
            | Self::EnumStart
            | Self::Discriminant
            | Self::CapabilityValue
            | Self::NewtypePack
            | Self::NewtypeField
            | Self::LoadPlace
            | Self::BorrowPlace
            | Self::DropPlace
            | Self::StorageLive
            | Self::StorageDead
            | Self::MovePlace => 1,
        }
    }

    pub(crate) fn terminator(self) -> bool {
        matches!(self, Self::Jump | Self::Branch | Self::Return)
    }

    pub(crate) fn binary(self) -> bool {
        matches!(
            self,
            Self::Add
                | Self::Sub
                | Self::Mul
                | Self::Div
                | Self::Rem
                | Self::Eq
                | Self::Ne
                | Self::Lt
                | Self::Le
                | Self::Gt
                | Self::Ge
                | Self::BitAnd
                | Self::BitOr
                | Self::BitXor
                | Self::Shl
                | Self::Shr
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub ty: Ty,
    pub mutable: bool,
    /// Droppable ownership token; emitted into `Outcome::drops` on destruction.
    pub drop_id: Option<u32>,
}

/// Every public column is checked before a proof can be constructed. Keeping
/// columns inspectable also permits corruption tests without an unsafe decoder.
pub struct AirFunc<S> {
    pub ops: Vec<Op>,
    pub flags: Vec<u8>,
    pub tys: Vec<Ty>,
    pub data: Vec<u32>,
    pub extra: Vec<u32>,
    pub attrs: Vec<u32>,
    pub locs: Vec<u32>,
    pub block_starts: Vec<u32>,
    pub block_kinds: Vec<u8>,
    pub places: Vec<Place>,
    pub params: Vec<Ty>,
    pub return_ty: Ty,
    pub metadata: blaze_zir::ItemMetadata,
    pub lir: tys::AirLirMeta,
    stage: PhantomData<S>,
}

impl<S> fmt::Debug for AirFunc<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AirFunc")
            .field("params", &self.params.as_slice())
            .field("return_ty", &self.return_ty)
            .field("ops", &self.ops.as_slice())
            .field("places", &self.places.as_slice())
            .finish_non_exhaustive()
    }
}

impl<S> AirFunc<S> {
    /// Each column's address and capacity, retained exactly by `lower`.
    pub fn buffer_identity(&self) -> [(*const (), usize); 11] {
        fn allocation<T>(column: &Vec<T>) -> (*const (), usize) {
            (column.as_ptr().cast(), column.capacity())
        }

        [
            allocation(&self.ops),
            allocation(&self.flags),
            allocation(&self.tys),
            allocation(&self.data),
            allocation(&self.extra),
            allocation(&self.attrs),
            allocation(&self.locs),
            allocation(&self.block_starts),
            allocation(&self.block_kinds),
            allocation(&self.places),
            allocation(&self.params),
        ]
    }

    pub(crate) fn operands(&self, inst: usize) -> &[u32] {
        let start = self.data[inst] as usize;
        &self.extra[start..start + self.ops[inst].arity()]
    }
}

impl<S> DropWith<Alloc<'_>> for AirFunc<S> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.ops.drop_with(alloc);
        self.flags.drop_with(alloc);
        self.tys.drop_with(alloc);
        self.data.drop_with(alloc);
        self.extra.drop_with(alloc);
        self.attrs.drop_with(alloc);
        self.locs.drop_with(alloc);
        self.block_starts.drop_with(alloc);
        self.block_kinds.drop_with(alloc);
        self.places.drop_with(alloc);
        self.params.drop_with(alloc);
        self.lir.drop_with(alloc);
    }
}

impl AirFunc<StageA> {
    pub fn new(params: &[Ty], return_ty: Ty) -> Self using alloc: Alloc<'_> {
        Self {
            ops: Vec::new(),
            flags: Vec::new(),
            tys: Vec::new(),
            data: Vec::new(),
            extra: Vec::new(),
            attrs: Vec::new(),
            locs: Vec::new(),
            block_starts: Vec::from_slice(&[0]),
            block_kinds: Vec::from_slice(&[0]),
            places: Vec::new(),
            params: Vec::from_slice(params),
            return_ty,
            metadata: blaze_zir::ItemMetadata::default(),
            lir: tys::AirLirMeta::default(),
            stage: PhantomData,
        }
    }

    /// Appends one typed instruction; `verify` checks its operand shape.
    pub fn push(&mut self, op: Op, ty: Ty, operands: &[u32]) -> u32 using alloc: Alloc<'_> {
        let inst = self.ops.len() as u32;
        self.ops.push(op);
        self.tys.push(ty);
        self.flags.push(0);
        self.data.push(self.extra.len() as u32);
        self.extra.extend_from_slice(operands);
        self.attrs.push(0);
        self.locs.push(0);
        inst
    }

    /// Checks ownership before rewriting high-level operations in the same
    /// columns. No instruction is inserted, removed, or copied during lowering.
    pub fn lower(self) -> Result<AirFunc<StageB>, Error> using alloc: Alloc<'_> {
        let mut func = LinearGuard::new(self, |func: Self| func.drop_with(alloc));
        verifier::structure(&func, true)?;
        verifier::ownership(&func)?;
        for (inst, op) in func.ops.iter_mut().enumerate() {
            *op = match *op {
                Op::LoadPlace => Op::Load,
                Op::MovePlace => Op::Take,
                Op::StorePlace => Op::Store,
                Op::BorrowPlace => Op::Address,
                Op::DropPlace => Op::Drop,
                Op::StorageLive => Op::Live,
                Op::StorageDead => Op::Dead,
                other => other,
            };
            if (*op as u8) >= 0x80 {
                return Err(Error::Stage { inst });
            }
        }
        let func = LinearGuard::dismiss(func);
        Ok(AirFunc {
            ops: func.ops,
            flags: func.flags,
            tys: func.tys,
            data: func.data,
            extra: func.extra,
            attrs: func.attrs,
            locs: func.locs,
            block_starts: func.block_starts,
            block_kinds: func.block_kinds,
            places: func.places,
            params: func.params,
            return_ty: func.return_ty,
            metadata: func.metadata,
            lir: func.lir,
            stage: PhantomData,
        })
    }
}

impl AirFunc<StageB> {
    pub fn verify(&self) -> Result<VerifiedAir<'_, StageB>, Error> using alloc: Alloc<'_> {
        verifier::structure(self, false)?;
        verifier::ownership(self)?;
        Ok(VerifiedAir { func: self })
    }
}

/// Private construction and a shared borrow make verification non-forgeable
/// and prevent a caller from changing the columns while using this proof.
pub struct VerifiedAir<'a, S> {
    func: &'a AirFunc<S>,
}

#[derive(PartialEq, Eq)]
pub struct Outcome {
    pub value: i64,
    pub drops: Vec<u32>,
}

impl fmt::Debug for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Outcome")
            .field("value", &self.value)
            .field("drops", &self.drops.as_slice())
            .finish()
    }
}

impl DropWith<Alloc<'_>> for Outcome {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.drops.drop_with(alloc);
    }
}

#[derive(PartialEq, Eq)]
pub enum Error {
    InvalidItem(usize),
    Unsupported { token: usize, feature: String },
    Syntax { token: usize, expected: &'static str },
    UnknownName { token: usize, name: String },
    DuplicateName { token: usize },
    Type { inst: usize },
    Columns,
    Operand { inst: usize },
    Block { inst: usize },
    Dominance { inst: usize, value: u32 },
    Stage { inst: usize },
    Uninitialized { inst: usize, place: u32 },
    Immutable { inst: usize, place: u32 },
    BorrowConflict { inst: usize, place: u32 },
    EscapingReference { inst: usize },
    Arguments { expected: usize, actual: usize },
    Arithmetic { inst: usize },
    Bounds { inst: usize },
    Unsafe { inst: usize },
    StepLimit,
    MissingReturn,
}

impl fmt::Debug for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        macro_rules! fields {
            ($variant:ident, $($field:ident),+) => {
                f.debug_struct(stringify!($variant))$(.field(stringify!($field), $field))+.finish()
            };
        }
        match self {
            Self::InvalidItem(item) => f.debug_tuple("InvalidItem").field(item).finish(),
            Self::Unsupported { token, feature } => f
                .debug_struct("Unsupported")
                .field("token", token)
                .field("feature", &feature.as_str())
                .finish(),
            Self::UnknownName { token, name } => f
                .debug_struct("UnknownName")
                .field("token", token)
                .field("name", &name.as_str())
                .finish(),
            Self::Syntax { token, expected } => fields!(Syntax, token, expected),
            Self::DuplicateName { token } => fields!(DuplicateName, token),
            Self::Type { inst } => fields!(Type, inst),
            Self::Columns => f.write_str("Columns"),
            Self::Operand { inst } => fields!(Operand, inst),
            Self::Block { inst } => fields!(Block, inst),
            Self::Dominance { inst, value } => fields!(Dominance, inst, value),
            Self::Stage { inst } => fields!(Stage, inst),
            Self::Uninitialized { inst, place } => fields!(Uninitialized, inst, place),
            Self::Immutable { inst, place } => fields!(Immutable, inst, place),
            Self::BorrowConflict { inst, place } => fields!(BorrowConflict, inst, place),
            Self::EscapingReference { inst } => fields!(EscapingReference, inst),
            Self::Arguments { expected, actual } => fields!(Arguments, expected, actual),
            Self::Arithmetic { inst } => fields!(Arithmetic, inst),
            Self::Bounds { inst } => fields!(Bounds, inst),
            Self::Unsafe { inst } => fields!(Unsafe, inst),
            Self::StepLimit => f.write_str("StepLimit"),
            Self::MissingReturn => f.write_str("MissingReturn"),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl core::error::Error for Error {}

impl DropWith<Alloc<'_>> for Error {
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::Unsupported { feature: text, .. } | Self::UnknownName { name: text, .. } => {
                text.drop_with(alloc);
            }
            _ => {}
        }
    }
}

impl Error {
    /// Convert an owned diagnostic while retaining its text for the formatter.
    pub fn describe<T>(self, alloc: Alloc<'_>, f: impl FnOnce(&Self) -> T) -> T {
        let error = LinearGuard::new(self, |error: Self| error.drop_with(alloc));
        f(&error)
    }
}

/// Local capabilities are interpreter data, never encoded host addresses.
/// Cloning an array copies its elements; cloning a capability retains its place.
enum Value {
    Scalar(i64),
    Array(Vec<i64>),
    Enum { tag: u32, fields: Vec<(Ty, i64)> },
    Local { place: usize, generation: u64, range: Option<(usize, usize)> },
}

impl Value {
    fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        match self {
            Self::Scalar(value) => Self::Scalar(*value),
            Self::Array(array) => Self::Array(array.clone_in()),
            Self::Enum { tag, fields } => Self::Enum { tag: *tag, fields: fields.clone_in() },
            Self::Local { place, generation, range } => Self::Local {
                place: *place,
                generation: *generation,
                range: *range,
            },
        }
    }

    fn scalar(&self, inst: usize) -> Result<i64, Error> {
        match self {
            Self::Scalar(value) => Ok(*value),
            Self::Array(_) | Self::Enum { .. } | Self::Local { .. } => Err(Error::Type { inst }),
        }
    }

    fn local(&self, slots: &[Option<Value>], generations: &[u64], inst: usize)
        -> Result<(usize, Option<(usize, usize)>), Error>
    {
        match self {
            Self::Local { place, generation, range }
                if generations.get(*place) == Some(generation)
                    && slots.get(*place).is_some_and(Option::is_some) => Ok((*place, *range)),
            Self::Local { .. } | Self::Scalar(_) | Self::Array(_) | Self::Enum { .. } => {
                Err(Error::Operand { inst })
            }
        }
    }
}

impl DropWith<Alloc<'_>> for Value {
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::Array(array) => array.drop_with(alloc),
            Self::Enum { fields, .. } => fields.drop_with(alloc),
            Self::Scalar(_) | Self::Local { .. } => {}
        }
    }
}

fn clear_slot(slot: &mut Option<Value>, alloc: Alloc<'_>) {
    if let Some(value) = blaze_own::take_option(slot) {
        value.drop_with(alloc);
    }
}

fn store_slot(slot: &mut Option<Value>, #[blaze::consumes] value: Value, alloc: Alloc<'_>) {
    if let Some(old) = blaze_own::replace_linear(slot, Some(value)) {
        old.drop_with(alloc);
    }
}

fn indexed_place(slots: &[Option<Value>], generations: &[u64], place: usize, index: usize, inst: usize)
    -> Result<(usize, usize), Error>
{
    let value = slots.get(place).and_then(Option::as_ref).ok_or_else(|| Error::Operand { inst })?;
    let (base, offset, len) = match value {
        Value::Array(values) => (place, 0, values.len()),
        Value::Local { .. } => {
            let (base, range) = value.local(slots, generations, inst)?;
            let (start, end) = range.ok_or_else(|| Error::Type { inst })?;
            match slots[base].as_ref() {
                Some(Value::Array(values)) if start <= end && end <= values.len() =>
                    (base, start, end - start),
                Some(Value::Array(_) | Value::Scalar(_) | Value::Enum { .. } | Value::Local { .. }) | None => {
                    return Err(Error::Operand { inst });
                }
            }
        }
        Value::Scalar(_) | Value::Enum { .. } => return Err(Error::Type { inst }),
    };
    if index >= len {
        return Err(Error::Bounds { inst });
    }
    Ok((base, offset + index))
}

impl VerifiedAir<'_, StageB> {
    pub fn evaluate(&self, args: &[i64]) -> Result<Outcome, Error> using alloc: Alloc<'_> {
        self.evaluate_tagged(args).map(|(outcome, _)| outcome)
    }

    /// Reports the discriminant of an enum return alongside its first scalar
    /// payload (zero for a unit variant) and the usual drop trace.
    pub fn evaluate_tagged(&self, args: &[i64]) -> Result<(Outcome, Option<u32>), Error>
    using alloc: Alloc<'_> {
        let f = self.func;
        if args.len() != f.params.len() {
            return Err(Error::Arguments { expected: f.params.len(), actual: args.len() });
        }
        if f.params.iter().zip(args).any(|(ty, value)| *ty == Ty::Bool && !matches!(*value, 0 | 1))
        {
            return Err(Error::Type { inst: 0 });
        }
        let mut values = Vec::with_capacity(f.ops.len());
        for _ in 0..f.ops.len() {
            values.push(Value::Scalar(0));
        }
        let mut values = LinearGuard::new(values, |values: Vec<Value>| {
            values.drop_with_alloc_elems(alloc);
        });
        let mut slots = Vec::with_capacity(f.places.len());
        for _ in 0..f.places.len() {
            slots.push(None);
        }
        let mut slots = LinearGuard::new(slots, |mut slots: Vec<Option<Value>>| {
            for slot in slots.as_mut_slice() {
                clear_slot(slot, alloc);
            }
            slots.drop_with(alloc);
        });
        let mut generations = LinearGuard::new(Vec::from_elem(0u64, f.places.len()), |v: Vec<u64>| {
            v.drop_with(alloc);
        });
        let mut drops = LinearGuard::new(Vec::new(), |v: Vec<u32>| v.drop_with(alloc));
        let mut pc = 0usize;
        // Execution is bounded even for a valid infinite loop. This is a typed
        // interpreter budget, independent of host timing or global state.
        for _ in 0..1_000_000 {
            let op = f.ops[pc];
            let a = f.operands(pc);
            let mut next = pc + 1;
            let value = match op {
                Op::Const => Some(Value::Scalar((u64::from(a[0]) | (u64::from(a[1]) << 32)) as i64)),
                Op::Param => Some(Value::Scalar(args[a[0] as usize])),
                Op::EnumStart => Some(Value::Enum { tag: a[0], fields: Vec::new() }),
                Op::EnumAppend => {
                    let Value::Enum { tag, fields } = &values[a[0] as usize] else {
                        return Err(Error::Type { inst: pc });
                    };
                    let field = a[1] as usize;
                    let scalar = values[field].scalar(pc)?;
                    let mut fields = fields.clone_in();
                    fields.push((f.tys[field], scalar));
                    Some(Value::Enum { tag: *tag, fields })
                }
                Op::Discriminant => {
                    let Value::Enum { tag, .. } = &values[a[0] as usize] else {
                        return Err(Error::Type { inst: pc });
                    };
                    Some(Value::Scalar(i64::from(*tag)))
                }
                Op::Payload => {
                    let Value::Enum { fields, .. } = &values[a[0] as usize] else {
                        return Err(Error::Type { inst: pc });
                    };
                    let &(ty, value) = fields.get(a[1] as usize).ok_or_else(|| Error::Bounds { inst: pc })?;
                    if ty != f.tys[pc] { return Err(Error::Type { inst: pc }); }
                    Some(Value::Scalar(value))
                }
                Op::CallArg => Some(values[a[2] as usize].clone_in()),
                Op::CapabilityValue | Op::NewtypePack | Op::NewtypeField =>
                    Some(Value::Scalar(values[a[0] as usize].scalar(pc)?)),
                Op::Add
                | Op::Sub
                | Op::Mul
                | Op::Div
                | Op::Rem
                | Op::Eq
                | Op::Ne
                | Op::Lt
                | Op::Le
                | Op::Gt
                | Op::Ge
                | Op::BitAnd
                | Op::BitOr
                | Op::BitXor
                | Op::Shl
                | Op::Shr => {
                    let lhs = values[a[0] as usize].scalar(pc)?;
                    let rhs = values[a[1] as usize].scalar(pc)?;
                    let value = if f.tys[a[0] as usize] == Ty::U64 {
                        unsigned_binary(op, lhs as u64, rhs as u64).map(|bits| bits as i64)
                    } else {
                        binary(op, lhs, rhs)
                    };
                    Some(Value::Scalar(value.ok_or_else(|| Error::Arithmetic { inst: pc })?))
                }
                Op::Neg => Some(Value::Scalar(
                    values[a[0] as usize].scalar(pc)?.checked_neg().ok_or_else(|| Error::Arithmetic { inst: pc })?,
                )),
                Op::Not => Some(Value::Scalar(if f.tys[pc] == Ty::Bool {
                    i64::from(values[a[0] as usize].scalar(pc)? == 0)
                } else {
                    !values[a[0] as usize].scalar(pc)?
                })),
                Op::Load => Some(
                    slots[a[0] as usize].as_ref()
                        .ok_or_else(|| Error::Uninitialized { inst: pc, place: a[0] })?.clone_in(),
                ),
                Op::Take => {
                    generations[a[0] as usize] += 1;
                    let Some(value) = blaze_own::take_option(&mut slots[a[0] as usize]) else {
                        return Err(Error::Uninitialized { inst: pc, place: a[0] });
                    };
                    Some(value)
                }
                Op::Store => {
                    let value = values[a[1] as usize].clone_in();
                    store_slot(&mut slots[a[0] as usize], value, alloc);
                    None
                }
                Op::Address | Op::RawAddress => Some(Value::Local {
                    place: a[0] as usize, generation: generations[a[0] as usize], range: None,
                }),
                Op::RefToRaw => Some(values[a[0] as usize].clone_in()),
                Op::Read | Op::RawRead => {
                    let (place, range) = values[a[0] as usize].local(&slots, &generations, pc)?;
                    if range.is_some() { return Err(Error::Type { inst: pc }); }
                    Some(Value::Scalar(slots[place].as_ref().ok_or_else(|| Error::Operand { inst: pc })?.scalar(pc)?))
                }
                Op::Write | Op::RawWrite => {
                    let (place, range) = values[a[0] as usize].local(&slots, &generations, pc)?;
                    if range.is_some() { return Err(Error::Type { inst: pc }); }
                    let value = values[a[1] as usize].scalar(pc)?;
                    store_slot(&mut slots[place], Value::Scalar(value), alloc);
                    None
                }
                Op::ArrayEmpty => Some(Value::Array(Vec::new())),
                Op::ArrayAppend => {
                    let Value::Array(array) = &values[a[0] as usize] else {
                        return Err(Error::Type { inst: pc });
                    };
                    let value = values[a[1] as usize].scalar(pc)?;
                    let mut array = array.clone_in();
                    array.push(value);
                    Some(Value::Array(array))
                }
                Op::ArrayRepeat => {
                    let value = values[a[0] as usize].scalar(pc)?;
                    let mut array = Vec::try_with_capacity(a[1] as usize)
                        .map_err(|_| Error::Bounds { inst: pc })?;
                    array.resize(a[1] as usize, value);
                    Some(Value::Array(array))
                }
                Op::Index | Op::SetIndex => {
                    let index = usize::try_from(values[a[1] as usize].scalar(pc)?)
                        .map_err(|_| Error::Bounds { inst: pc })?;
                    let (base, index) = indexed_place(&slots, &generations, a[0] as usize, index, pc)?;
                    if op == Op::Index {
                        let Some(Value::Array(array)) = &slots[base] else { return Err(Error::Type { inst: pc }); };
                        Some(Value::Scalar(array[index]))
                    } else {
                        let value = values[a[2] as usize].scalar(pc)?;
                        let Some(Value::Array(array)) = &mut slots[base] else { return Err(Error::Type { inst: pc }); };
                        array[index] = value;
                        None
                    }
                }
                Op::Slice => {
                    let start = usize::try_from(values[a[1] as usize].scalar(pc)?)
                        .map_err(|_| Error::Bounds { inst: pc })?;
                    let end = usize::try_from(values[a[2] as usize].scalar(pc)?)
                        .map_err(|_| Error::Bounds { inst: pc })?;
                    let Some(Value::Array(array)) = &slots[a[0] as usize] else { return Err(Error::Type { inst: pc }); };
                    if start > end || end > array.len() { return Err(Error::Bounds { inst: pc }); }
                    Some(Value::Local { place: a[0] as usize, generation: generations[a[0] as usize], range: Some((start, end)) })
                }
                Op::Len => {
                    let value = slots[a[0] as usize].as_ref().ok_or_else(|| Error::Operand { inst: pc })?;
                    let len = match value {
                        Value::Array(array) => array.len(),
                        Value::Local { .. } => {
                            let (_, range) = value.local(&slots, &generations, pc)?;
                            let (start, end) = range.ok_or_else(|| Error::Type { inst: pc })?;
                            end - start
                        }
                        Value::Scalar(_) | Value::Enum { .. } => return Err(Error::Type { inst: pc }),
                    };
                    Some(Value::Scalar(len as i64))
                }
                Op::UnsafeEnter | Op::UnsafeExit => {
                    None
                }
                Op::Live | Op::Dead => {
                    generations[a[0] as usize] += 1;
                    clear_slot(&mut slots[a[0] as usize], alloc);
                    None
                }
                Op::Drop => {
                    generations[a[0] as usize] += 1;
                    if let Some(value) = blaze_own::take_option(&mut slots[a[0] as usize]) {
                        value.drop_with(alloc);
                        if let Some(id) = f.places[a[0] as usize].drop_id {
                            drops.push(id);
                        }
                    }
                    None
                }
                Op::Jump => {
                    next = a[0] as usize;
                    None
                }
                Op::Branch => {
                    next = a[if values[a[0] as usize].scalar(pc)? != 0 { 1 } else { 2 }] as usize;
                    None
                }
                Op::Return => {
                    let (value, tag) = match &values[a[0] as usize] {
                        Value::Enum { tag, fields } =>
                            (fields.first().map_or(0, |&(_, value)| value), Some(*tag)),
                        value => (value.scalar(pc)?, None),
                    };
                    return Ok((Outcome { value, drops: LinearGuard::dismiss(drops) }, tag));
                }
                Op::Nop => None,
                Op::LoadPlace
                | Op::StorePlace
                | Op::BorrowPlace
                | Op::DropPlace
                | Op::StorageLive
                | Op::StorageDead
                | Op::MovePlace => return Err(Error::Stage { inst: pc }),
            };
            if let Some(value) = value {
                blaze_own::replace_linear(&mut values[pc], value).drop_with(alloc);
            }
            pc = next;
        }
        Err(Error::StepLimit)
    }
}

fn binary(op: Op, a: i64, b: i64) -> Option<i64> {
    match op {
        Op::Add => a.checked_add(b),
        Op::Sub => a.checked_sub(b),
        Op::Mul => a.checked_mul(b),
        Op::Div => a.checked_div(b),
        Op::Rem => a.checked_rem(b),
        Op::Eq => Some(i64::from(a == b)),
        Op::Ne => Some(i64::from(a != b)),
        Op::Lt => Some(i64::from(a < b)),
        Op::Le => Some(i64::from(a <= b)),
        Op::Gt => Some(i64::from(a > b)),
        Op::Ge => Some(i64::from(a >= b)),
        Op::BitAnd => Some(a & b),
        Op::BitOr => Some(a | b),
        Op::BitXor => Some(a ^ b),
        Op::Shl => u32::try_from(b).ok().filter(|n| *n < 64).map(|n| a.wrapping_shl(n)),
        Op::Shr => u32::try_from(b).ok().filter(|n| *n < 64).map(|n| a >> n),
        _ => None,
    }
}

fn unsigned_binary(op: Op, a: u64, b: u64) -> Option<u64> {
    match op {
        Op::Add => a.checked_add(b),
        Op::Sub => a.checked_sub(b),
        Op::Mul => a.checked_mul(b),
        Op::Div => a.checked_div(b),
        Op::Rem => a.checked_rem(b),
        Op::Lt => Some(u64::from(a < b)),
        Op::Le => Some(u64::from(a <= b)),
        Op::Gt => Some(u64::from(a > b)),
        Op::Ge => Some(u64::from(a >= b)),
        Op::Shr => u32::try_from(b).ok().and_then(|shift| a.checked_shr(shift)),
        op => binary(op, a as i64, b as i64).map(|bits| bits as u64),
    }
}
