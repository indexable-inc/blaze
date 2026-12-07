//! Rung 1 AIR: typed columns, an allocation-preserving stage transition, and a
//! check-once interpreter. Unsupported source constructs are explicit errors.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;
use core::marker::PhantomData;

mod compile;
mod record;
mod verify;

pub use compile::compile;
pub use record::AirRecordError;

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
            Self::Nop => 0,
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
            | Self::Write => 2,
            Self::Branch => 3,
            _ => 1,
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
#[derive(Debug)]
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
    stage: PhantomData<S>,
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

impl AirFunc<StageA> {
    pub fn new(params: Vec<Ty>, return_ty: Ty) -> Self {
        Self {
            ops: Vec::new(),
            flags: Vec::new(),
            tys: Vec::new(),
            data: Vec::new(),
            extra: Vec::new(),
            attrs: Vec::new(),
            locs: Vec::new(),
            block_starts: vec![0],
            block_kinds: vec![0],
            places: Vec::new(),
            params,
            return_ty,
            stage: PhantomData,
        }
    }

    /// Appends one typed instruction; `verify` checks its operand shape.
    pub fn push(&mut self, op: Op, ty: Ty, operands: &[u32]) -> u32 {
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
    pub fn lower(mut self) -> Result<AirFunc<StageB>, Error> {
        verify::structure(&self, true)?;
        verify::ownership(&self)?;
        for op in &mut self.ops {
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
        }
        Ok(AirFunc {
            ops: self.ops,
            flags: self.flags,
            tys: self.tys,
            data: self.data,
            extra: self.extra,
            attrs: self.attrs,
            locs: self.locs,
            block_starts: self.block_starts,
            block_kinds: self.block_kinds,
            places: self.places,
            params: self.params,
            return_ty: self.return_ty,
            stage: PhantomData,
        })
    }
}

impl AirFunc<StageB> {
    pub fn verify(&self) -> Result<VerifiedAir<'_, StageB>, Error> {
        verify::structure(self, false)?;
        verify::ownership(self)?;
        Ok(VerifiedAir { func: self })
    }
}

/// Private construction and a shared borrow make verification non-forgeable
/// and prevent a caller from changing the columns while using this proof.
pub struct VerifiedAir<'a, S> {
    func: &'a AirFunc<S>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub value: i64,
    pub drops: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidItem(usize),
    Unsupported { token: usize, feature: alloc::string::String },
    Syntax { token: usize, expected: &'static str },
    UnknownName { token: usize, name: alloc::string::String },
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
    StepLimit,
    MissingReturn,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl core::error::Error for Error {}

impl VerifiedAir<'_, StageB> {
    pub fn evaluate(&self, args: &[i64]) -> Result<Outcome, Error> {
        let f = self.func;
        if args.len() != f.params.len() {
            return Err(Error::Arguments { expected: f.params.len(), actual: args.len() });
        }
        if f.params.iter().zip(args).any(|(ty, value)| *ty == Ty::Bool && !matches!(*value, 0 | 1))
        {
            return Err(Error::Type { inst: 0 });
        }
        let mut values = vec![0i64; f.ops.len()];
        let mut slots = vec![None; f.places.len()];
        let mut drops = Vec::new();
        let mut pc = 0usize;
        // Execution is bounded even for a valid infinite loop. This is a typed
        // interpreter budget, independent of host timing or global state.
        for _ in 0..1_000_000 {
            let op = f.ops[pc];
            let a = f.operands(pc);
            let mut next = pc + 1;
            let value = match op {
                Op::Const => Some((u64::from(a[0]) | (u64::from(a[1]) << 32)) as i64),
                Op::Param => Some(args[a[0] as usize]),
                op if op.binary() => {
                    let lhs = values[a[0] as usize];
                    let rhs = values[a[1] as usize];
                    let value = if f.tys[a[0] as usize] == Ty::U64 {
                        unsigned_binary(op, lhs as u64, rhs as u64).map(|bits| bits as i64)
                    } else {
                        binary(op, lhs, rhs)
                    };
                    Some(value.ok_or(Error::Arithmetic { inst: pc })?)
                }
                Op::Neg => Some(
                    values[a[0] as usize].checked_neg().ok_or(Error::Arithmetic { inst: pc })?,
                ),
                Op::Not => Some(if f.tys[pc] == Ty::Bool {
                    i64::from(values[a[0] as usize] == 0)
                } else {
                    !values[a[0] as usize]
                }),
                Op::Load => Some(
                    slots[a[0] as usize].ok_or(Error::Uninitialized { inst: pc, place: a[0] })?,
                ),
                Op::Take => Some(
                    slots[a[0] as usize]
                        .take()
                        .ok_or(Error::Uninitialized { inst: pc, place: a[0] })?,
                ),
                Op::Store => {
                    slots[a[0] as usize] = Some(values[a[1] as usize]);
                    None
                }
                Op::Address => Some(i64::from(a[0])),
                Op::Read => {
                    let place = values[a[0] as usize] as usize;
                    Some(slots.get(place).copied().flatten().ok_or(Error::Operand { inst: pc })?)
                }
                Op::Write => {
                    let place = values[a[0] as usize] as usize;
                    *slots.get_mut(place).ok_or(Error::Operand { inst: pc })? =
                        Some(values[a[1] as usize]);
                    None
                }
                Op::Live | Op::Dead => {
                    slots[a[0] as usize] = None;
                    None
                }
                Op::Drop => {
                    if slots[a[0] as usize].take().is_some() {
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
                    next = a[if values[a[0] as usize] != 0 { 1 } else { 2 }] as usize;
                    None
                }
                Op::Return => return Ok(Outcome { value: values[a[0] as usize], drops }),
                Op::Nop => None,
                _ => return Err(Error::Stage { inst: pc }),
            };
            if let Some(value) = value {
                values[pc] = value;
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
