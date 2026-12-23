//! LIR's types: [`Ty`], a `u16`, machine types with a pointer distinct from its integer.
//!
//! - Integers `i1` (comparisons, `bool` as a value) to `i128`; the arbitrary widths of
//!   `#![blaze::arbitrary_ints]` stay in their storage integer, normalized by the builder.
//! - Floats `f16`, `f32`, `f64`, `f128`.
//! - `ptr` (generic) and address-spaced GPU pointers `ptr(global)`, `ptr(shared)`,
//!   `ptr(constant)`, `ptr(local)`, `ptr(param)` carrying provenance.
//! - Opaque GPU device resource handles `tex2d`, `sampler`, `tlas`.
//! - Fixed vectors `<n x T>`, `n` a power of two, at most 512 bits.
//! - Scalable vectors `<vscale x n x T>` (SVE), at most 512 bits per `vscale`.
//! - Compounds `{T, U, ..}`, a row of the function's `compounds` table: a register aggregate
//!   in a signature (rustc's `CastTarget` and `Uniform`, homogeneous or not, so the consumer
//!   assigns registers by the target's rule) and the result of an operation that makes several
//!   values (a call returning several, `uadd_overflow`, `cmpxchg`), read by [`Op::Project`].
//!
//! The encoding (zero growth — stays `u16`): bit 15 set is a compound, its row in the low 15
//! bits. Otherwise bits 0..4 are the [`Scalar`] (`0..=14`, 0 is [`Ty::NONE`]), bits 4..6 the form
//! (scalar, fixed vector, scalable vector), bits 6..10 the log2 of the lane count, bits 10..13
//! the [`AddrSpace`] (valid only when `elem() == Scalar::Ptr`; `0 = Generic` keeps
//! `Ty::PTR == Ty(11)` bit-identical for CPU!), and bits 13..15 are reserved (`0`).
//!
//! [`Op::Project`]: crate::Op::Project

use core::fmt;

/// A LIR type. See the module for its encoding.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct Ty(pub u16);

/// The element of a type: a scalar, an opaque GPU handle, or a vector's lane.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Scalar {
    None = 0,
    I1 = 1,
    I8 = 2,
    I16 = 3,
    I32 = 4,
    I64 = 5,
    I128 = 6,
    F16 = 7,
    F32 = 8,
    F64 = 9,
    F128 = 10,
    Ptr = 11,
    /// Opaque GPU 2D texture handle (`tex2d`).
    Tex2d = 12,
    /// Opaque GPU texture sampler handle (`sampler`).
    Sampler = 13,
    /// Opaque GPU ray-tracing top-level acceleration structure handle (`tlas`).
    Tlas = 14,
}

/// Memory address space packed into bits `10..13` of a pointer [`Ty`].
///
/// `Generic = 0` keeps `Ty::PTR == Ty(11)` bit-identical for every CPU target.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(u8)]
pub enum AddrSpace {
    /// Generic / flat CPU pointer (`0`, default: prints as `ptr`).
    #[default]
    Generic = 0,
    /// GPU device / storage buffer memory (`ptr(global)`).
    Global = 1,
    /// GPU workgroup / threadgroup shared memory (`ptr(shared)`).
    Shared = 2,
    /// GPU read-only constant / uniform memory (`ptr(constant)`).
    Constant = 3,
    /// GPU per-invocation private / thread-local stack memory (`ptr(local)`).
    Local = 4,
    /// GPU kernel parameter / push-constant memory (`ptr(param)`).
    Param = 5,
}

impl AddrSpace {
    pub(crate) const fn to_bits(self) -> u16 {
        match self {
            Self::Generic => 0,
            Self::Global => 1,
            Self::Shared => 2,
            Self::Constant => 3,
            Self::Local => 4,
            Self::Param => 5,
        }
    }

    pub const ALL: [AddrSpace; 6] = [
        AddrSpace::Generic,
        AddrSpace::Global,
        AddrSpace::Shared,
        AddrSpace::Constant,
        AddrSpace::Local,
        AddrSpace::Param,
    ];

    pub const fn from_bits(bits: u16) -> Option<AddrSpace> {
        match bits {
            0 => Some(AddrSpace::Generic),
            1 => Some(AddrSpace::Global),
            2 => Some(AddrSpace::Shared),
            3 => Some(AddrSpace::Constant),
            4 => Some(AddrSpace::Local),
            5 => Some(AddrSpace::Param),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            AddrSpace::Generic => "generic",
            AddrSpace::Global => "global",
            AddrSpace::Shared => "shared",
            AddrSpace::Constant => "constant",
            AddrSpace::Local => "local",
            AddrSpace::Param => "param",
        }
    }

    pub fn from_name(name: &str) -> Option<AddrSpace> {
        AddrSpace::ALL.into_iter().find(|it| it.name() == name)
    }
}

/// How a [`Ty`] is shaped.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Form {
    Scalar,
    Vector,
    Scalable,
    Compound,
}

const fn widen(bits: u16) -> u32 {
    let [a, b] = bits.to_le_bytes();
    u32::from_le_bytes([a, b, 0, 0])
}

const COMPOUND: u16 = 1 << 15;
const ELEM_MASK: u16 = 0xf;
const FORM_SHIFT: u16 = 4;
const FORM_MASK: u16 = 0x3;
const LANES_SHIFT: u16 = 6;
const LANES_MASK: u16 = 0xf;
const ADDR_SPACE_SHIFT: u16 = 10;
const ADDR_SPACE_MASK: u16 = 0x7;
const ADDR_SPACE_FIELD: u16 = ADDR_SPACE_MASK << ADDR_SPACE_SHIFT;
const RESERVED_MASK: u16 = 0x3 << 13;

const _: () = assert!(core::mem::size_of::<Ty>() == 2);
const _: () = assert!(Ty::PTR.0 == 11);
const _: () = assert!(Ty::ptr_in(AddrSpace::Generic).0 == Ty::PTR.0);
const _: () = assert!((ELEM_MASK | (FORM_MASK << FORM_SHIFT) | (LANES_MASK << LANES_SHIFT) | ADDR_SPACE_FIELD | RESERVED_MASK | COMPOUND) == u16::MAX);

/// The most bits a vector holds (per `vscale` for a scalable one): AVX-512's.
pub const VECTOR_BITS: u32 = 512;

/// Numeric lanes support literal bits. Pointers carry provenance and resource
/// handles are opaque, even when their storage width matches an integer.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum ScalarKind {
    None,
    Integer,
    Float,
    Pointer,
    Handle,
}

/// IEEE binary layout. The fraction excludes the implicit leading bit.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) struct FloatFormat {
    pub bits: u32,
    pub exp_bits: u32,
    pub frac_bits: u32,
}

impl Scalar {
    pub(crate) const fn to_bits(self) -> u16 {
        match self {
            Self::None => 0,
            Self::I1 => 1,
            Self::I8 => 2,
            Self::I16 => 3,
            Self::I32 => 4,
            Self::I64 => 5,
            Self::I128 => 6,
            Self::F16 => 7,
            Self::F32 => 8,
            Self::F64 => 9,
            Self::F128 => 10,
            Self::Ptr => 11,
            Self::Tex2d => 12,
            Self::Sampler => 13,
            Self::Tlas => 14,
        }
    }

    pub const ALL: [Scalar; 15] = [
        Scalar::None,
        Scalar::I1,
        Scalar::I8,
        Scalar::I16,
        Scalar::I32,
        Scalar::I64,
        Scalar::I128,
        Scalar::F16,
        Scalar::F32,
        Scalar::F64,
        Scalar::F128,
        Scalar::Ptr,
        Scalar::Tex2d,
        Scalar::Sampler,
        Scalar::Tlas,
    ];

    pub const fn from_bits(bits: u16) -> Option<Scalar> {
        match bits {
            0 => Some(Scalar::None),
            1 => Some(Scalar::I1),
            2 => Some(Scalar::I8),
            3 => Some(Scalar::I16),
            4 => Some(Scalar::I32),
            5 => Some(Scalar::I64),
            6 => Some(Scalar::I128),
            7 => Some(Scalar::F16),
            8 => Some(Scalar::F32),
            9 => Some(Scalar::F64),
            10 => Some(Scalar::F128),
            11 => Some(Scalar::Ptr),
            12 => Some(Scalar::Tex2d),
            13 => Some(Scalar::Sampler),
            14 => Some(Scalar::Tlas),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Scalar::None => "none",
            Scalar::I1 => "i1",
            Scalar::I8 => "i8",
            Scalar::I16 => "i16",
            Scalar::I32 => "i32",
            Scalar::I64 => "i64",
            Scalar::I128 => "i128",
            Scalar::F16 => "f16",
            Scalar::F32 => "f32",
            Scalar::F64 => "f64",
            Scalar::F128 => "f128",
            Scalar::Ptr => "ptr",
            Scalar::Tex2d => "tex2d",
            Scalar::Sampler => "sampler",
            Scalar::Tlas => "tlas",
        }
    }

    pub fn from_name(name: &str) -> Option<Scalar> {
        Scalar::ALL.into_iter().find(|it| it.name() == name)
    }

    /// Its width in bits, a pointer's or opaque GPU handle's being `ptr_bits`.
    pub const fn bits(self, ptr_bits: u32) -> u32 {
        match self {
            Scalar::None => 0,
            Scalar::I1 => 1,
            Scalar::I8 => 8,
            Scalar::I16 | Scalar::F16 => 16,
            Scalar::I32 | Scalar::F32 => 32,
            Scalar::I64 | Scalar::F64 => 64,
            Scalar::I128 | Scalar::F128 => 128,
            Scalar::Ptr | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => ptr_bits,
        }
    }

    pub(crate) const fn kind(self) -> ScalarKind {
        match self {
            Scalar::None => ScalarKind::None,
            Scalar::I1 | Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64 | Scalar::I128 => {
                ScalarKind::Integer
            }
            Scalar::F16 | Scalar::F32 | Scalar::F64 | Scalar::F128 => ScalarKind::Float,
            Scalar::Ptr => ScalarKind::Pointer,
            Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => ScalarKind::Handle,
        }
    }

    pub(crate) const fn float_format(self) -> Option<FloatFormat> {
        match self {
            Scalar::F16 => Some(FloatFormat { bits: 16, exp_bits: 5, frac_bits: 10 }),
            Scalar::F32 => Some(FloatFormat { bits: 32, exp_bits: 8, frac_bits: 23 }),
            Scalar::F64 => Some(FloatFormat { bits: 64, exp_bits: 11, frac_bits: 52 }),
            Scalar::F128 => Some(FloatFormat { bits: 128, exp_bits: 15, frac_bits: 112 }),
            Scalar::None | Scalar::I1 | Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64
            | Scalar::I128 | Scalar::Ptr | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => None,
        }
    }

    pub const fn is_int(self) -> bool {
        matches!(self.kind(), ScalarKind::Integer)
    }

    pub const fn is_float(self) -> bool {
        matches!(self.kind(), ScalarKind::Float)
    }

    /// Whether this scalar is an opaque GPU resource handle (`tex2d`, `sampler`, `tlas`).
    pub const fn is_handle(self) -> bool {
        matches!(self.kind(), ScalarKind::Handle)
    }
}

impl Ty {
    /// No type: the result of an instruction that makes no value.
    pub const NONE: Ty = Ty(0);
    pub const I1: Ty = Ty::scalar(Scalar::I1);
    pub const I8: Ty = Ty::scalar(Scalar::I8);
    pub const I16: Ty = Ty::scalar(Scalar::I16);
    pub const I32: Ty = Ty::scalar(Scalar::I32);
    pub const I64: Ty = Ty::scalar(Scalar::I64);
    pub const I128: Ty = Ty::scalar(Scalar::I128);
    pub const F16: Ty = Ty::scalar(Scalar::F16);
    pub const F32: Ty = Ty::scalar(Scalar::F32);
    pub const F64: Ty = Ty::scalar(Scalar::F64);
    pub const F128: Ty = Ty::scalar(Scalar::F128);
    pub const PTR: Ty = Ty::scalar(Scalar::Ptr);
    pub const TEX2D: Ty = Ty::scalar(Scalar::Tex2d);
    pub const SAMPLER: Ty = Ty::scalar(Scalar::Sampler);
    pub const TLAS: Ty = Ty::scalar(Scalar::Tlas);

    pub const fn scalar(scalar: Scalar) -> Ty {
        Ty(scalar.to_bits())
    }

    /// A scalar pointer in `space` (`Ty::ptr_in(AddrSpace::Generic) == Ty::PTR`).
    pub const fn ptr_in(space: AddrSpace) -> Ty {
        Ty(Scalar::Ptr.to_bits() | (space.to_bits() << ADDR_SPACE_SHIFT))
    }

    /// This pointer type (scalar, vector, or scalable vector of pointers) moved to `space`;
    /// `None` if `self` is not a pointer type.
    pub const fn with_addr_space(self, space: AddrSpace) -> Option<Ty> {
        if self.0 & COMPOUND != 0 || !matches!(self.elem(), Scalar::Ptr) {
            return None;
        }
        Some(Ty((self.0 & !ADDR_SPACE_FIELD) | (space.to_bits() << ADDR_SPACE_SHIFT)))
    }

    /// The address space of a pointer type (`AddrSpace::Generic` for generic pointers and
    /// non-pointer types).
    pub const fn addr_space(self) -> AddrSpace {
        if self.0 & COMPOUND != 0 || !matches!(self.elem(), Scalar::Ptr) {
            return AddrSpace::Generic;
        }
        match AddrSpace::from_bits((self.0 >> ADDR_SPACE_SHIFT) & ADDR_SPACE_MASK) {
            Some(space) => space,
            None => AddrSpace::Generic,
        }
    }

    /// The integer of `bits` bits, if LIR has one.
    pub const fn int(bits: u32) -> Option<Ty> {
        Some(match bits {
            1 => Ty::I1,
            8 => Ty::I8,
            16 => Ty::I16,
            32 => Ty::I32,
            64 => Ty::I64,
            128 => Ty::I128,
            _ => return None,
        })
    }

    /// `<lanes x elem>`: `None` unless `lanes` is a power of two and the vector at most
    /// [`VECTOR_BITS`] (a pointer lane counted as 64 bits, the widest). Opaque GPU handles
    /// cannot form vectors.
    pub const fn vector(elem: Scalar, lanes: u32) -> Option<Ty> {
        Ty::lanes_of(elem, lanes, 1)
    }

    /// `<vscale x lanes x elem>`, as [`Ty::vector`] per `vscale`.
    pub const fn scalable(elem: Scalar, lanes: u32) -> Option<Ty> {
        Ty::lanes_of(elem, lanes, 2)
    }

    const fn lanes_of(elem: Scalar, lanes: u32, form: u16) -> Option<Ty> {
        if matches!(elem, Scalar::None) || elem.is_handle() || !lanes.is_power_of_two() {
            return None;
        }
        let log2 = lanes.trailing_zeros();
        if log2 > widen(LANES_MASK) || lanes * elem.bits(64) > VECTOR_BITS {
            return None;
        }
        let [lo, hi, ..] = log2.to_le_bytes();
        Some(Ty(elem.to_bits() | (form << FORM_SHIFT) | (u16::from_le_bytes([lo, hi]) << LANES_SHIFT)))
    }

    /// The compound type of row `row` of the function's `compounds` table.
    pub const fn compound(row: u32) -> Option<Ty> {
        match row < widen(COMPOUND) {
            true => {
                let [lo, hi, ..] = row.to_le_bytes();
                Some(Ty(COMPOUND | u16::from_le_bytes([lo, hi])))
            }
            false => None,
        }
    }

    /// Whether the bits are a type of this encoding: a compound, or a known scalar in a known
    /// form with a lane count and address space its form allows. A compound's row is checked
    /// against its table by the verifier.
    pub const fn is_valid(self) -> bool {
        if self.0 & COMPOUND != 0 {
            return true;
        }
        if self.0 & RESERVED_MASK != 0 {
            return false;
        }
        let Some(elem) = Scalar::from_bits(self.0 & ELEM_MASK) else { return false };
        let raw_as = (self.0 >> ADDR_SPACE_SHIFT) & ADDR_SPACE_MASK;
        if raw_as != 0 {
            if !matches!(elem, Scalar::Ptr) || AddrSpace::from_bits(raw_as).is_none() {
                return false;
            }
        }
        let log2 = (self.0 >> LANES_SHIFT) & LANES_MASK;
        match (self.0 >> FORM_SHIFT) & FORM_MASK {
            0 => log2 == 0 && (!matches!(elem, Scalar::None) || self.0 == 0),
            1 | 2 => {
                !matches!(elem, Scalar::None)
                    && !elem.is_handle()
                    && (1u32 << log2) * elem.bits(64) <= VECTOR_BITS
            }
            _ => false,
        }
    }

    pub const fn form(self) -> Form {
        if self.0 & COMPOUND != 0 {
            return Form::Compound;
        }
        match (self.0 >> FORM_SHIFT) & FORM_MASK {
            1 => Form::Vector,
            2 => Form::Scalable,
            _ => Form::Scalar,
        }
    }

    /// The scalar, or a vector's lane; [`Scalar::None`] for no type and a compound.
    pub const fn elem(self) -> Scalar {
        if self.0 & COMPOUND != 0 {
            return Scalar::None;
        }
        match Scalar::from_bits(self.0 & ELEM_MASK) {
            Some(it) => it,
            None => Scalar::None,
        }
    }

    /// The lane count (per `vscale` for a scalable vector), 1 for a scalar.
    pub const fn lanes(self) -> u32 {
        match self.form() {
            Form::Vector | Form::Scalable => 1 << ((self.0 >> LANES_SHIFT) & LANES_MASK),
            Form::Scalar | Form::Compound => 1,
        }
    }

    /// The row of a compound type in its function's `compounds` table.
    pub const fn compound_row(self) -> Option<u32> {
        match self.0 & COMPOUND != 0 {
            true => Some(widen(self.0 & !COMPOUND)),
            false => None,
        }
    }

    pub const fn is_none(self) -> bool {
        self.0 == 0
    }

    /// Whether this is a scalar or a vector of integers.
    pub const fn is_int(self) -> bool {
        self.elem().is_int()
    }

    /// Whether this is a scalar or a vector of floats.
    pub const fn is_float(self) -> bool {
        self.elem().is_float()
    }

    /// Whether this is a scalar or a vector of pointers.
    pub const fn is_ptr(self) -> bool {
        matches!(self.elem().kind(), ScalarKind::Pointer)
    }

    /// Whether this is an opaque GPU device handle (`tex2d`, `sampler`, `tlas`).
    pub const fn is_handle(self) -> bool {
        self.elem().is_handle()
    }

    pub const fn is_vector(self) -> bool {
        matches!(self.form(), Form::Vector | Form::Scalable)
    }

    pub const fn is_scalar(self) -> bool {
        matches!(self.form(), Form::Scalar) && self.0 != 0
    }

    /// The type of one lane (the type itself for a scalar), preserving pointer address space.
    pub const fn lane(self) -> Ty {
        if matches!(self.elem(), Scalar::Ptr) {
            Ty::ptr_in(self.addr_space())
        } else {
            Ty::scalar(self.elem())
        }
    }

    /// This shape with lanes of `elem`: a comparison's `<n x i1>` of `<n x f32>` or
    /// `<n x ptr(global)>` operands. Clears pointer address-space bits when `elem != Scalar::Ptr`.
    pub const fn with_elem(self, elem: Scalar) -> Ty {
        let keep_as = if matches!(elem, Scalar::Ptr) { self.0 & ADDR_SPACE_FIELD } else { 0 };
        match self.form() {
            Form::Scalar => Ty(elem.to_bits() | keep_as),
            Form::Vector | Form::Scalable => {
                Ty((self.0 & !(ELEM_MASK | ADDR_SPACE_FIELD)) | elem.to_bits() | keep_as)
            }
            Form::Compound => self,
        }
    }

    /// The width in bits (per `vscale` for a scalable vector), a pointer's being `ptr_bits`;
    /// 0 for no type and a compound.
    pub const fn bits(self, ptr_bits: u32) -> u32 {
        self.elem().bits(ptr_bits) * self.lanes()
    }

    /// Width of a scalar eligible for a small copy, in bytes.
    pub(crate) const fn small_copy_bytes(self, ptr_bits: u32) -> Option<i64> {
        match self.form() {
            Form::Vector | Form::Scalable | Form::Compound => None,
            Form::Scalar => match self.elem() {
                Scalar::I8 => Some(1),
                Scalar::I16 | Scalar::F16 => Some(2),
                Scalar::I32 | Scalar::F32 => Some(4),
                Scalar::I64 | Scalar::F64 => Some(8),
                Scalar::I128 | Scalar::F128 => Some(16),
                Scalar::Ptr => {
                    let bytes = ptr_bits / 8;
                    match bytes {
                        4 => Some(4),
                        8 => Some(8),
                        _ => None,
                    }
                }
                Scalar::None | Scalar::I1 | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => None,
            },
        }
    }

    /// How many `u32` words a constant of this type takes in `extra`: a scalar's width or a
    /// fixed vector's, in words, rounded up. 0 for a type that has no constants (a pointer, an
    /// opaque GPU handle, a scalable vector, a compound).
    pub const fn const_words(self) -> u32 {
        match self.form() {
            Form::Scalable | Form::Compound => 0,
            Form::Scalar | Form::Vector => match self.elem().kind() {
                ScalarKind::Integer | ScalarKind::Float => crate::arith::ceil_div_u32(self.bits(64), 32),
                ScalarKind::None | ScalarKind::Pointer | ScalarKind::Handle => 0,
            },
        }
    }
}

// Scalar formats and copy widths must agree with the encoded lane width.
const _: () = {
    let mut scalars: &[Scalar] = &Scalar::ALL;
    while let [scalar, rest @ ..] = scalars {
        let scalar = *scalar;
        if let Some(format) = scalar.float_format() {
            assert!(1 + format.exp_bits + format.frac_bits == format.bits);
            assert!(format.bits == scalar.bits(64));
        }
        if let Some(bytes) = Ty::scalar(scalar).small_copy_bytes(64) {
            let [a, b, c, d] = scalar.bits(64).to_le_bytes();
            assert!(bytes * 8 == i64::from_le_bytes([a, b, c, d, 0, 0, 0, 0]));
        }
        scalars = rest;
    }
};

impl fmt::Display for Ty {
    /// `i64`, `ptr`, `ptr(global)`, `tex2d`, `<4 x i32>`, `<vscale x 4 x i32>`, `t3` for row 3
    /// of the compounds, `none` for no type.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let space = self.addr_space();
        match self.form() {
            Form::Scalar => {
                f.write_str(self.elem().name())?;
                if matches!(self.elem(), Scalar::Ptr) && space != AddrSpace::Generic {
                    write!(f, "({})", space.name())?;
                }
                Ok(())
            }
            Form::Vector => {
                write!(f, "<{} x {}", self.lanes(), self.elem().name())?;
                if matches!(self.elem(), Scalar::Ptr) && space != AddrSpace::Generic {
                    write!(f, "({})", space.name())?;
                }
                f.write_str(">")
            }
            Form::Scalable => {
                write!(f, "<vscale x {} x {}", self.lanes(), self.elem().name())?;
                if matches!(self.elem(), Scalar::Ptr) && space != AddrSpace::Generic {
                    write!(f, "({})", space.name())?;
                }
                f.write_str(">")
            }
            Form::Compound => write!(f, "t{}", self.0 & !COMPOUND),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{AddrSpace, Form, Scalar, Ty};
    use crate::tests::must_some;

    #[test]
    fn every_valid_type_decodes_to_what_made_it() {
        let mut valid_count = 0usize;
        let mut addr_spaced_count = 0usize;
        for bits in 0..=u16::MAX {
            let ty = Ty(bits);
            if !ty.is_valid() {
                continue;
            }
            valid_count += 1;
            let made = match ty.form() {
                Form::Scalar => {
                    if ty.elem() == Scalar::Ptr {
                        if ty.addr_space() != AddrSpace::Generic {
                            addr_spaced_count += 1;
                        }
                        Some(Ty::ptr_in(ty.addr_space()))
                    } else {
                        assert_eq!(ty.addr_space(), AddrSpace::Generic, "non-ptr {bits:#06x} carried addr_space");
                        Some(Ty::scalar(ty.elem()))
                    }
                }
                Form::Vector => {
                    let base = Ty::vector(ty.elem(), ty.lanes());
                    if ty.elem() == Scalar::Ptr {
                        if ty.addr_space() != AddrSpace::Generic {
                            addr_spaced_count += 1;
                        }
                        base.and_then(|v| v.with_addr_space(ty.addr_space()))
                    } else {
                        assert_eq!(ty.addr_space(), AddrSpace::Generic);
                        base
                    }
                }
                Form::Scalable => {
                    let base = Ty::scalable(ty.elem(), ty.lanes());
                    if ty.elem() == Scalar::Ptr {
                        if ty.addr_space() != AddrSpace::Generic {
                            addr_spaced_count += 1;
                        }
                        base.and_then(|v| v.with_addr_space(ty.addr_space()))
                    } else {
                        assert_eq!(ty.addr_space(), AddrSpace::Generic);
                        base
                    }
                }
                Form::Compound => ty.compound_row().and_then(Ty::compound),
            };
            assert_eq!(made, Some(ty), "{bits:#06x} decodes to {ty}, which does not make it back");
        }
        assert!(valid_count > 32_768);
        assert!(addr_spaced_count >= 5, "expected all 5 non-generic address spaces across ptr forms");
        // Non-pointer with address-space bits must be rejected.
        assert!(!Ty(Scalar::I32.to_bits() | (1 << 10)).is_valid());
        // Reserved bits 13..15 must be rejected for non-compounds.
        assert!(!Ty(Scalar::Ptr.to_bits() | (1 << 13)).is_valid());
        // Unknown AddrSpace values 6 and 7 must be rejected.
        assert!(!Ty(Scalar::Ptr.to_bits() | (6 << 10)).is_valid());
        assert!(!Ty(Scalar::Ptr.to_bits() | (7 << 10)).is_valid());
        // Opaque handles are scalar-only and have 0 const words.
        for h in [Scalar::Tex2d, Scalar::Sampler, Scalar::Tlas] {
            let t = Ty::scalar(h);
            assert!(t.is_valid() && t.is_handle() && t.const_words() == 0);
            assert_eq!(t.bits(64), 64);
            assert!(Ty::vector(h, 4).is_none());
            assert!(Ty::scalable(h, 4).is_none());
        }
        // `with_elem` strips addr_space when changing ptr -> i1.
        let ptrs = must_some(Ty::vector(Scalar::Ptr, 4));
        let vptr = must_some(ptrs.with_addr_space(AddrSpace::Global));
        assert_eq!(vptr.with_elem(Scalar::I1), must_some(Ty::vector(Scalar::I1, 4)));
        assert_eq!(vptr.lane(), Ty::ptr_in(AddrSpace::Global));
    }

    #[test]
    fn vectors_are_at_most_512_bits() {
        assert!(Ty::vector(Scalar::I8, 64).is_some());
        assert!(Ty::vector(Scalar::I8, 128).is_none());
        assert!(Ty::vector(Scalar::F64, 8).is_some());
        assert!(Ty::vector(Scalar::F64, 3).is_none());
        assert!(Ty::vector(Scalar::None, 4).is_none());
        assert_eq!(Ty::vector(Scalar::I32, 4).map(|it| it.const_words()), Some(4));
        assert_eq!(Ty::vector(Scalar::I1, 8).map(|it| it.const_words()), Some(1));
    }
}
