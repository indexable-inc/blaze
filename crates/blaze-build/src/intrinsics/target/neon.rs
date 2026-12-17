//! The AArch64 NEON integer intrinsics the library declares that are one LIR vector operation
//! or a short fixed sequence of them: the table lookup `tbl1` and the register shifts
//! `ushl`/`sshl` (INTRINSICS.md 3.3: a target name with an LIR op maps to it).
//!
//! The pinned library declares them in `extern "llvm-intrinsic"` blocks: stdarch
//! `aarch64/neon/generated.rs` `vqtbl1q` (`link_name = "llvm.aarch64.neon.tbl1.v16i8"`,
//! `fn _vqtbl1q(a: int8x16_t, b: uint8x16_t) -> int8x16_t`; `vqtbl1q_u8`/`_s8`/`_p8` call it)
//! and `vqtbl1` (`"llvm.aarch64.neon.tbl1.v8i8"`, a 16-byte table and 8 indices);
//! `arm_shared/neon/generated.rs` `vshlq_u64` (`"llvm.aarch64.neon.ushl.v2i64"`,
//! `fn _vshlq_u64(a: uint64x2_t, b: int64x2_t) -> uint64x2_t`) and its kin at every integer
//! shape, `vshl*_s*` (`"llvm.aarch64.neon.sshl.<shape>"`).
//!
//! What each is, from the Arm A64 instruction set (the instructions the names lower to):
//! - `TBL` (one register): "Table vector Lookup ... reads each value from the vector elements in
//!   the index source ... uses each result as an index to perform a lookup in a table of bytes
//!   ... If an index is out of range for the table, the result for that lookup is 0". That is
//!   LIR's `swizzle` (op.rs: "The lanes of the first vector the second's lanes index (a table
//!   lookup); 0 for one out of range"), one operation at `v16i8`; at `v8i8` the 8 indices are
//!   widened to 16 by a shuffle, looked up, and the low 8 lanes kept.
//! - `USHL`/`SSHL`: "Unsigned/Signed Shift Left (register) ... takes each element in the vector
//!   of the first source ..., shifts each element by a value from the least significant byte of
//!   the corresponding element of the second source ..., places the results ...". The byte is
//!   signed: a negative amount shifts right (logically for `USHL`, arithmetically for `SSHL`),
//!   with no rounding. The shift is done at unbounded precision and truncated to the lane, so an
//!   amount of the lane's width or more gives 0, and one of minus the width or less gives 0
//!   (`USHL`) or the sign in every bit (`SSHL`). LIR's `shl`/`lshr`/`ashr` mask their amount to
//!   the width (op.rs), so the out-of-range lanes are chosen by `select`, never by the mask.
//! - `UMAXP`/`UMINP`/`SMAXP`/`SMINP` (stdarch `vpmaxq_u8` is `"llvm.aarch64.neon.umaxp.v16i8"`,
//!   `fn(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t`, and kin at `v8i8`..`v4i32`): "creates a
//!   vector by concatenating the vector elements of the first source SIMD&FP register after the
//!   vector elements of the second source SIMD&FP register, reads each pair of adjacent vector
//!   elements from the concatenated vector, writes the largest [smallest] of each pair of
//!   values into a vector": result lane `e` is the larger of lanes `2e` and `2e + 1` of `a`'s
//!   lanes then `b`'s, compared unsigned (`U`) or signed (`S`). Two `shuffle`s (the even and odd
//!   lanes of the concatenation) and one `umax`/`umin`/`smax`/`smin`.
//! - `SQSHRN`/`UQSHRN`/`SQSHRUN`/`SQRSHRN`/`UQRSHRN`/`SQRSHRUN`/`RSHRN` (stdarch `vqshrun_n_s32`
//!   is `"llvm.aarch64.neon.sqshrun.v4i16"`, `fn(a: int32x4_t, n: i32) -> uint16x4_t`, and kin at
//!   `v8i8`/`v4i16`/`v2i32`, plus scalar `vqshrnd_n_{s,u}64` at `.i32`): shifts each `2W`-bit lane
//!   right by constant `n in 1..=W`, optionally adding `2^(n-1)` before floor-dividing by `2^n`
//!   (the rounding variants), optionally saturating to signed `[-2^(W-1), 2^(W-1)-1]` or unsigned
//!   `[0, 2^W-1]`, and truncates to `W` bits. Rounding uses the exact overflow-free identity
//!   `floor((a + 2^(n-1)) / 2^n) == floor(a / 2^n) + ((a >> (n - 1)) & 1)`, which never overflows
//!   signed or unsigned `2W`-bit arithmetic for any `n >= 1`.
//!
//! Every operation is on LIR vectors (or scalars for `.i32`); the Reference and Fast tiers take
//! the function after blaze-lir's legalize, which makes each lane by lane (as
//! intrinsics/simd_vec.rs's rows).

use core::alloc::Allocator;

use blaze_lir::builder::Sink;
use blaze_lir::{Builder, Flags, IntCond, Op, Scalar, Ty, Value};

/// A NEON integer function of the set.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NeonFn {
    /// `tbl1`: a lookup in one 16-byte table (0 for out-of-range indices).
    Tbl1,
    /// `tbx1`: a lookup in one 16-byte table (keeps the default lane for out-of-range indices).
    Tbx1,
    /// `tbl2`: a lookup across two contiguous 16-byte tables (0 for indices >= 32).
    Tbl2,
    /// `tbx2`: a lookup across two contiguous 16-byte tables (keeps default for indices >= 32).
    Tbx2,
    /// `tbl3`: a lookup across three contiguous 16-byte tables (0 for indices >= 48).
    Tbl3,
    /// `tbx3`: a lookup across three contiguous 16-byte tables (keeps default for indices >= 48).
    Tbx3,
    /// `tbl4`: a lookup across four contiguous 16-byte tables (0 for indices >= 64).
    Tbl4,
    /// `tbx4`: a lookup across four contiguous 16-byte tables (keeps default for indices >= 64).
    Tbx4,
    /// `ushl`: shift left by a signed amount, right shifts logical.
    Ushl,
    /// `sshl`: shift left by a signed amount, right shifts arithmetic.
    Sshl,
    /// `umaxp`: the unsigned larger of each adjacent pair of the operands concatenated.
    Umaxp,
    /// `uminp`: the unsigned smaller of each adjacent pair.
    Uminp,
    /// `smaxp`: the signed larger of each adjacent pair.
    Smaxp,
    /// `sminp`: the signed smaller of each adjacent pair.
    Sminp,
    /// `sqdmulh`: signed saturating doubling multiply returning high half.
    Sqdmulh,
    /// `sqrdmulh`: signed saturating rounding doubling multiply returning high half.
    Sqrdmulh,
    /// `sqshrn`: signed saturating shift right narrow (immediate `1..=W`).
    Sqshrn,
    /// `uqshrn`: unsigned saturating shift right narrow (immediate `1..=W`).
    Uqshrn,
    /// `sqshrun`: signed saturating shift right unsigned narrow (immediate `1..=W`).
    Sqshrun,
    /// `sqrshrn`: signed saturating rounding shift right narrow (immediate `1..=W`).
    Sqrshrn,
    /// `uqrshrn`: unsigned saturating rounding shift right narrow (immediate `1..=W`).
    Uqrshrn,
    /// `sqrshrun`: signed saturating rounding shift right unsigned narrow (immediate `1..=W`).
    Sqrshrun,
    /// `rshrn`: non-saturating rounding shift right narrow (immediate `1..=W`).
    Rshrn,
}

/// The integer vector type an intrinsic is overloaded at: its name's last part.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntShape {
    V8I8,
    V16I8,
    V4I16,
    V8I16,
    V2I32,
    V4I32,
    V1I64,
    V2I64,
}

/// Every integer shape, narrowest lanes first.
pub const SHAPES: [IntShape; 8] =
    [IntShape::V8I8, IntShape::V16I8, IntShape::V4I16, IntShape::V8I16, IntShape::V2I32, IntShape::V4I32, IntShape::V1I64, IntShape::V2I64];

/// The result shape of a [`NeonCall`]: a 64- or 128-bit integer vector ([`IntShape`]), or a
/// scalar 32-bit integer (for `llvm.aarch64.neon.{sqshrn,uqshrn}.i32`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NeonShape {
    Vec(IntShape),
    ScalarI32,
}

/// A call of a NEON integer intrinsic: the function at a shape. Made only from [`NAMES`]'s
/// rows ([`named`], [`all`]), so every value has its link name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NeonCall {
    func: NeonFn,
    shape: NeonShape,
}

const fn vrow(func: NeonFn, shape: IntShape) -> NeonCall {
    NeonCall { func, shape: NeonShape::Vec(shape) }
}

const fn s32(func: NeonFn) -> NeonCall {
    NeonCall { func, shape: NeonShape::ScalarI32 }
}

/// The set: every call and its link name (one home for the spelling). `tbl1..=tbl4` and
/// `tbx1..=tbx4` are at the two shapes the library declares them at; the shifts at every integer
/// shape; the pairwise maximum and minimum at the six the library declares (no 64-bit lanes: A64
/// has none); the narrowing right shifts at `v8i8`, `v4i16`, `v2i32` (plus scalar `.i32` for
/// `sqshrn` and `uqshrn`).
const NAMES: [(NeonCall, &str); 87] = [
    (vrow(NeonFn::Tbl1, IntShape::V8I8), "llvm.aarch64.neon.tbl1.v8i8"),
    (vrow(NeonFn::Tbl1, IntShape::V16I8), "llvm.aarch64.neon.tbl1.v16i8"),
    (vrow(NeonFn::Tbx1, IntShape::V8I8), "llvm.aarch64.neon.tbx1.v8i8"),
    (vrow(NeonFn::Tbx1, IntShape::V16I8), "llvm.aarch64.neon.tbx1.v16i8"),
    (vrow(NeonFn::Tbl2, IntShape::V8I8), "llvm.aarch64.neon.tbl2.v8i8"),
    (vrow(NeonFn::Tbl2, IntShape::V16I8), "llvm.aarch64.neon.tbl2.v16i8"),
    (vrow(NeonFn::Tbx2, IntShape::V8I8), "llvm.aarch64.neon.tbx2.v8i8"),
    (vrow(NeonFn::Tbx2, IntShape::V16I8), "llvm.aarch64.neon.tbx2.v16i8"),
    (vrow(NeonFn::Tbl3, IntShape::V8I8), "llvm.aarch64.neon.tbl3.v8i8"),
    (vrow(NeonFn::Tbl3, IntShape::V16I8), "llvm.aarch64.neon.tbl3.v16i8"),
    (vrow(NeonFn::Tbx3, IntShape::V8I8), "llvm.aarch64.neon.tbx3.v8i8"),
    (vrow(NeonFn::Tbx3, IntShape::V16I8), "llvm.aarch64.neon.tbx3.v16i8"),
    (vrow(NeonFn::Tbl4, IntShape::V8I8), "llvm.aarch64.neon.tbl4.v8i8"),
    (vrow(NeonFn::Tbl4, IntShape::V16I8), "llvm.aarch64.neon.tbl4.v16i8"),
    (vrow(NeonFn::Tbx4, IntShape::V8I8), "llvm.aarch64.neon.tbx4.v8i8"),
    (vrow(NeonFn::Tbx4, IntShape::V16I8), "llvm.aarch64.neon.tbx4.v16i8"),
    (vrow(NeonFn::Ushl, IntShape::V8I8), "llvm.aarch64.neon.ushl.v8i8"),
    (vrow(NeonFn::Ushl, IntShape::V16I8), "llvm.aarch64.neon.ushl.v16i8"),
    (vrow(NeonFn::Ushl, IntShape::V4I16), "llvm.aarch64.neon.ushl.v4i16"),
    (vrow(NeonFn::Ushl, IntShape::V8I16), "llvm.aarch64.neon.ushl.v8i16"),
    (vrow(NeonFn::Ushl, IntShape::V2I32), "llvm.aarch64.neon.ushl.v2i32"),
    (vrow(NeonFn::Ushl, IntShape::V4I32), "llvm.aarch64.neon.ushl.v4i32"),
    (vrow(NeonFn::Ushl, IntShape::V1I64), "llvm.aarch64.neon.ushl.v1i64"),
    (vrow(NeonFn::Ushl, IntShape::V2I64), "llvm.aarch64.neon.ushl.v2i64"),
    (vrow(NeonFn::Sshl, IntShape::V8I8), "llvm.aarch64.neon.sshl.v8i8"),
    (vrow(NeonFn::Sshl, IntShape::V16I8), "llvm.aarch64.neon.sshl.v16i8"),
    (vrow(NeonFn::Sshl, IntShape::V4I16), "llvm.aarch64.neon.sshl.v4i16"),
    (vrow(NeonFn::Sshl, IntShape::V8I16), "llvm.aarch64.neon.sshl.v8i16"),
    (vrow(NeonFn::Sshl, IntShape::V2I32), "llvm.aarch64.neon.sshl.v2i32"),
    (vrow(NeonFn::Sshl, IntShape::V4I32), "llvm.aarch64.neon.sshl.v4i32"),
    (vrow(NeonFn::Sshl, IntShape::V1I64), "llvm.aarch64.neon.sshl.v1i64"),
    (vrow(NeonFn::Sshl, IntShape::V2I64), "llvm.aarch64.neon.sshl.v2i64"),
    (vrow(NeonFn::Umaxp, IntShape::V8I8), "llvm.aarch64.neon.umaxp.v8i8"),
    (vrow(NeonFn::Umaxp, IntShape::V16I8), "llvm.aarch64.neon.umaxp.v16i8"),
    (vrow(NeonFn::Umaxp, IntShape::V4I16), "llvm.aarch64.neon.umaxp.v4i16"),
    (vrow(NeonFn::Umaxp, IntShape::V8I16), "llvm.aarch64.neon.umaxp.v8i16"),
    (vrow(NeonFn::Umaxp, IntShape::V2I32), "llvm.aarch64.neon.umaxp.v2i32"),
    (vrow(NeonFn::Umaxp, IntShape::V4I32), "llvm.aarch64.neon.umaxp.v4i32"),
    (vrow(NeonFn::Uminp, IntShape::V8I8), "llvm.aarch64.neon.uminp.v8i8"),
    (vrow(NeonFn::Uminp, IntShape::V16I8), "llvm.aarch64.neon.uminp.v16i8"),
    (vrow(NeonFn::Uminp, IntShape::V4I16), "llvm.aarch64.neon.uminp.v4i16"),
    (vrow(NeonFn::Uminp, IntShape::V8I16), "llvm.aarch64.neon.uminp.v8i16"),
    (vrow(NeonFn::Uminp, IntShape::V2I32), "llvm.aarch64.neon.uminp.v2i32"),
    (vrow(NeonFn::Uminp, IntShape::V4I32), "llvm.aarch64.neon.uminp.v4i32"),
    (vrow(NeonFn::Smaxp, IntShape::V8I8), "llvm.aarch64.neon.smaxp.v8i8"),
    (vrow(NeonFn::Smaxp, IntShape::V16I8), "llvm.aarch64.neon.smaxp.v16i8"),
    (vrow(NeonFn::Smaxp, IntShape::V4I16), "llvm.aarch64.neon.smaxp.v4i16"),
    (vrow(NeonFn::Smaxp, IntShape::V8I16), "llvm.aarch64.neon.smaxp.v8i16"),
    (vrow(NeonFn::Smaxp, IntShape::V2I32), "llvm.aarch64.neon.smaxp.v2i32"),
    (vrow(NeonFn::Smaxp, IntShape::V4I32), "llvm.aarch64.neon.smaxp.v4i32"),
    (vrow(NeonFn::Sminp, IntShape::V8I8), "llvm.aarch64.neon.sminp.v8i8"),
    (vrow(NeonFn::Sminp, IntShape::V16I8), "llvm.aarch64.neon.sminp.v16i8"),
    (vrow(NeonFn::Sminp, IntShape::V4I16), "llvm.aarch64.neon.sminp.v4i16"),
    (vrow(NeonFn::Sminp, IntShape::V8I16), "llvm.aarch64.neon.sminp.v8i16"),
    (vrow(NeonFn::Sminp, IntShape::V2I32), "llvm.aarch64.neon.sminp.v2i32"),
    (vrow(NeonFn::Sminp, IntShape::V4I32), "llvm.aarch64.neon.sminp.v4i32"),
    (vrow(NeonFn::Sqdmulh, IntShape::V4I16), "llvm.aarch64.neon.sqdmulh.v4i16"),
    (vrow(NeonFn::Sqdmulh, IntShape::V8I16), "llvm.aarch64.neon.sqdmulh.v8i16"),
    (vrow(NeonFn::Sqdmulh, IntShape::V2I32), "llvm.aarch64.neon.sqdmulh.v2i32"),
    (vrow(NeonFn::Sqdmulh, IntShape::V4I32), "llvm.aarch64.neon.sqdmulh.v4i32"),
    (vrow(NeonFn::Sqrdmulh, IntShape::V4I16), "llvm.aarch64.neon.sqrdmulh.v4i16"),
    (vrow(NeonFn::Sqrdmulh, IntShape::V8I16), "llvm.aarch64.neon.sqrdmulh.v8i16"),
    (vrow(NeonFn::Sqrdmulh, IntShape::V2I32), "llvm.aarch64.neon.sqrdmulh.v2i32"),
    (vrow(NeonFn::Sqrdmulh, IntShape::V4I32), "llvm.aarch64.neon.sqrdmulh.v4i32"),
    (vrow(NeonFn::Sqshrn, IntShape::V8I8), "llvm.aarch64.neon.sqshrn.v8i8"),
    (vrow(NeonFn::Sqshrn, IntShape::V4I16), "llvm.aarch64.neon.sqshrn.v4i16"),
    (vrow(NeonFn::Sqshrn, IntShape::V2I32), "llvm.aarch64.neon.sqshrn.v2i32"),
    (s32(NeonFn::Sqshrn), "llvm.aarch64.neon.sqshrn.i32"),
    (vrow(NeonFn::Uqshrn, IntShape::V8I8), "llvm.aarch64.neon.uqshrn.v8i8"),
    (vrow(NeonFn::Uqshrn, IntShape::V4I16), "llvm.aarch64.neon.uqshrn.v4i16"),
    (vrow(NeonFn::Uqshrn, IntShape::V2I32), "llvm.aarch64.neon.uqshrn.v2i32"),
    (s32(NeonFn::Uqshrn), "llvm.aarch64.neon.uqshrn.i32"),
    (vrow(NeonFn::Sqshrun, IntShape::V8I8), "llvm.aarch64.neon.sqshrun.v8i8"),
    (vrow(NeonFn::Sqshrun, IntShape::V4I16), "llvm.aarch64.neon.sqshrun.v4i16"),
    (vrow(NeonFn::Sqshrun, IntShape::V2I32), "llvm.aarch64.neon.sqshrun.v2i32"),
    (vrow(NeonFn::Sqrshrn, IntShape::V8I8), "llvm.aarch64.neon.sqrshrn.v8i8"),
    (vrow(NeonFn::Sqrshrn, IntShape::V4I16), "llvm.aarch64.neon.sqrshrn.v4i16"),
    (vrow(NeonFn::Sqrshrn, IntShape::V2I32), "llvm.aarch64.neon.sqrshrn.v2i32"),
    (vrow(NeonFn::Uqrshrn, IntShape::V8I8), "llvm.aarch64.neon.uqrshrn.v8i8"),
    (vrow(NeonFn::Uqrshrn, IntShape::V4I16), "llvm.aarch64.neon.uqrshrn.v4i16"),
    (vrow(NeonFn::Uqrshrn, IntShape::V2I32), "llvm.aarch64.neon.uqrshrn.v2i32"),
    (vrow(NeonFn::Sqrshrun, IntShape::V8I8), "llvm.aarch64.neon.sqrshrun.v8i8"),
    (vrow(NeonFn::Sqrshrun, IntShape::V4I16), "llvm.aarch64.neon.sqrshrun.v4i16"),
    (vrow(NeonFn::Sqrshrun, IntShape::V2I32), "llvm.aarch64.neon.sqrshrun.v2i32"),
    (vrow(NeonFn::Rshrn, IntShape::V8I8), "llvm.aarch64.neon.rshrn.v8i8"),
    (vrow(NeonFn::Rshrn, IntShape::V4I16), "llvm.aarch64.neon.rshrn.v4i16"),
    (vrow(NeonFn::Rshrn, IntShape::V2I32), "llvm.aarch64.neon.rshrn.v2i32"),
];

/// Every call of the set, in [`NAMES`]' order.
pub fn all() -> impl Iterator<Item = NeonCall> {
    NAMES.iter().map(|&(call, _)| call)
}

/// The NEON integer intrinsic whose link name is exactly `link_name`, if any.
pub fn named(link_name: &str) -> Option<NeonCall> {
    NAMES.iter().find(|&&(_, name)| name == link_name).map(|&(call, _)| call)
}

impl IntShape {
    /// The lane's LIR scalar.
    pub fn elem(self) -> Scalar {
        match self {
            IntShape::V8I8 | IntShape::V16I8 => Scalar::I8,
            IntShape::V4I16 | IntShape::V8I16 => Scalar::I16,
            IntShape::V2I32 | IntShape::V4I32 => Scalar::I32,
            IntShape::V1I64 | IntShape::V2I64 => Scalar::I64,
        }
    }

    /// The lane's width in bits.
    pub fn width(self) -> u32 {
        Ty::scalar(self.elem()).bits(64)
    }

    /// The number of lanes.
    pub fn lanes(self) -> u32 {
        match self {
            IntShape::V1I64 => 1,
            IntShape::V2I32 | IntShape::V2I64 => 2,
            IntShape::V4I16 | IntShape::V4I32 => 4,
            IntShape::V8I8 | IntShape::V8I16 => 8,
            IntShape::V16I8 => 16,
        }
    }

    /// The bytes a value of the shape holds: 8 or 16 (a D or Q register).
    pub fn bytes(self) -> u64 {
        u64::from(self.lanes() * self.width() / 8)
    }

    /// The LIR vector type `<lanes x elem>`.
    pub fn ty(self) -> Ty {
        // Every shape is a power-of-two lane count of at most 128 bits, which LIR has
        // (`Ty::vector`: at most `VECTOR_BITS`).
        Ty::vector(self.elem(), self.lanes()).expect("a NEON shape is an LIR vector")
    }
}

/// Why a NEON narrowing-shift call's immediate was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShiftImmRefused {
    /// The shift amount is not a constant `i32` (the A64 instruction encodes it).
    NotConstant,
    /// The shift amount is outside `1..=result_lane_width`.
    OutOfRange,
}

impl ShiftImmRefused {
    pub fn why(self) -> &'static str {
        match self {
            ShiftImmRefused::NotConstant => "a shift amount that is not a constant `i32` (the A64 instruction encodes it)",
            ShiftImmRefused::OutOfRange => "a shift amount outside `1..=result_lane_width`",
        }
    }
}

/// The most integer conversions [`shift_amount`] looks through.
const MOST_SHIFT_CONVERSIONS: usize = 4;

/// A NEON narrowing-shift's immediate `n: i32` from the LIR value built for it: an `iconst`, or a
/// `sext`/`zext`/`trunc` of one (at most [`MOST_SHIFT_CONVERSIONS`] deep), in `1..=max_shift`.
pub fn shift_amount<A: Allocator + Clone, S: Sink<A>>(b: &Builder<A, S>, imm: Value, max_shift: u32) -> Result<u32, ShiftImmRefused> {
    let view = b.func();
    if b.ty(imm) != Ty::I32 {
        return Err(ShiftImmRefused::NotConstant);
    }
    let mut value = imm;
    for _ in 0..=MOST_SHIFT_CONVERSIONS {
        let i = value.index();
        if i >= view.len() {
            return Err(ShiftImmRefused::NotConstant);
        }
        let op = view.op(i);
        if op == Op::Iconst {
            let word = view.operands(i).word();
            // A negative sign-extended iconst is larger than any u32 bound.
            if word == 0 || word > max_shift || (view.ty(value).bits(64) > 32 && i32::try_from(word).is_err()) {
                return Err(ShiftImmRefused::OutOfRange);
            }
            return Ok(word);
        }
        if op == Op::IconstWide {
            return Err(ShiftImmRefused::OutOfRange);
        }
        if !matches!(op, Op::Sext | Op::Zext | Op::Trunc) {
            return Err(ShiftImmRefused::NotConstant);
        }
        let source = view.operands(i).value();
        // Truncating to i1 discards all but bit zero. Sign-extending i1 turns 1
        // into -1. Neither conversion preserves a small positive shift.
        if view.ty(value) == Ty::I1 || (op == Op::Sext && view.ty(source) == Ty::I1) {
            return Err(ShiftImmRefused::NotConstant);
        }
        value = source;
    }
    Err(ShiftImmRefused::NotConstant)
}

impl NeonCall {
    pub fn func(self) -> NeonFn {
        self.func
    }

    /// The result shape (vector or scalar `i32`).
    pub fn result_shape(self) -> NeonShape {
        self.shape
    }

    /// The vector result shape, or `None` for scalar `.i32` narrowing shifts.
    pub fn vec_shape(self) -> Option<IntShape> {
        match self.shape {
            NeonShape::Vec(s) => Some(s),
            NeonShape::ScalarI32 => None,
        }
    }

    /// Whether this intrinsic operates on a scalar `i64`/`u64` -> `i32`/`u32`.
    pub fn is_scalar(self) -> bool {
        matches!(self.shape, NeonShape::ScalarI32)
    }

    /// Maximum valid shift immediate (`1..=max`) if this call takes a trailing constant `i32`
    /// shift amount, or `None` for non-immediate NEON intrinsics.
    pub fn shift_imm_max(self) -> Option<u32> {
        NarrowShiftKind::of(self.func)?;
        Some(match self.shape {
            NeonShape::Vec(s) => s.width(),
            NeonShape::ScalarI32 => 32,
        })
    }

    /// The `link_name` the library declares it by.
    pub fn link_name(self) -> &'static str {
        // A `NeonCall` is made only from a row of `NAMES` (its fields are private).
        NAMES.iter().find(|&&(call, _)| call == self).map(|&(_, name)| name).expect("every call is a row of `NAMES`")
    }

    /// The shapes of its vector operands, in order; the result is of [`NeonCall::result_shape`].
    /// Empty for scalar `.i32` calls.
    pub fn operands(self) -> &'static [IntShape] {
        use IntShape::*;
        let NeonShape::Vec(shape) = self.shape else {
            return &[];
        };
        match (self.func, shape) {
            (NeonFn::Tbl1, V8I8) => &[V16I8, V8I8],
            (NeonFn::Tbl1, V16I8) => &[V16I8, V16I8],
            (NeonFn::Tbx1, V8I8) => &[V8I8, V16I8, V8I8],
            (NeonFn::Tbx1, V16I8) => &[V16I8, V16I8, V16I8],
            (NeonFn::Tbl2, V8I8) => &[V16I8, V16I8, V8I8],
            (NeonFn::Tbl2, V16I8) => &[V16I8, V16I8, V16I8],
            (NeonFn::Tbx2, V8I8) => &[V8I8, V16I8, V16I8, V8I8],
            (NeonFn::Tbx2, V16I8) => &[V16I8, V16I8, V16I8, V16I8],
            (NeonFn::Tbl3, V8I8) => &[V16I8, V16I8, V16I8, V8I8],
            (NeonFn::Tbl3, V16I8) => &[V16I8, V16I8, V16I8, V16I8],
            (NeonFn::Tbx3, V8I8) => &[V8I8, V16I8, V16I8, V16I8, V8I8],
            (NeonFn::Tbx3, V16I8) => &[V16I8, V16I8, V16I8, V16I8, V16I8],
            (NeonFn::Tbl4, V8I8) => &[V16I8, V16I8, V16I8, V16I8, V8I8],
            (NeonFn::Tbl4, V16I8) => &[V16I8, V16I8, V16I8, V16I8, V16I8],
            (NeonFn::Tbx4, V8I8) => &[V8I8, V16I8, V16I8, V16I8, V16I8, V8I8],
            (NeonFn::Tbx4, V16I8) => &[V16I8, V16I8, V16I8, V16I8, V16I8, V16I8],
            (
                NeonFn::Sqshrn
                | NeonFn::Uqshrn
                | NeonFn::Sqshrun
                | NeonFn::Sqrshrn
                | NeonFn::Uqrshrn
                | NeonFn::Sqrshrun
                | NeonFn::Rshrn,
                V8I8,
            ) => &[V8I16],
            (
                NeonFn::Sqshrn
                | NeonFn::Uqshrn
                | NeonFn::Sqshrun
                | NeonFn::Sqrshrn
                | NeonFn::Uqrshrn
                | NeonFn::Sqrshrun
                | NeonFn::Rshrn,
                V4I16,
            ) => &[V4I32],
            (
                NeonFn::Sqshrn
                | NeonFn::Uqshrn
                | NeonFn::Sqshrun
                | NeonFn::Sqrshrn
                | NeonFn::Uqrshrn
                | NeonFn::Sqrshrun
                | NeonFn::Rshrn,
                V2I32,
            ) => &[V2I64],
            (_, V8I8) => &[V8I8, V8I8],
            (_, V16I8) => &[V16I8, V16I8],
            (_, V4I16) => &[V4I16, V4I16],
            (_, V8I16) => &[V8I16, V8I16],
            (_, V2I32) => &[V2I32, V2I32],
            (_, V4I32) => &[V4I32, V4I32],
            (_, V1I64) => &[V1I64, V1I64],
            (_, V2I64) => &[V2I64, V2I64],
        }
    }
}

/// `call` of the operands `ops` (LIR vectors of [`NeonCall::operands`]' types, or `[i64]` for a
/// scalar `.i32` call) and, for narrowing shifts, the constant shift amount `imm` (from
/// [`shift_amount`]): the result, an LIR vector or scalar of the call's shape. See the module doc
/// for each function's rule.
pub fn build<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, call: NeonCall, ops: &[Value], imm: u32) -> Option<Value> {
    if let Some(kind) = NarrowShiftKind::of(call.func) {
        let &[a] = ops else { return None };
        let max = call.shift_imm_max()?;
        if imm < 1 || imm > max {
            return None;
        }
        let (wide_ty, narrow_ty, narrow_width) = match call.shape {
            NeonShape::ScalarI32 => (Ty::I64, Ty::I32, 32),
            NeonShape::Vec(narrow) => {
                let &[wide] = call.operands() else { return None };
                (wide.ty(), narrow.ty(), narrow.width())
            }
        };
        return Some(narrow_shift_core(b, wide_ty, narrow_ty, narrow_width, kind, a, imm));
    }
    let NeonShape::Vec(shape) = call.shape else {
        return None;
    };
    match call.func {
        NeonFn::Tbl1 => {
            let &[table, index] = ops else { return None };
            Some(table_lookup(b, shape, table, index))
        }
        NeonFn::Tbx1 => {
            let &[default, table, index] = ops else { return None };
            Some(table_lookup_ext_n(b, shape, default, &[table], index))
        }
        NeonFn::Tbl2 => {
            let &[t0, t1, index] = ops else { return None };
            Some(table_lookup_n(b, shape, &[t0, t1], index))
        }
        NeonFn::Tbx2 => {
            let &[default, t0, t1, index] = ops else { return None };
            Some(table_lookup_ext_n(b, shape, default, &[t0, t1], index))
        }
        NeonFn::Tbl3 => {
            let &[t0, t1, t2, index] = ops else { return None };
            Some(table_lookup_n(b, shape, &[t0, t1, t2], index))
        }
        NeonFn::Tbx3 => {
            let &[default, t0, t1, t2, index] = ops else { return None };
            Some(table_lookup_ext_n(b, shape, default, &[t0, t1, t2], index))
        }
        NeonFn::Tbl4 => {
            let &[t0, t1, t2, t3, index] = ops else { return None };
            Some(table_lookup_n(b, shape, &[t0, t1, t2, t3], index))
        }
        NeonFn::Tbx4 => {
            let &[default, t0, t1, t2, t3, index] = ops else { return None };
            Some(table_lookup_ext_n(b, shape, default, &[t0, t1, t2, t3], index))
        }
        NeonFn::Ushl => {
            let &[a, x] = ops else { return None };
            shift(b, shape, false, a, x)
        }
        NeonFn::Sshl => {
            let &[a, x] = ops else { return None };
            shift(b, shape, true, a, x)
        }
        NeonFn::Umaxp => {
            let &[a, x] = ops else { return None };
            Some(pairwise(b, shape, Op::Umax, a, x))
        }
        NeonFn::Uminp => {
            let &[a, x] = ops else { return None };
            Some(pairwise(b, shape, Op::Umin, a, x))
        }
        NeonFn::Smaxp => {
            let &[a, x] = ops else { return None };
            Some(pairwise(b, shape, Op::Smax, a, x))
        }
        NeonFn::Sminp => {
            let &[a, x] = ops else { return None };
            Some(pairwise(b, shape, Op::Smin, a, x))
        }
        NeonFn::Sqdmulh => {
            let &[a, x] = ops else { return None };
            Some(sqdmulh(b, shape, false, a, x))
        }
        NeonFn::Sqrdmulh => {
            let &[a, x] = ops else { return None };
            Some(sqdmulh(b, shape, true, a, x))
        }
        NeonFn::Sqshrn | NeonFn::Uqshrn | NeonFn::Sqshrun | NeonFn::Sqrshrn
        | NeonFn::Uqrshrn | NeonFn::Sqrshrun | NeonFn::Rshrn => None,
    }
}

/// The most lanes of a shape ([`IntShape::V16I8`]).
const MOST_LANES: usize = 16;

/// `umaxp`/`uminp`/`smaxp`/`sminp` of `a` and `x`, both of `shape`: `op` (`umax`, `umin`, `smax`
/// or `smin`) of each adjacent pair of `a`'s lanes followed by `x`'s. Arm's pseudocode: `concat
/// = operand2:operand1; Elem[result, e] = Max(Elem[concat, 2*e], Elem[concat, 2*e+1])`, the
/// operands read unsigned or signed by the name; so the even lanes of the concatenation against
/// the odd ones, each a `shuffle` (whose mask indexes `a`'s lanes, then `x`'s).
fn pairwise<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, shape: IntShape, op: Op, a: Value, x: Value) -> Value {
    let n = shape.lanes() as usize;
    let mut even = [0u32; MOST_LANES];
    let mut odd = [0u32; MOST_LANES];
    for e in 0..n {
        even[e] = 2 * e as u32;
        odd[e] = 2 * e as u32 + 1;
    }
    let ty = shape.ty();
    let first = b.shuffle(ty, a, x, &even[..n]);
    let second = b.shuffle(ty, a, x, &odd[..n]);
    b.binary(op, Flags::NONE, first, second)
}

/// `tbl1`: `table` a `<16 x i8>`, `index` of `shape` (`V8I8` or `V16I8`, the rows of [`NAMES`]).
fn table_lookup<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, shape: IntShape, table: Value, index: Value) -> Value {
    let wide = IntShape::V16I8.ty();
    match shape {
        IntShape::V16I8 => b.binary(Op::Swizzle, Flags::NONE, table, index),
        // Eight indices: widened to sixteen (lanes 8..16 repeat 0..8, so every widened lane is
        // an index of the call), looked up, and the low eight lanes kept.
        IntShape::V8I8 | IntShape::V4I16 | IntShape::V8I16 | IntShape::V2I32
        | IntShape::V4I32 | IntShape::V1I64 | IntShape::V2I64 => {
            const LOW: [u32; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
            const TWICE: [u32; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7];
            let widened = b.shuffle(wide, index, index, &TWICE);
            let looked = b.binary(Op::Swizzle, Flags::NONE, table, widened);
            b.shuffle(shape.ty(), looked, looked, &LOW)
        }
    }
}

/// `tbl1..=tbl4`: `tables.len()` (`1..=4`) contiguous `<16 x i8>` tables, `index` of `shape`
/// (`V8I8` or `V16I8`). Because `16 * k <= 48 <= 256 - 16`, for every `u8` index and `k in 0..4`,
/// `index.wrapping_sub(16 * k) < 16` iff `16 * k <= index < 16 * (k + 1)`, so OR-ing each slice's
/// `Swizzle` result is bit-exact across all 256 byte indices (yielding 0 for `index >= 16 * N`).
fn table_lookup_n<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, shape: IntShape, tables: &[Value], index: Value) -> Value {
    let mut acc = table_lookup(b, shape, tables[0], index);
    for (k, &table) in tables.iter().enumerate().skip(1) {
        let off_lane = b.iconst(Ty::I8, (k * 16) as u128);
        let off = b.convert(Op::Splat, Flags::NONE, shape.ty(), off_lane);
        let shifted = b.binary(Op::Sub, Flags::NONE, index, off);
        let part = table_lookup(b, shape, table, shifted);
        acc = b.binary(Op::Or, Flags::NONE, acc, part);
    }
    acc
}

/// `tbx1..=tbx4`: `default` and `index` of `shape` (`V8I8` or `V16I8`), `tables` (`1..=4`)
/// contiguous `<16 x i8>` tables. Lanes with unsigned `index < 16 * N` take `tables[index]`;
/// out-of-range lanes keep `default`.
fn table_lookup_ext_n<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    shape: IntShape,
    default: Value,
    tables: &[Value],
    index: Value,
) -> Value {
    let looked = table_lookup_n(b, shape, tables, index);
    let limit_lane = b.iconst(Ty::I8, (tables.len() * 16) as u128);
    let limit = b.convert(Op::Splat, Flags::NONE, shape.ty(), limit_lane);
    let in_range = b.icmp(IntCond::Ult, index, limit);
    b.select(Flags::NONE, in_range, looked, default)
}

/// `ushl` (`signed` false) or `sshl` (`signed` true) of `a` by `by`, both of `shape`.
fn shift<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, shape: IntShape, signed: bool, a: Value, by: Value) -> Option<Value> {
    let ty = shape.ty();
    let lane = Ty::scalar(shape.elem());
    let width = shape.width();
    let splat = |b: &mut Builder<A, S>, bits: u128| {
        let c = b.iconst(lane, bits);
        b.convert(Op::Splat, Flags::NONE, ty, c)
    };
    // The amount: the signed least significant byte of each lane of `by`.
    let amount = if shape.elem() == Scalar::I8 {
        by
    } else {
        let bytes = Ty::vector(Scalar::I8, shape.lanes())?;
        let low = b.convert(Op::Trunc, Flags::NONE, bytes, by);
        b.convert(Op::Sext, Flags::NONE, ty, low)
    };
    let zero = splat(b, 0);
    // `iconst` truncates to the lane: `-width` in two's complement.
    let (up_to, down_to) = (splat(b, u128::from(width)), splat(b, u128::from(width).wrapping_neg()));
    let left = b.binary(Op::Shl, Flags::NONE, a, amount);
    // `0 - amount`, the right shift's amount; at `-128` in an `i8` lane it wraps, but that lane
    // is past `-width` and chosen below.
    let negated = b.binary(Op::Sub, Flags::NONE, zero, amount);
    let right_op = if signed { Op::Ashr } else { Op::Lshr };
    let right = b.binary(right_op, Flags::NONE, a, negated);
    let is_left = b.icmp(IntCond::Sge, amount, zero);
    let shifted = b.select(Flags::NONE, is_left, left, right);
    // A right shift by the width or more: every bit shifted out (0), or the sign in every bit.
    let fill = if signed {
        let top = splat(b, u128::from(width - 1));
        b.binary(Op::Ashr, Flags::NONE, a, top)
    } else {
        zero
    };
    let past_right = b.icmp(IntCond::Sle, amount, down_to);
    let kept = b.select(Flags::NONE, past_right, fill, shifted);
    // A left shift by the width or more: every bit shifted out.
    let past_left = b.icmp(IntCond::Sge, amount, up_to);
    Some(b.select(Flags::NONE, past_left, zero, kept))
}

/// `sqdmulh` (`rounding == false`) or `sqrdmulh` (`rounding == true`) for 16-bit and 32-bit
/// signed lanes (`V4I16`, `V8I16`, `V2I32`, `V4I32`).
///
/// Arm A64 semantics: `sat_N(floor((2 * a * b + (rounding ? 2^(N-1) : 0)) / 2^N))`
/// = `sat_N(floor((a * b + (rounding ? 2^(N-2) : 0)) / 2^(N-1)))`.
/// Widening `a` and `b` to signed `2N`-bit (`i32` for `i16`, `i64` for `i32`), `a * b` (and
/// `a * b + 2^(N-2)`) never overflows signed `2N`-bit; after `ashr` by `N - 1`, only
/// `MIN * MIN` reaches `+2^(N-1)` and is saturated to `iN::MAX` by `smin`.
fn sqdmulh<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    shape: IntShape,
    rounding: bool,
    a: Value,
    x: Value,
) -> Value {
    let width = shape.width();
    let wide_elem = if shape.elem() == Scalar::I16 { Scalar::I32 } else { Scalar::I64 };
    let wide_lane = Ty::scalar(wide_elem);
    let wide_ty = Ty::vector(wide_elem, shape.lanes()).expect("doubled NEON lane width fits LIR vector");
    let splat_w = |b: &mut Builder<A, S>, bits: u128| {
        let c = b.iconst(wide_lane, bits);
        b.convert(Op::Splat, Flags::NONE, wide_ty, c)
    };
    let sa = b.convert(Op::Sext, Flags::NONE, wide_ty, a);
    let sx = b.convert(Op::Sext, Flags::NONE, wide_ty, x);
    let mut prod = b.binary(Op::Mul, Flags::NONE, sa, sx);
    if rounding {
        let bias = splat_w(b, 1u128 << (width - 2));
        prod = b.binary(Op::Add, Flags::NONE, prod, bias);
    }
    let sh = splat_w(b, u128::from(width - 1));
    let shifted = b.binary(Op::Ashr, Flags::NONE, prod, sh);
    let max_val = splat_w(b, (1u128 << (width - 1)) - 1);
    let sat = b.binary(Op::Smin, Flags::NONE, shifted, max_val);
    b.convert(Op::Trunc, Flags::NONE, shape.ty(), sat)
}

/// Semantics of a NEON narrowing right shift (`sqshrn`, `uqshrn`, `sqshrun`, `sqrshrn`,
/// `uqrshrn`, `sqrshrun`, `rshrn`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum NarrowShiftKind {
    /// Signed input `2W` -> signed output `W`, saturating to `[-2^(W-1), 2^(W-1)-1]`.
    SignedSat { rounding: bool },
    /// Signed input `2W` -> unsigned output `W`, saturating to `[0, 2^W-1]`.
    SignedToUnsignedSat { rounding: bool },
    /// Unsigned input `2W` -> unsigned output `W`, saturating to `[0, 2^W-1]`.
    UnsignedSat { rounding: bool },
    /// Non-saturating rounding shift right narrow (`rshrn`): low `W` bits of `floor((a + 2^(n-1)) / 2^n)`.
    RoundWrap,
}

impl NarrowShiftKind {
    fn of(func: NeonFn) -> Option<Self> {
        Some(match func {
            NeonFn::Sqshrn => Self::SignedSat { rounding: false },
            NeonFn::Sqrshrn => Self::SignedSat { rounding: true },
            NeonFn::Sqshrun => Self::SignedToUnsignedSat { rounding: false },
            NeonFn::Sqrshrun => Self::SignedToUnsignedSat { rounding: true },
            NeonFn::Uqshrn => Self::UnsignedSat { rounding: false },
            NeonFn::Uqrshrn => Self::UnsignedSat { rounding: true },
            NeonFn::Rshrn => Self::RoundWrap,
            NeonFn::Tbl1 | NeonFn::Tbl2 | NeonFn::Tbl3 | NeonFn::Tbl4
            | NeonFn::Tbx1 | NeonFn::Tbx2 | NeonFn::Tbx3 | NeonFn::Tbx4
            | NeonFn::Ushl | NeonFn::Sshl | NeonFn::Umaxp | NeonFn::Uminp
            | NeonFn::Smaxp | NeonFn::Sminp | NeonFn::Sqdmulh | NeonFn::Sqrdmulh => return None,
        })
    }
}

/// Builds a NEON narrowing right shift on either a vector (`wide_ty = <lanes x 2W>`,
/// `narrow_ty = <lanes x W>`) or a scalar (`wide_ty = I64`, `narrow_ty = I32`), for `shift` in
/// `1..=narrow_width`.
///
/// Arm A64 semantics (infinite precision):
/// `shifted = floor((element + (rounding ? 2^(shift-1) : 0)) / 2^shift)`, then saturate (unless
/// `RoundWrap`) to the narrow output range and truncate to `narrow_width` bits.
///
/// Exact overflow-free rounding identity for all integers `a` and `shift >= 1`:
/// `floor((a + 2^(shift-1)) / 2^shift) == floor(a / 2^shift) + ((a >> (shift - 1)) & 1)`.
/// Because `shift >= 1`, `floor(a / 2^shift)` leaves at least one full bit of headroom in `2W`-bit
/// arithmetic, so adding the `0`/`1` round bit never overflows either signed or unsigned `2W`.
fn narrow_shift_core<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    wide_ty: Ty,
    narrow_ty: Ty,
    narrow_width: u32,
    kind: NarrowShiftKind,
    a: Value,
    shift: u32,
) -> Value {
    debug_assert!((1..=narrow_width).contains(&shift));
    let lane_ty = wide_ty.lane();
    let konst = |b: &mut Builder<A, S>, bits: u128| {
        let c = b.iconst(lane_ty, bits);
        if wide_ty.is_vector() {
            b.convert(Op::Splat, Flags::NONE, wide_ty, c)
        } else {
            c
        }
    };
    let (signed_in, rounding) = match kind {
        NarrowShiftKind::SignedSat { rounding } | NarrowShiftKind::SignedToUnsignedSat { rounding } => (true, rounding),
        NarrowShiftKind::UnsignedSat { rounding } => (false, rounding),
        NarrowShiftKind::RoundWrap => (false, true),
    };
    let sh = konst(b, u128::from(shift));
    let shift_op = if signed_in { Op::Ashr } else { Op::Lshr };
    let mut shifted = b.binary(shift_op, Flags::NONE, a, sh);
    if rounding {
        let bit_at = if shift == 1 {
            a
        } else {
            let sh_m1 = konst(b, u128::from(shift - 1));
            b.binary(Op::Lshr, Flags::NONE, a, sh_m1)
        };
        let one = konst(b, 1);
        let round_bit = b.binary(Op::And, Flags::NONE, bit_at, one);
        shifted = b.binary(Op::Add, Flags::NONE, shifted, round_bit);
    }
    let clamped = match kind {
        NarrowShiftKind::RoundWrap => shifted,
        NarrowShiftKind::SignedSat { .. } => {
            let min_v = konst(b, (1u128 << (narrow_width - 1)).wrapping_neg());
            let max_v = konst(b, (1u128 << (narrow_width - 1)) - 1);
            let lo = b.binary(Op::Smax, Flags::NONE, shifted, min_v);
            b.binary(Op::Smin, Flags::NONE, lo, max_v)
        }
        NarrowShiftKind::SignedToUnsignedSat { .. } => {
            let zero = konst(b, 0);
            let max_v = konst(b, (1u128 << narrow_width) - 1);
            let lo = b.binary(Op::Smax, Flags::NONE, shifted, zero);
            b.binary(Op::Smin, Flags::NONE, lo, max_v)
        }
        NarrowShiftKind::UnsignedSat { .. } => {
            let max_v = konst(b, (1u128 << narrow_width) - 1);
            b.binary(Op::Umin, Flags::NONE, shifted, max_v)
        }
    };
    b.convert(Op::Trunc, Flags::NONE, narrow_ty, clamped)
}
