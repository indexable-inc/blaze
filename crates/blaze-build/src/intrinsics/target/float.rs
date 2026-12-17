//! The generic LLVM float intrinsics the library's NEON code declares, each an LIR float
//! operation applied lane by lane (INTRINSICS.md 3.3, P7b: "a generic name with an LIR op maps
//! to it").
//!
//! The pinned library declares them in `extern "llvm-intrinsic"` blocks under
//! `link_name = "llvm.<fn>.<shape>"`: stdarch `aarch64/neon/generated.rs` `vrndn_f32`
//! (`link_name = "llvm.roundeven.v2f32"`), `vrndnq_f64` (`"llvm.roundeven.v2f64"`),
//! `vabsq_f32` (`"llvm.fabs.v4f32"`), `vsqrtq_f32` (`"llvm.sqrt.v4f32"`), `vrndm*`
//! (`"llvm.floor.*"`), `vrndp*` (`"llvm.ceil.*"`), `vrnd*` (`"llvm.trunc.*"`), `vrnda*`
//! (`"llvm.round.*"`), `vrndi*` (`"llvm.nearbyint.*"`), `vrndx*` (`"llvm.rint.*"`),
//! `vminnm*`/`vmaxnm*` (`"llvm.minnum.*"`/`"llvm.maxnum.*"`), `vmin*`/`vmax*` on floats
//! (`"llvm.minimum.*"`/`"llvm.maximum.*"`), `vfma*` (`"llvm.fma.*"`).
//!
//! What each is, from LLVM's LangRef (the meaning the library's declaration asks for):
//! `llvm.roundeven` "rounds ... to the nearest integer in floating-point format, rounding
//! halfway cases to even"; `llvm.nearbyint` and `llvm.rint` round "according to the current
//! rounding mode", and Rust code runs in the default floating-point environment only (the
//! Reference, "Expressions", "Floating-point": no way to change the rounding mode is offered;
//! `core::f32::round_ties_even` is documented as this operation), so both are ties-to-even
//! here: LIR's `nearest`; `llvm.fabs`, `llvm.sqrt`, `llvm.floor`, `llvm.ceil`, `llvm.trunc`,
//! `llvm.round` ("rounding halfway cases away from zero") are LIR's `fabs`, `sqrt`, `floor`,
//! `ceil`, `ftrunc`, `fround`; `llvm.minnum`/`llvm.maxnum` (IEEE `minNum`) are `fmin_num`/
//! `fmax_num`; `llvm.minimum`/`llvm.maximum` (IEEE 754-2019, NaN propagating) are `fminimum`/
//! `fmaximum`; `llvm.copysign` is `fcopysign`; `llvm.fma` ("fused multiply-add ... without
//! intermediate rounding") is `fma`. Each is applied to every lane, as blaze builds every
//! vector operation today (intrinsics/simd.rs: "No vector register is used"); the result is
//! the same per lane.
//!
//! The shapes are the NEON ones over `f32` and `f64` ([`Shape`]); an `f16` shape (`.f16`,
//! `.v4f16`, `.v8f16`) is not in the set: it is refused by name as every other `llvm.*` name
//! outside it is (`UnknownTarget`), as the walk builds no `f16` lane yet.

use blaze_lir::{Op, Ty};

/// A generic float function of the set.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FloatFn {
    Roundeven,
    Nearbyint,
    Rint,
    Fabs,
    Sqrt,
    Floor,
    Ceil,
    Trunc,
    Round,
    Minnum,
    Maxnum,
    Minimum,
    Maximum,
    Copysign,
    Fma,
}

/// Every function, in declaration order.
pub const FNS: [FloatFn; 15] = [
    FloatFn::Roundeven,
    FloatFn::Nearbyint,
    FloatFn::Rint,
    FloatFn::Fabs,
    FloatFn::Sqrt,
    FloatFn::Floor,
    FloatFn::Ceil,
    FloatFn::Trunc,
    FloatFn::Round,
    FloatFn::Minnum,
    FloatFn::Maxnum,
    FloatFn::Minimum,
    FloatFn::Maximum,
    FloatFn::Copysign,
    FloatFn::Fma,
];

/// The type an intrinsic is overloaded at: its name's last part.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    F32,
    F64,
    V2F32,
    V4F32,
    V1F64,
    V2F64,
}

/// Every shape, in declaration order.
pub const SHAPES: [Shape; 6] = [Shape::F32, Shape::F64, Shape::V2F32, Shape::V4F32, Shape::V1F64, Shape::V2F64];

/// A call of a generic float intrinsic: the function at a shape.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FloatCall {
    pub func: FloatFn,
    pub shape: Shape,
}

impl FloatFn {
    /// The LIR operation each lane is: see the module doc for each one's meaning.
    pub fn op(self) -> Op {
        match self {
            FloatFn::Roundeven | FloatFn::Nearbyint | FloatFn::Rint => Op::Nearest,
            FloatFn::Fabs => Op::Fabs,
            FloatFn::Sqrt => Op::Sqrt,
            FloatFn::Floor => Op::Floor,
            FloatFn::Ceil => Op::Ceil,
            FloatFn::Trunc => Op::Ftrunc,
            FloatFn::Round => Op::Fround,
            FloatFn::Minnum => Op::FminNum,
            FloatFn::Maxnum => Op::FmaxNum,
            FloatFn::Minimum => Op::Fminimum,
            FloatFn::Maximum => Op::Fmaximum,
            FloatFn::Copysign => Op::Fcopysign,
            FloatFn::Fma => Op::Fma,
        }
    }

    /// How many operands it takes, each of the call's shape.
    pub fn arity(self) -> usize {
        match self {
            FloatFn::Minnum | FloatFn::Maxnum | FloatFn::Minimum | FloatFn::Maximum | FloatFn::Copysign => 2,
            FloatFn::Fma => 3,
            FloatFn::Roundeven | FloatFn::Nearbyint | FloatFn::Rint | FloatFn::Fabs | FloatFn::Sqrt
            | FloatFn::Floor | FloatFn::Ceil | FloatFn::Trunc | FloatFn::Round => 1,
        }
    }
}

impl Shape {
    /// The lane's LIR type.
    pub fn elem(self) -> Ty {
        match self {
            Shape::F32 | Shape::V2F32 | Shape::V4F32 => Ty::F32,
            Shape::F64 | Shape::V1F64 | Shape::V2F64 => Ty::F64,
        }
    }

    /// The lane's size in bytes.
    pub fn stride(self) -> u64 {
        match self {
            Shape::F32 | Shape::V2F32 | Shape::V4F32 => 4,
            Shape::F64 | Shape::V1F64 | Shape::V2F64 => 8,
        }
    }

    /// The lanes of a vector shape; `None` for a scalar one (held as one LIR scalar, not in
    /// memory).
    pub fn lanes(self) -> Option<u64> {
        match self {
            Shape::F32 | Shape::F64 => None,
            Shape::V2F32 | Shape::V2F64 => Some(2),
            Shape::V4F32 => Some(4),
            Shape::V1F64 => Some(1),
        }
    }
}

impl FloatCall {
    /// The `link_name` the library declares it by.
    pub fn link_name(self) -> &'static str {
        let &[name_f32, name_f64, name_v2f32, name_v4f32, name_v1f64, name_v2f64] = match self.func {
            FloatFn::Roundeven => &[
                "llvm.roundeven.f32", "llvm.roundeven.f64", "llvm.roundeven.v2f32",
                "llvm.roundeven.v4f32", "llvm.roundeven.v1f64", "llvm.roundeven.v2f64",
            ],
            FloatFn::Nearbyint => &[
                "llvm.nearbyint.f32", "llvm.nearbyint.f64", "llvm.nearbyint.v2f32",
                "llvm.nearbyint.v4f32", "llvm.nearbyint.v1f64", "llvm.nearbyint.v2f64",
            ],
            FloatFn::Rint => &[
                "llvm.rint.f32", "llvm.rint.f64", "llvm.rint.v2f32",
                "llvm.rint.v4f32", "llvm.rint.v1f64", "llvm.rint.v2f64",
            ],
            FloatFn::Fabs => &[
                "llvm.fabs.f32", "llvm.fabs.f64", "llvm.fabs.v2f32",
                "llvm.fabs.v4f32", "llvm.fabs.v1f64", "llvm.fabs.v2f64",
            ],
            FloatFn::Sqrt => &[
                "llvm.sqrt.f32", "llvm.sqrt.f64", "llvm.sqrt.v2f32",
                "llvm.sqrt.v4f32", "llvm.sqrt.v1f64", "llvm.sqrt.v2f64",
            ],
            FloatFn::Floor => &[
                "llvm.floor.f32", "llvm.floor.f64", "llvm.floor.v2f32",
                "llvm.floor.v4f32", "llvm.floor.v1f64", "llvm.floor.v2f64",
            ],
            FloatFn::Ceil => &[
                "llvm.ceil.f32", "llvm.ceil.f64", "llvm.ceil.v2f32",
                "llvm.ceil.v4f32", "llvm.ceil.v1f64", "llvm.ceil.v2f64",
            ],
            FloatFn::Trunc => &[
                "llvm.trunc.f32", "llvm.trunc.f64", "llvm.trunc.v2f32",
                "llvm.trunc.v4f32", "llvm.trunc.v1f64", "llvm.trunc.v2f64",
            ],
            FloatFn::Round => &[
                "llvm.round.f32", "llvm.round.f64", "llvm.round.v2f32",
                "llvm.round.v4f32", "llvm.round.v1f64", "llvm.round.v2f64",
            ],
            FloatFn::Minnum => &[
                "llvm.minnum.f32", "llvm.minnum.f64", "llvm.minnum.v2f32",
                "llvm.minnum.v4f32", "llvm.minnum.v1f64", "llvm.minnum.v2f64",
            ],
            FloatFn::Maxnum => &[
                "llvm.maxnum.f32", "llvm.maxnum.f64", "llvm.maxnum.v2f32",
                "llvm.maxnum.v4f32", "llvm.maxnum.v1f64", "llvm.maxnum.v2f64",
            ],
            FloatFn::Minimum => &[
                "llvm.minimum.f32", "llvm.minimum.f64", "llvm.minimum.v2f32",
                "llvm.minimum.v4f32", "llvm.minimum.v1f64", "llvm.minimum.v2f64",
            ],
            FloatFn::Maximum => &[
                "llvm.maximum.f32", "llvm.maximum.f64", "llvm.maximum.v2f32",
                "llvm.maximum.v4f32", "llvm.maximum.v1f64", "llvm.maximum.v2f64",
            ],
            FloatFn::Copysign => &[
                "llvm.copysign.f32", "llvm.copysign.f64", "llvm.copysign.v2f32",
                "llvm.copysign.v4f32", "llvm.copysign.v1f64", "llvm.copysign.v2f64",
            ],
            FloatFn::Fma => &[
                "llvm.fma.f32", "llvm.fma.f64", "llvm.fma.v2f32",
                "llvm.fma.v4f32", "llvm.fma.v1f64", "llvm.fma.v2f64",
            ],
        };
        match self.shape {
            Shape::F32 => name_f32,
            Shape::F64 => name_f64,
            Shape::V2F32 => name_v2f32,
            Shape::V4F32 => name_v4f32,
            Shape::V1F64 => name_v1f64,
            Shape::V2F64 => name_v2f64,
        }
    }
}

/// The generic float intrinsic whose link name is exactly `link_name`, if any.
pub fn named(link_name: &str) -> Option<FloatCall> {
    for func in FNS {
        for shape in SHAPES {
            let call = FloatCall { func, shape };
            if call.link_name() == link_name {
                return Some(call);
            }
        }
    }
    None
}
