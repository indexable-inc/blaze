//! Unified, SoA, non-recursive, explicit-allocator abstract-interpretation lattice for scalar
//! integer values in `blaze-lir`.
//!
//! Combines three tightly coupled abstract domains into one [`ValFact`] per SSA value and
//! per dominator-scoped branch refinement:
//!
//! - [`KnownBits`]: provably-`0` (`zeros`) and provably-`1` (`ones`) bit masks (bits above the
//!   value's integer width are provably `0`, matching LIR's zero-extended `u128` representation).
//! - [`ConstRange`]: unsigned inclusive interval `[lo, hi]`.
//! - `nonzero`: provably `!= 0` (synchronized with `range.lo > 0` by [`ValFact::tighten`]).
//!
//! Subsumes known-bits / XOR-range branch folding (`prop.rs`), cyclic `{0, 1}` boolean-range
//! inference (`egraph.rs`), and dominating branch upper-bound analysis (`vectorize.rs`) under
//! one deterministic, `#![forbid(unsafe_code)]`, sans-IO analysis pass.

use core::alloc::Allocator;

use blaze_own::{
    BrandedAlloc, DropWith, Erased, LinearGuard, soa,
    swap_linear,
};

use blaze_own::cap::{Soa, Vec};

use super::{
    dce::{Item, NONE, each},
    set_at, to_idx, to_u32,
};
use crate::{
    Block, BlockKind, Flags, IntCond, Op, Ty, View,
    arith::{compare, iconst_value, sext, wide_value},
    cfg::{CfgAnalysis, build_csr},
};

/// Maximum block count analyzed with full dominator + branch-refinement tracking.
/// Larger functions fall back cleanly to sound constant/local facts with empty CFG refinements.
const MAX_BLOCKS: usize = 4096;
/// Maximum number of optimistic fixpoint rounds before widening non-converged `Op::Param`s.
const MAX_ROUNDS: usize = 4;
/// Maximum stabilization rounds after widening non-converged `Op::Param`s to `unknown`.
const MAX_STABILIZE_ROUNDS: usize = 4;
/// Maximum sparse refinements stored per block or branch edge.
const MAX_EDGE_REFS: usize = 8;
/// Maximum nesting of conjunctions on an assumption or branch edge.
const MAX_COND_DEPTH: usize = 8;
/// Maximum dominator-tree refinement-bearing hops inspected during analysis.
const MAX_DOM_WALK: usize = 32;
/// Maximum expression depth re-evaluated during [`ValueInfo::fact_at`].
const MAX_EVAL_DEPTH: usize = 6;
/// Maximum expression nodes visited during a single [`ValueInfo::fact_at`] query.
const MAX_EVAL_STEPS: usize = 64;
/// Fixed stack-allocated DAG memoization capacity for bounded expression evaluation.
const MEMO_SLOTS: usize = 16;
/// Maximum incoming edge count on a merge block for multi-predecessor refinement intersection.
const MAX_MULTI_PRED_REF_EDGES: usize = 64;

#[inline]
fn to_u8(v: u32) -> u8 {
    u8::try_from(v).unwrap_or(0)
}

#[inline]
fn at<T: Copy>(slice: &[T], idx: usize, default: T) -> T {
    slice.get(idx).copied().unwrap_or(default)
}

#[inline]
const fn min_u128(a: u128, b: u128) -> u128 {
    if a < b { a } else { b }
}

#[inline]
const fn max_u128(a: u128, b: u128) -> u128 {
    if a > b { a } else { b }
}

#[inline]
const fn min_i128(a: i128, b: i128) -> i128 {
    if a < b { a } else { b }
}

#[inline]
const fn max_i128(a: i128, b: i128) -> i128 {
    if a > b { a } else { b }
}

/// Exact bit width `w` (`0..=128`) corresponding to `width_mask(w)`.
#[inline]
const fn width_of_mask(mask: u128) -> u32 {
    if mask == 0 { 0 } else { 128 - mask.leading_zeros() }
}

/// Bitmask of the valid low `width` bits (`0` for `width == 0`, `u128::MAX` for `width >= 128`).
#[inline]
pub const fn width_mask(width: u32) -> u128 {
    match width {
        0 => 0,
        1..=127 => (1u128 << width) - 1,
        128.. => u128::MAX,
    }
}

/// Scalar integer bit width of `ty`, or `0` for non-scalar-integer types.
#[inline]
pub const fn scalar_int_width(ty: Ty, ptr_bits: u32) -> u32 {
    if ty.is_scalar() && ty.is_int() { ty.bits(ptr_bits) } else { 0 }
}

#[inline]
const fn signed_min(width: u32) -> i128 {
    match width {
        0 => 0,
        1..=127 => -(1i128 << (width - 1)),
        128.. => i128::MIN,
    }
}

#[inline]
const fn signed_max(width: u32) -> i128 {
    match width {
        0 => 0,
        1..=127 => (1i128 << (width - 1)) - 1,
        128.. => i128::MAX,
    }
}

/// Mask of bits within `0..width` guaranteed `0` in every unsigned integer `x <=u max_val`.
#[inline]
const fn hi_mask_for_max(max_val: u128, width: u32, wmask: u128) -> u128 {
    if max_val == 0 {
        return wmask;
    }
    let used_bits = 128 - max_val.leading_zeros();
    if used_bits >= width {
        0
    } else {
        wmask & !width_mask(used_bits)
    }
}

/// Per-bit abstract state for a scalar integer value.
///
/// Invariant for any reachable scalar integer of width `w` (`mask = width_mask(w)`):
/// - `(zeros & ones) == 0`
/// - `ones & !mask == 0`
/// - `zeros | mask == u128::MAX` (every bit `>= w` is provably `0` in LIR's `u128` encoding)
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct KnownBits {
    /// Bits provably equal to `0` (including all bits above the value's width).
    pub zeros: u128,
    /// Bits provably equal to `1` (bits above the value's width are `0`).
    pub ones: u128,
}

impl KnownBits {
    /// Completely unknown `u128` bit pattern (used for non-integer / out-of-range queries).
    pub const UNKNOWN_ANY: Self = Self { zeros: 0, ones: 0 };

    /// Unknown scalar integer of bitmask `mask` (`zeros = !mask`, `ones = 0`).
    /// For `mask == 0`, returns [`Self::UNKNOWN_ANY`] so non-integers never look like `0`.
    #[inline]
    pub const fn unknown(mask: u128) -> Self {
        if mask == 0 {
            Self::UNKNOWN_ANY
        } else {
            Self { zeros: !mask, ones: 0 }
        }
    }

    /// Exact constant `c & mask`.
    #[inline]
    pub const fn constant(c: u128, mask: u128) -> Self {
        if mask == 0 {
            Self::UNKNOWN_ANY
        } else {
            let v = c & mask;
            Self { zeros: !v, ones: v }
        }
    }

    /// Whether `zeros` and `ones` do not contradict each other.
    #[inline]
    pub const fn is_consistent(self) -> bool {
        (self.zeros & self.ones) == 0
    }

    /// CFG join (intersection of knowledge): keeps only bits known identically on both paths.
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        Self { zeros: self.zeros & other.zeros, ones: self.ones & other.ones }
    }

    /// Same-path conjunction (union of knowledge): returns `None` on contradiction.
    #[inline]
    pub const fn join_refine(self, other: Self) -> Option<Self> {
        let zeros = self.zeros | other.zeros;
        let ones = self.ones | other.ones;
        if (zeros & ones) != 0 {
            None
        } else {
            Some(Self { zeros, ones })
        }
    }

    /// `true` when at least one bit is provably `1`.
    #[inline]
    pub const fn is_nonzero(self) -> bool {
        self.is_consistent() && self.ones != 0
    }

    /// `true` when every bit above bit `0` is provably `0` (so the value is in `{0, 1}`).
    #[inline]
    pub const fn is_bool_01(self) -> bool {
        self.is_consistent() && (!self.zeros) <= 1
    }

    /// Exact constant value when every bit is known.
    #[inline]
    pub const fn is_constant(self) -> Option<u128> {
        if (self.zeros ^ self.ones) == u128::MAX {
            Some(self.ones)
        } else {
            None
        }
    }

    /// `true` when concrete value `v` satisfies every known zero and one bit.
    #[inline]
    pub const fn contains(self, v: u128) -> bool {
        (v & self.ones) == self.ones && (v & self.zeros) == 0
    }
}

/// Unsigned inclusive integer range `[lo, hi]` (`lo <= hi <= mask`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConstRange {
    pub lo: u128,
    pub hi: u128,
}

impl Default for ConstRange {
    #[inline]
    fn default() -> Self {
        Self { lo: 0, hi: u128::MAX }
    }
}

impl ConstRange {
    /// Full unsigned range `[0, mask]`.
    #[inline]
    pub const fn full(mask: u128) -> Self {
        Self { lo: 0, hi: mask }
    }

    /// Singleton range `[c, c]`.
    #[inline]
    pub const fn constant(c: u128) -> Self {
        Self { lo: c, hi: c }
    }

    /// CFG join: smallest range enclosing both `self` and `other`.
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        Self { lo: min_u128(self.lo, other.lo), hi: max_u128(self.hi, other.hi) }
    }

    /// Same-path conjunction: intersection `[max(lo), min(hi)]`, or `None` if empty.
    #[inline]
    pub const fn refine(self, other: Self) -> Option<Self> {
        let lo = max_u128(self.lo, other.lo);
        let hi = min_u128(self.hi, other.hi);
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    /// Exact constant value when `lo == hi`.
    #[inline]
    pub const fn is_constant(self) -> Option<u128> {
        if self.lo == self.hi { Some(self.lo) } else { None }
    }

    /// `true` when `lo <= v <= hi`.
    #[inline]
    pub const fn contains(self, v: u128) -> bool {
        v >= self.lo && v <= self.hi
    }
}

/// Signed inclusive integer range `[lo, hi]` (`signed_min(w) <= lo <= hi <= signed_max(w)`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SignedRange {
    pub lo: i128,
    pub hi: i128,
}

impl Default for SignedRange {
    #[inline]
    fn default() -> Self {
        Self { lo: i128::MIN, hi: i128::MAX }
    }
}

impl SignedRange {
    /// Full signed range `[signed_min(width), signed_max(width)]`.
    #[inline]
    pub const fn full(width: u32) -> Self {
        if width == 0 {
            Self { lo: i128::MIN, hi: i128::MAX }
        } else {
            Self { lo: signed_min(width), hi: signed_max(width) }
        }
    }

    /// Singleton signed range `[c, c]`.
    #[inline]
    pub const fn constant(c: i128) -> Self {
        Self { lo: c, hi: c }
    }

    /// CFG join: smallest signed range enclosing both `self` and `other`.
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        Self { lo: min_i128(self.lo, other.lo), hi: max_i128(self.hi, other.hi) }
    }

    /// Same-path conjunction: intersection `[max(lo), min(hi)]`, or `None` if empty.
    #[inline]
    pub const fn refine(self, other: Self) -> Option<Self> {
        let lo = max_i128(self.lo, other.lo);
        let hi = min_i128(self.hi, other.hi);
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    /// `true` when `lo <= v <= hi`.
    #[inline]
    pub const fn contains(self, v: i128) -> bool {
        v >= self.lo && v <= self.hi
    }
}

/// Combined abstract fact for a scalar integer value: [`KnownBits`], unsigned [`ConstRange`],
/// signed [`SignedRange`], and provable non-zeroness, kept mutually consistent by [`ValFact::tighten`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValFact {
    pub bits: KnownBits,
    pub range: ConstRange,
    pub srange: SignedRange,
    pub nonzero: bool,
    width: u32,
}

impl Default for ValFact {
    #[inline]
    fn default() -> Self {
        Self::UNKNOWN_ANY
    }
}

impl ValFact {
    /// Top fact for non-scalar-integer values (never claims `nonzero`, `bool_01`, or `max_u64`).
    pub const UNKNOWN_ANY: Self = Self {
        bits: KnownBits::UNKNOWN_ANY,
        range: ConstRange { lo: 0, hi: u128::MAX },
        srange: SignedRange { lo: i128::MIN, hi: i128::MAX },
        nonzero: false,
        width: 0,
    };

    /// Internal constructor from unsigned components, cross-tightened to `mask`.
    #[inline]
    const fn from_parts(bits: KnownBits, range: ConstRange, nonzero: bool, mask: u128) -> Self {
        let w = width_of_mask(mask);
        Self { bits, range, srange: SignedRange::full(w), nonzero, width: w }.tighten(mask)
    }

    /// Unknown scalar integer of bitmask `mask`.
    #[inline]
    pub const fn unknown(mask: u128) -> Self {
        if mask == 0 {
            Self::UNKNOWN_ANY
        } else {
            let w = width_of_mask(mask);
            Self {
                bits: KnownBits::unknown(mask),
                range: ConstRange::full(mask),
                srange: SignedRange::full(w),
                nonzero: false,
                width: w,
            }
        }
    }

    /// Exact constant `c & mask`.
    #[inline]
    pub const fn constant(c: u128, mask: u128) -> Self {
        if mask == 0 {
            Self::UNKNOWN_ANY
        } else {
            let w = width_of_mask(mask);
            let v = c & mask;
            Self {
                bits: KnownBits::constant(v, mask),
                range: ConstRange::constant(v),
                srange: SignedRange::constant(sext(v, w)),
                nonzero: v != 0,
                width: w,
            }
        }
    }

    /// Fact derived purely from `KnownBits`, cross-tightened to `mask`.
    #[inline]
    pub const fn from_bits(bits: KnownBits, mask: u128) -> Self {
        if mask == 0 {
            Self::UNKNOWN_ANY
        } else {
            Self::from_parts(bits, ConstRange::full(mask), bits.ones != 0, mask)
        }
    }

    /// Fact derived purely from an unsigned range `[lo, hi]`, cross-tightened to `mask`.
    #[inline]
    pub const fn from_range(lo: u128, hi: u128, mask: u128) -> Self {
        if mask == 0 || lo > hi {
            Self::unknown(mask)
        } else {
            Self::from_parts(
                KnownBits::unknown(mask),
                ConstRange { lo, hi: min_u128(hi, mask) },
                lo > 0,
                mask,
            )
        }
    }

    /// Fact derived purely from a signed range `[lo, hi]`, cross-tightened to `mask`.
    #[inline]
    pub const fn from_signed_range(lo: i128, hi: i128, mask: u128) -> Self {
        if mask == 0 || lo > hi {
            Self::unknown(mask)
        } else {
            let w = width_of_mask(mask);
            let smin = signed_min(w);
            let smax = signed_max(w);
            let clo = max_i128(lo, smin);
            let chi = min_i128(hi, smax);
            if clo > chi {
                Self::unknown(mask)
            } else {
                Self {
                    bits: KnownBits::unknown(mask),
                    range: ConstRange::full(mask),
                    srange: SignedRange { lo: clo, hi: chi },
                    nonzero: clo > 0 || chi < 0,
                    width: w,
                }
                .tighten(mask)
            }
        }
    }

    /// Fact stating only `value != 0`, cross-tightened to `mask`.
    #[inline]
    pub const fn from_nonzero(mask: u128) -> Self {
        if mask == 0 {
            Self::UNKNOWN_ANY
        } else {
            Self::from_parts(KnownBits::unknown(mask), ConstRange { lo: 1, hi: mask }, true, mask)
        }
    }

    /// Cross-tightens `bits`, `range`, `srange`, and `nonzero` for an integer of bitmask `mask`.
    ///
    /// Guarantees:
    /// - `(bits.zeros & bits.ones) == 0`
    /// - `range.lo <= range.hi <= mask`
    /// - `signed_min(w) <= srange.lo <= srange.hi <= signed_max(w)`
    /// - `range.lo >= bits.ones` and `range.hi <= (mask & !bits.zeros)`
    /// - common high-bit prefix of `range.lo` and `range.hi` reflected in `bits`
    /// - `nonzero == (range.lo > 0)`
    #[inline]
    pub const fn tighten(self, mask: u128) -> Self {
        if mask == 0 {
            return Self::UNKNOWN_ANY;
        }
        let w = width_of_mask(mask);
        let smin = signed_min(w);
        let smax = signed_max(w);
        let sign_bit = 1u128 << (w - 1);

        let mut zeros = self.bits.zeros | !mask;
        let mut ones = self.bits.ones & mask;
        if (zeros & ones) != 0 {
            zeros = !mask;
            ones = 0;
        }

        let mut lo = self.range.lo;
        let mut hi = min_u128(self.range.hi, mask);
        if lo > hi {
            lo = ones;
            hi = mask & !zeros;
        }

        let mut slo = max_i128(self.srange.lo, smin);
        let mut shi = min_i128(self.srange.hi, smax);
        if slo > shi {
            slo = smin;
            shi = smax;
        }

        // Cross-tighten `srange` -> `bits` & `range` when `srange` does not straddle zero.
        if slo >= 0 {
            let cand_zeros = zeros | sign_bit;
            if (cand_zeros & ones) == 0 {
                zeros = cand_zeros;
            }
            let u_lo = u128::from_ne_bytes(slo.to_ne_bytes()) & mask;
            let u_hi = u128::from_ne_bytes(shi.to_ne_bytes()) & mask;
            let nlo = max_u128(lo, u_lo);
            let nhi = min_u128(hi, u_hi);
            if nlo <= nhi {
                lo = nlo;
                hi = nhi;
            }
        } else if shi < 0 {
            let cand_ones = ones | sign_bit;
            if (zeros & cand_ones) == 0 {
                ones = cand_ones;
            }
            let u_lo = u128::from_ne_bytes(slo.to_ne_bytes()) & mask;
            let u_hi = u128::from_ne_bytes(shi.to_ne_bytes()) & mask;
            let nlo = max_u128(lo, u_lo);
            let nhi = min_u128(hi, u_hi);
            if nlo <= nhi {
                lo = nlo;
                hi = nhi;
            }
        }

        let nz = self.nonzero || ones != 0 || lo > 0 || slo > 0 || shi < 0;
        let nz_lo = if nz && lo == 0 { 1 } else { lo };
        let tight_lo = max_u128(nz_lo, ones);
        let tight_hi = min_u128(hi, mask & !zeros);

        if tight_lo <= tight_hi {
            lo = tight_lo;
            hi = tight_hi;
        } else {
            // Contradiction between bits and range (unreachable path): preserve the valid
            // bit-derived interval so all lattice invariants remain intact.
            lo = ones;
            hi = mask & !zeros;
        }

        if lo == hi {
            let c = lo & mask;
            zeros = !c;
            ones = c;
            let sc = sext(c, w);
            slo = sc;
            shi = sc;
        } else {
            let diff = lo ^ hi;
            let diff_bits = 128 - diff.leading_zeros();
            if diff_bits < 128 {
                let common_mask = !((1u128 << diff_bits) - 1);
                let cand_zeros = zeros | ((!lo) & common_mask);
                let cand_ones = ones | (lo & common_mask);
                if (cand_zeros & cand_ones) == 0 {
                    zeros = cand_zeros;
                    ones = cand_ones;
                }
            }
            if hi < sign_bit || lo >= sign_bit {
                let u_slo = sext(lo, w);
                let u_shi = sext(hi, w);
                let nslo = max_i128(slo, u_slo);
                let nshi = min_i128(shi, u_shi);
                if nslo <= nshi {
                    slo = nslo;
                    shi = nshi;
                } else {
                    slo = u_slo;
                    shi = u_shi;
                }
            }
        }

        if slo == shi {
            let c = u128::from_ne_bytes(slo.to_ne_bytes()) & mask;
            if (c & ones) == ones && (c & zeros) == 0 {
                lo = c;
                hi = c;
                zeros = !c;
                ones = c;
            }
        }

        let nonzero = ones != 0 || lo > 0;
        Self {
            bits: KnownBits { zeros, ones },
            range: ConstRange { lo, hi },
            srange: SignedRange { lo: slo, hi: shi },
            nonzero,
            width: w,
        }
    }

    /// CFG join (union of concrete value sets).
    #[inline]
    pub const fn meet(self, other: Self, mask: u128) -> Self {
        if mask == 0 {
            return Self::UNKNOWN_ANY;
        }
        Self {
            bits: self.bits.meet(other.bits),
            range: self.range.meet(other.range),
            srange: self.srange.meet(other.srange),
            nonzero: self.nonzero && other.nonzero,
            width: width_of_mask(mask),
        }
        .tighten(mask)
    }

    /// Same-path conjunction (intersection of concrete value sets).
    /// On contradiction (dead/unreachable path), keeps `self` tightened so invariants hold.
    #[inline]
    pub const fn refine(self, other: Self, mask: u128) -> Self {
        if mask == 0 {
            return Self::UNKNOWN_ANY;
        }
        let Some(bits) = self.bits.join_refine(other.bits) else {
            return self.tighten(mask);
        };
        let Some(range) = self.range.refine(other.range) else {
            return self.tighten(mask);
        };
        let Some(srange) = self.srange.refine(other.srange) else {
            return self.tighten(mask);
        };
        let nz = self.nonzero || other.nonzero || bits.ones != 0 || range.lo > 0 || srange.lo > 0 || srange.hi < 0;
        let lo = max_u128(if nz && range.lo == 0 { 1 } else { range.lo }, bits.ones);
        let hi = min_u128(range.hi, mask & !bits.zeros);
        if lo > hi {
            return self.tighten(mask);
        }
        Self { bits, range: ConstRange { lo, hi }, srange, nonzero: nz, width: width_of_mask(mask) }.tighten(mask)
    }

    /// `true` when this fact carries no information beyond the type's width `mask`.
    #[inline]
    pub const fn is_unknown(self, mask: u128) -> bool {
        if mask == 0 {
            return true;
        }
        let w = width_of_mask(mask);
        self.bits.ones == 0
            && (self.bits.zeros & mask) == 0
            && self.range.lo == 0
            && self.range.hi >= mask
            && self.srange.lo <= signed_min(w)
            && self.srange.hi >= signed_max(w)
            && !self.nonzero
    }

    /// `true` when the value is provably in `{0, 1}`.
    #[inline]
    pub const fn is_bool_01(self) -> bool {
        self.bits.is_bool_01() || self.range.hi <= 1
    }

    /// `true` when the value is provably `!= 0`.
    #[inline]
    pub const fn is_nonzero(self) -> bool {
        self.nonzero || self.bits.is_nonzero() || self.range.lo > 0
    }

    /// Exact constant value if pinned to one integer.
    #[inline]
    pub const fn is_constant(self) -> Option<u128> {
        self.range.is_constant()
    }

    /// Provable unsigned `u64` upper bound, if `range.hi` fits in `u64`.
    #[inline]
    pub fn max_u64(self) -> Option<u64> {
        u64::try_from(self.range.hi).ok()
    }

    /// `true` when concrete value `v` satisfies every constraint in `self`.
    #[inline]
    pub const fn contains(self, v: u128) -> bool {
        let s_ok = if self.width == 0 || self.width > 128 {
            true
        } else {
            self.srange.contains(sext(v, self.width))
        };
        self.range.contains(v) && self.bits.contains(v) && (!self.nonzero || v != 0) && s_ok
    }
}

// Expression decoding and evaluation share the same exhaustive opcode partition.
enum Transfer {
    Overflow(ExprKind, ExprKind),
    Opaque, Count, Project, Freeze, Not, Zext, Sext, Trunc, And, Or, Xor,
    Shl, Lshr, Ashr, Add, Sub, Mul, Udiv, Urem, Umin, Umax, UaddSat, UsubSat, Select, Icmp,
}

fn transfer(op: Op) -> Transfer {
    match op {
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
        | Op::Uninit | Op::Neg | Op::Sdiv | Op::Srem | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi
        | Op::SaddSat | Op::SsubSat | Op::Smin | Op::Smax
        | Op::Bswap | Op::Bitrev
        | Op::Fcmp | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast
        | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
        | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc
        | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose
        | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr
        | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
        | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract
        | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr
        | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd
        | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore
        | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm
        | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return
        | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall
        | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier
        | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery
        | Op::DynAlloca | Op::StackSave | Op::StackRestore => Transfer::Opaque,
        Op::Clz | Op::Ctz | Op::Popcnt => Transfer::Count,
        Op::SaddOverflow => Transfer::Overflow(ExprKind::Add, ExprKind::SaddOverflowFlag),
        Op::UaddOverflow => Transfer::Overflow(ExprKind::Add, ExprKind::UaddOverflowFlag),
        Op::SsubOverflow => Transfer::Overflow(ExprKind::Sub, ExprKind::SsubOverflowFlag),
        Op::UsubOverflow => Transfer::Overflow(ExprKind::Sub, ExprKind::UsubOverflowFlag),
        Op::SmulOverflow => Transfer::Overflow(ExprKind::Mul, ExprKind::SmulOverflowFlag),
        Op::UmulOverflow => Transfer::Overflow(ExprKind::Mul, ExprKind::UmulOverflowFlag),
        Op::Project => Transfer::Project,
        Op::Freeze => Transfer::Freeze,
        Op::Not => Transfer::Not,
        Op::Zext => Transfer::Zext,
        Op::Sext => Transfer::Sext,
        Op::Trunc => Transfer::Trunc,
        Op::And => Transfer::And,
        Op::Or => Transfer::Or,
        Op::Xor => Transfer::Xor,
        Op::Shl => Transfer::Shl,
        Op::Lshr => Transfer::Lshr,
        Op::Ashr => Transfer::Ashr,
        Op::Add => Transfer::Add,
        Op::Sub => Transfer::Sub,
        Op::Mul => Transfer::Mul,
        Op::Udiv => Transfer::Udiv,
        Op::Urem => Transfer::Urem,
        Op::Umin => Transfer::Umin,
        Op::Umax => Transfer::Umax,
        Op::UaddSat => Transfer::UaddSat,
        Op::UsubSat => Transfer::UsubSat,
        Op::Select => Transfer::Select,
        Op::Icmp => Transfer::Icmp,
    }
}

// Only these transfers participate in backward branch refinement.
enum Refine {
    Other, Freeze, Not, Zext, Sext, Trunc, And, Xor, Lshr, Add, Sub, Icmp,
}

fn refinement(op: Op) -> Refine {
    match transfer(op) {
        Transfer::Freeze => Refine::Freeze,
        Transfer::Not => Refine::Not,
        Transfer::Zext => Refine::Zext,
        Transfer::Sext => Refine::Sext,
        Transfer::Trunc => Refine::Trunc,
        Transfer::And => Refine::And,
        Transfer::Xor => Refine::Xor,
        Transfer::Lshr => Refine::Lshr,
        Transfer::Add => Refine::Add,
        Transfer::Sub => Refine::Sub,
        Transfer::Icmp => Refine::Icmp,
        Transfer::Overflow(..) | Transfer::Opaque | Transfer::Count | Transfer::Project | Transfer::Shl | Transfer::Ashr
        | Transfer::Mul | Transfer::Udiv | Transfer::Urem | Transfer::Umin | Transfer::Umax
        | Transfer::UaddSat | Transfer::UsubSat | Transfer::Select | Transfer::Or => Refine::Other,
    }
}

/// Soundly evaluates a scalar integer [`Op`] on already-evaluated operand facts.
///
/// - `width`: bit width of the result (`1..=128`).
/// - `src_width`: bit width of the source operand for `Zext`/`Sext`/`Trunc`/`Icmp` (equals
///   `width` for same-width ops).
/// - `cond`: condition fact for `Op::Select`, `None` otherwise.
pub fn eval_op_fact(
    op: Op,
    width: u32,
    src_width: u32,
    a: ValFact,
    b: ValFact,
    cond: Option<ValFact>,
) -> ValFact {
    if !(1..=128).contains(&width) {
        return ValFact::UNKNOWN_ANY;
    }
    let m = width_mask(width);
    match transfer(op) {
        Transfer::Freeze => a.tighten(m),
        Transfer::Not => eval_not(a, m),
        Transfer::Zext => eval_zext(a, src_width, width),
        Transfer::Sext => eval_sext(a, src_width, width),
        Transfer::Trunc => eval_trunc(a, width),
        Transfer::And => eval_and(a, b, m),
        Transfer::Or => eval_or(a, b, m),
        Transfer::Xor => eval_xor(a, b, m),
        Transfer::Shl => eval_shl(a, b, width, m),
        Transfer::Lshr => eval_lshr(a, b, width, m),
        Transfer::Ashr => eval_ashr(a, b, width, m),
        Transfer::Add => eval_add(a, b, m),
        Transfer::Sub => eval_sub(a, b, m),
        Transfer::Mul => eval_mul(a, b, width, m),
        Transfer::Udiv => eval_udiv(a, b, m),
        Transfer::Urem => eval_urem(a, b, m),
        Transfer::Umin => eval_umin(a, b, m),
        Transfer::Umax => eval_umax(a, b, m),
        Transfer::UaddSat => eval_uadd_sat(a, b, m),
        Transfer::UsubSat => eval_usub_sat(a, b, m),
        Transfer::Select => {
            if let Some(cv) = cond.and_then(ValFact::is_constant) {
                if (cv & 1) != 0 {
                    return a.tighten(m);
                }
                return b.tighten(m);
            }
            a.meet(b, m)
        }
        Transfer::Icmp => ValFact::unknown(1),
        Transfer::Count => ValFact::from_range(0, u128::from(width), m),
        Transfer::Overflow(..) | Transfer::Opaque | Transfer::Project => ValFact::unknown(m),
    }
}

#[inline]
const fn eval_not(a: ValFact, m: u128) -> ValFact {
    let lo = m.saturating_sub(min_u128(a.range.hi, m));
    let hi = m.saturating_sub(min_u128(a.range.lo, m));
    let bits = KnownBits { zeros: (a.bits.ones & m) | !m, ones: a.bits.zeros & m };
    ValFact::from_parts(bits, ConstRange { lo, hi }, lo > 0, m)
}

#[inline]
const fn eval_zext(a: ValFact, from_w: u32, to_w: u32) -> ValFact {
    let dst_m = width_mask(to_w);
    if from_w == 0 || from_w > to_w || dst_m == 0 {
        return ValFact::unknown(dst_m);
    }
    let src_m = width_mask(from_w);
    let a = a.tighten(src_m);
    let bits = KnownBits { zeros: a.bits.zeros | !src_m, ones: a.bits.ones & src_m };
    let lo = min_u128(a.range.lo, src_m);
    let hi = min_u128(a.range.hi, src_m);
    ValFact::from_parts(bits, ConstRange { lo, hi }, a.nonzero, dst_m)
}

#[inline]
const fn eval_sext(a: ValFact, from_w: u32, to_w: u32) -> ValFact {
    let dst_m = width_mask(to_w);
    if from_w == 0 || from_w > to_w || dst_m == 0 {
        return ValFact::unknown(dst_m);
    }
    let src_m = width_mask(from_w);
    let a = a.tighten(src_m);
    let sign_bit = 1u128 << (from_w - 1);
    let ext_mask = dst_m & !src_m;
    if (a.bits.zeros & sign_bit) != 0 {
        eval_zext(a, from_w, to_w)
    } else if (a.bits.ones & sign_bit) != 0 {
        let bits = KnownBits {
            zeros: (a.bits.zeros & src_m) | !dst_m,
            ones: (a.bits.ones & src_m) | ext_mask,
        };
        let lo = (a.range.lo & src_m) | ext_mask;
        let hi = (a.range.hi & src_m) | ext_mask;
        ValFact { bits, range: ConstRange { lo, hi }, srange: a.srange, nonzero: true, width: to_w }
            .tighten(dst_m)
    } else {
        let bits = KnownBits {
            zeros: (a.bits.zeros & src_m) | !dst_m,
            ones: a.bits.ones & src_m,
        };
        ValFact {
            bits,
            range: ConstRange::full(dst_m),
            srange: a.srange,
            nonzero: a.nonzero,
            width: to_w,
        }
        .tighten(dst_m)
    }
}

#[inline]
const fn eval_trunc(a: ValFact, to_w: u32) -> ValFact {
    let dst_m = width_mask(to_w);
    if dst_m == 0 {
        return ValFact::UNKNOWN_ANY;
    }
    let bits = KnownBits { zeros: (a.bits.zeros & dst_m) | !dst_m, ones: a.bits.ones & dst_m };
    let range = if a.range.hi <= dst_m {
        a.range
    } else if to_w < 128 && (a.range.lo >> to_w) == (a.range.hi >> to_w) {
        ConstRange { lo: a.range.lo & dst_m, hi: a.range.hi & dst_m }
    } else {
        ConstRange::full(dst_m)
    };
    let srange = if a.srange.lo >= signed_min(to_w) && a.srange.hi <= signed_max(to_w) {
        a.srange
    } else {
        SignedRange::full(to_w)
    };
    let nonzero = (a.range.hi <= dst_m && a.nonzero) || srange.lo > 0 || srange.hi < 0;
    ValFact { bits, range, srange, nonzero, width: to_w }.tighten(dst_m)
}

#[inline]
const fn eval_and(a: ValFact, b: ValFact, m: u128) -> ValFact {
    let bits = KnownBits {
        zeros: a.bits.zeros | b.bits.zeros | !m,
        ones: a.bits.ones & b.bits.ones & m,
    };
    let hi = min_u128(a.range.hi, b.range.hi);
    ValFact::from_parts(bits, ConstRange { lo: bits.ones, hi: min_u128(hi, m) }, bits.ones != 0, m)
}

#[inline]
const fn eval_or(a: ValFact, b: ValFact, m: u128) -> ValFact {
    let bits = KnownBits {
        zeros: (a.bits.zeros & b.bits.zeros) | !m,
        ones: (a.bits.ones | b.bits.ones) & m,
    };
    let lo = max_u128(a.range.lo, b.range.lo);
    let hi = min_u128(a.range.hi.saturating_add(b.range.hi), m);
    ValFact::from_parts(bits, ConstRange { lo, hi }, a.nonzero || b.nonzero, m)
}

#[inline]
const fn eval_xor(a: ValFact, b: ValFact, m: u128) -> ValFact {
    let zeros = ((a.bits.zeros & b.bits.zeros) | (a.bits.ones & b.bits.ones)) | !m;
    let ones = ((a.bits.zeros & b.bits.ones) | (a.bits.ones & b.bits.zeros)) & m;
    let hi = min_u128(a.range.hi.saturating_add(b.range.hi), m);
    let disjoint_ranges = a.range.hi < b.range.lo
        || b.range.hi < a.range.lo
        || a.srange.hi < b.srange.lo
        || b.srange.hi < a.srange.lo;
    ValFact::from_parts(KnownBits { zeros, ones }, ConstRange { lo: 0, hi }, disjoint_ranges, m)
}

#[inline]
fn eval_shl(a: ValFact, shift: ValFact, width: u32, m: u128) -> ValFact {
    if let Some(sc) = shift.is_constant() {
        let amount = u32::try_from(sc % u128::from(width)).unwrap_or(0);
        if amount == 0 {
            return a.tighten(m);
        }
        let low_zeros = width_mask(amount);
        let zeros = ((a.bits.zeros << amount) | low_zeros) | !m;
        let ones = (a.bits.ones << amount) & m;
        let no_overflow = a.range.hi <= (m >> amount);
        let range = if no_overflow {
            ConstRange { lo: a.range.lo << amount, hi: a.range.hi << amount }
        } else {
            ConstRange::full(m)
        };
        let nonzero = no_overflow && a.nonzero;
        return ValFact::from_parts(KnownBits { zeros, ones }, range, nonzero, m);
    }
    // Non-constant shift guaranteed `< width` still inserts at least `shift.range.lo` low zeros.
    if shift.range.hi < u128::from(width) && shift.range.lo > 0 {
        let min_sh = u32::try_from(shift.range.lo).unwrap_or(0).min(width);
        let zeros = width_mask(min_sh) | !m;
        return ValFact::from_parts(KnownBits { zeros, ones: 0 }, ConstRange::full(m), false, m);
    }
    ValFact::unknown(m)
}

#[inline]
fn eval_lshr(a: ValFact, shift: ValFact, width: u32, m: u128) -> ValFact {
    if let Some(sc) = shift.is_constant() {
        let amount = u32::try_from(sc % u128::from(width)).unwrap_or(0);
        if amount == 0 {
            return a.tighten(m);
        }
        let hi_zeros = !width_mask(width - amount);
        let zeros = (a.bits.zeros >> amount) | hi_zeros;
        let ones = (a.bits.ones >> amount) & m;
        let range = ConstRange { lo: a.range.lo >> amount, hi: a.range.hi >> amount };
        return ValFact::from_parts(KnownBits { zeros, ones }, range, range.lo > 0, m);
    }
    // Logical right shift by any amount never increases an unsigned integer.
    ValFact::from_range(0, min_u128(a.range.hi, m), m)
}

#[inline]
fn eval_ashr(a: ValFact, shift: ValFact, width: u32, m: u128) -> ValFact {
    let a = a.tighten(m);
    let Some(sc) = shift.is_constant() else {
        return ValFact::unknown(m);
    };
    let amount = u32::try_from(sc % u128::from(width)).unwrap_or(0);
    if amount == 0 {
        return a.tighten(m);
    }
    let sign_bit = 1u128 << (width - 1);
    let fill_mask = m & !width_mask(width - amount);
    let mut zeros = ((a.bits.zeros & m) >> amount) | !m;
    let mut ones = ((a.bits.ones & m) >> amount) & m;
    let range = if (a.bits.zeros & sign_bit) != 0 {
        zeros |= fill_mask;
        ConstRange { lo: a.range.lo >> amount, hi: a.range.hi >> amount }
    } else if (a.bits.ones & sign_bit) != 0 {
        ones |= fill_mask;
        ConstRange {
            lo: (a.range.lo >> amount) | fill_mask,
            hi: (a.range.hi >> amount) | fill_mask,
        }
    } else {
        ConstRange::full(m)
    };
    let srange = SignedRange { lo: a.srange.lo >> amount, hi: a.srange.hi >> amount };
    ValFact { bits: KnownBits { zeros, ones }, range, srange, nonzero: range.lo > 0, width }
        .tighten(m)
}

#[inline]
const fn eval_add(a: ValFact, b: ValFact, m: u128) -> ValFact {
    let w = width_of_mask(m);
    let a = a.tighten(m);
    let b = b.tighten(m);
    let a_min = a.bits.ones & m;
    let a_max = m & !a.bits.zeros;
    let b_min = b.bits.ones & m;
    let b_max = m & !b.bits.zeros;

    let sum_min = a_min.wrapping_add(b_min);
    let sum_max = a_max.wrapping_add(b_max);
    let carry_min = a_min ^ b_min ^ sum_min;
    let carry_max = a_max ^ b_max ^ sum_max;

    let a_known = (a.bits.zeros | a.bits.ones) & m;
    let b_known = (b.bits.zeros | b.bits.ones) & m;
    let known = a_known & b_known & !(carry_min ^ carry_max) & m;

    let ones = sum_min & known;
    let zeros = ((!sum_min) & known) | !m;

    let range = match a.range.hi.checked_add(b.range.hi) {
        Some(hi_sum) if hi_sum <= m => ConstRange { lo: a.range.lo + b.range.lo, hi: hi_sum },
        Some(_) | None => ConstRange::full(m),
    };
    let (smin, smax) = (signed_min(w), signed_max(w));
    let srange = match (a.srange.lo.checked_add(b.srange.lo), a.srange.hi.checked_add(b.srange.hi)) {
        (Some(slo), Some(shi)) if slo >= smin && shi <= smax => SignedRange { lo: slo, hi: shi },
        (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) | (None, None) => SignedRange::full(w),
    };
    ValFact { bits: KnownBits { zeros, ones }, range, srange, nonzero: range.lo > 0, width: w }
        .tighten(m)
}

#[inline]
const fn eval_sub(a: ValFact, b: ValFact, m: u128) -> ValFact {
    let w = width_of_mask(m);
    let a = a.tighten(m);
    let b = b.tighten(m);
    // `a - b = a + (!b) + 1 (mod 2^w)`, using the exact dual carry-in bounds.
    let a_min = a.bits.ones & m;
    let a_max = m & !a.bits.zeros;
    let nb_min = b.bits.zeros & m;
    let nb_max = m & !b.bits.ones;

    let diff_min = a_min.wrapping_add(nb_min).wrapping_add(1);
    let diff_max = a_max.wrapping_add(nb_max).wrapping_add(1);
    let carry_min = a_min ^ nb_min ^ diff_min;
    let carry_max = a_max ^ nb_max ^ diff_max;

    let a_known = (a.bits.zeros | a.bits.ones) & m;
    let b_known = (b.bits.zeros | b.bits.ones) & m;
    let known = a_known & b_known & !(carry_min ^ carry_max) & m;

    let ones = diff_min & known;
    let zeros = ((!diff_min) & known) | !m;

    let range = if a.range.lo >= b.range.hi {
        ConstRange { lo: a.range.lo - b.range.hi, hi: a.range.hi - b.range.lo }
    } else {
        ConstRange::full(m)
    };
    let (smin, smax) = (signed_min(w), signed_max(w));
    let srange = match (a.srange.lo.checked_sub(b.srange.hi), a.srange.hi.checked_sub(b.srange.lo)) {
        (Some(slo), Some(shi)) if slo >= smin && shi <= smax => SignedRange { lo: slo, hi: shi },
        (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) | (None, None) => SignedRange::full(w),
    };
    ValFact { bits: KnownBits { zeros, ones }, range, srange, nonzero: range.lo > 0, width: w }
        .tighten(m)
}

#[inline]
const fn eval_mul(a: ValFact, b: ValFact, width: u32, m: u128) -> ValFact {
    if let (Some(ca), Some(cb)) = (a.is_constant(), b.is_constant()) {
        return ValFact::constant(ca.wrapping_mul(cb), m);
    }
    let tz_a = min_u32((!a.bits.zeros).trailing_zeros(), width);
    let tz_b = min_u32((!b.bits.zeros).trailing_zeros(), width);
    let tz = min_u32(tz_a.saturating_add(tz_b), width);
    let zeros = width_mask(tz) | !m;
    let ones = if (a.bits.ones & 1) != 0 && (b.bits.ones & 1) != 0 { 1 } else { 0 };
    let range = match a.range.hi.checked_mul(b.range.hi) {
        Some(hi_prod) if hi_prod <= m => ConstRange { lo: a.range.lo * b.range.lo, hi: hi_prod },
        Some(_) | None => ConstRange::full(m),
    };
    ValFact::from_parts(KnownBits { zeros, ones }, range, range.lo > 0, m)
}

#[inline]
const fn min_u32(a: u32, b: u32) -> u32 {
    if a < b { a } else { b }
}

#[inline]
const fn eval_udiv(a: ValFact, b: ValFact, m: u128) -> ValFact {
    // Non-trapping execution requires `b >= 1`.
    let hi = if b.range.lo > 0 { a.range.hi / b.range.lo } else { a.range.hi };
    let lo = if b.range.hi > 0 { a.range.lo / b.range.hi } else { 0 };
    ValFact::from_range(lo, min_u128(hi, m), m)
}

#[inline]
const fn eval_urem(a: ValFact, b: ValFact, m: u128) -> ValFact {
    // Non-trapping execution requires `b >= 1`, so `a % b <= min(a, b - 1)`.
    let hi = if b.range.hi > 0 {
        min_u128(a.range.hi, b.range.hi - 1)
    } else {
        a.range.hi
    };
    ValFact::from_range(0, min_u128(hi, m), m)
}

#[inline]
const fn eval_umin(a: ValFact, b: ValFact, m: u128) -> ValFact {
    let bits = a.bits.meet(b.bits);
    let range = ConstRange { lo: min_u128(a.range.lo, b.range.lo), hi: min_u128(a.range.hi, b.range.hi) };
    ValFact::from_parts(bits, range, a.nonzero && b.nonzero, m)
}

#[inline]
const fn eval_umax(a: ValFact, b: ValFact, m: u128) -> ValFact {
    let bits = a.bits.meet(b.bits);
    let range = ConstRange { lo: max_u128(a.range.lo, b.range.lo), hi: max_u128(a.range.hi, b.range.hi) };
    ValFact::from_parts(bits, range, a.nonzero || b.nonzero, m)
}

#[inline]
const fn eval_uadd_sat(a: ValFact, b: ValFact, m: u128) -> ValFact {
    let lo = min_u128(a.range.lo.saturating_add(b.range.lo), m);
    let hi = min_u128(a.range.hi.saturating_add(b.range.hi), m);
    ValFact::from_range(lo, hi, m)
}

#[inline]
const fn eval_usub_sat(a: ValFact, b: ValFact, m: u128) -> ValFact {
    let lo = a.range.lo.saturating_sub(b.range.hi);
    let hi = a.range.hi.saturating_sub(b.range.lo);
    ValFact::from_range(lo, min_u128(hi, m), m)
}

/// Tightening can clamp ranges and replace the stored width. Check the original
/// facts first so that this normalization cannot hide a width mismatch.
fn overflow_operands(width: u32, a: ValFact, b: ValFact) -> Option<(ValFact, ValFact)> {
    if !(1..=128).contains(&width) {
        return None;
    }
    let m = width_mask(width);
    let min = signed_min(width);
    let max = signed_max(width);
    let valid = |fact: &ValFact| {
        fact.width == width
            && fact.range.lo <= fact.range.hi
            && fact.range.hi <= m
            && min <= fact.srange.lo
            && fact.srange.lo <= fact.srange.hi
            && fact.srange.hi <= max
    };
    if !valid(&a) || !valid(&b) {
        return None;
    }
    let a = a.tighten(m);
    let b = b.tighten(m);
    (valid(&a) && valid(&b)).then_some((a, b))
}

/// Evaluates the overflow bit (`i1`) of `Op::SaddOverflow(a, b)` (`signed == true`) or
/// `Op::UaddOverflow(a, b)` (`signed == false`) on scalar integer facts of bit width `width`.
///
/// Returns `Some(false)` when `[lo, hi] + step` cannot overflow `[MIN, MAX]`, `Some(true)`
/// when every concrete pair overflows, and `None` otherwise.
pub fn eval_add_overflow_flag(signed: bool, width: u32, a: ValFact, b: ValFact) -> Option<bool> {
    let (a, b) = overflow_operands(width, a, b)?;
    if signed {
        let smin = signed_min(width);
        let smax = signed_max(width);
        let lo_sum = a.srange.lo.checked_add(b.srange.lo);
        let hi_sum = a.srange.hi.checked_add(b.srange.hi);
        if matches!((lo_sum, hi_sum), (Some(lo), Some(hi)) if lo >= smin && hi <= smax) {
            return Some(false);
        }
        let always_pos_ov = match lo_sum {
            Some(lo) => lo > smax,
            None => a.srange.lo > 0 && b.srange.lo > 0,
        };
        let always_neg_ov = match hi_sum {
            Some(hi) => hi < smin,
            None => a.srange.hi < 0 && b.srange.hi < 0,
        };
        if always_pos_ov || always_neg_ov {
            return Some(true);
        }
        None
    } else {
        let m = width_mask(width);
        if a.range.hi.checked_add(b.range.hi).is_some_and(|hi| hi <= m) {
            return Some(false);
        }
        let always_ov = match a.range.lo.checked_add(b.range.lo) {
            Some(lo_sum) => lo_sum > m,
            None => true,
        };
        if always_ov {
            return Some(true);
        }
        None
    }
}

/// Subtraction is increasing in the left argument and decreasing in the right.
pub fn eval_sub_overflow_flag(signed: bool, width: u32, a: ValFact, b: ValFact) -> Option<bool> {
    let (a, b) = overflow_operands(width, a, b)?;
    if !signed {
        if a.range.lo >= b.range.hi {
            return Some(false);
        }
        return (a.range.hi < b.range.lo).then_some(true);
    }

    let min = signed_min(width);
    let max = signed_max(width);
    let lo = a.srange.lo.checked_sub(b.srange.hi);
    let hi = a.srange.hi.checked_sub(b.srange.lo);
    if matches!((lo, hi), (Some(l), Some(h)) if l >= min && h <= max) {
        return Some(false);
    }
    // A failed i128 subtraction can exceed MAX only with a negative subtrahend,
    // and can fall below MIN only with a positive one.
    let above = lo.map_or(b.srange.hi < 0, |l| l > max);
    let below = hi.map_or(b.srange.lo > 0, |h| h < min);
    (above || below).then_some(true)
}

/// Multiplication attains both extrema at corners of the operand rectangle.
pub fn eval_mul_overflow_flag(signed: bool, width: u32, a: ValFact, b: ValFact) -> Option<bool> {
    let (a, b) = overflow_operands(width, a, b)?;
    if !signed {
        let m = width_mask(width);
        if a.range.hi.checked_mul(b.range.hi).is_some_and(|p| p <= m) {
            return Some(false);
        }
        return a.range.lo.checked_mul(b.range.lo).is_none_or(|p| p > m).then_some(true);
    }

    let min = signed_min(width);
    let max = signed_max(width);
    let mut any_fit = false;
    let mut all_fit = true;
    for x in [a.srange.lo, a.srange.hi] {
        for y in [b.srange.lo, b.srange.hi] {
            let fits = x.checked_mul(y).is_some_and(|p| min <= p && p <= max);
            any_fit |= fits;
            all_fit &= fits;
        }
    }
    if all_fit {
        return Some(false);
    }
    // Excluding zero fixes each operand's sign. All out-of-range products
    // then lie beyond the same endpoint, even if checked_mul returned None.
    (!any_fit && !a.srange.contains(0) && !b.srange.contains(0)).then_some(true)
}

/// Returns a constant overflow bit only when all represented pairs agree.
pub fn eval_overflow_flag(op: Op, width: u32, a: ValFact, b: ValFact) -> Option<bool> {
    match op {
        Op::SaddOverflow | Op::UaddOverflow => eval_add_overflow_flag(op == Op::SaddOverflow, width, a, b),
        Op::SsubOverflow | Op::UsubOverflow => eval_sub_overflow_flag(op == Op::SsubOverflow, width, a, b),
        Op::SmulOverflow | Op::UmulOverflow => eval_mul_overflow_flag(op == Op::SmulOverflow, width, a, b),
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
        | Op::Uninit | Op::Neg | Op::Sdiv | Op::Srem | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi
        | Op::SaddSat | Op::SsubSat | Op::Smin | Op::Smax | Op::Bswap | Op::Bitrev | Op::Fcmp | Op::Fpext
        | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub
        | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum
        | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest
        | Op::Fround | Op::Fma | Op::Fmuladd | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose
        | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr
        | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset
        | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat
        | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd
        | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax
        | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad
        | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic
        | Op::Asm | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
        | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect
        | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast
        | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample
        | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore | Op::Clz | Op::Ctz | Op::Popcnt
        | Op::Project | Op::Freeze | Op::Not | Op::Zext | Op::Sext | Op::Trunc | Op::And | Op::Or | Op::Xor
        | Op::Shl | Op::Lshr | Op::Ashr | Op::Add | Op::Sub | Op::Mul | Op::Udiv | Op::Urem | Op::Umin
        | Op::Umax | Op::UaddSat | Op::UsubSat | Op::Select | Op::Icmp => None,
    }
}

/// Scalar bounds implied by a comparison with a constant on the right.
pub(super) fn constant_refinement(cond: IntCond, c: u128, w: u32) -> Option<ValFact> {
    if !(1..=128).contains(&w) {
        return None;
    }
    let wmask = width_mask(w);
    let smin = signed_min(w);
    let smax = signed_max(w);
    let sc = sext(c, w);
    match cond {
        IntCond::Eq => Some(ValFact::constant(c, wmask)),
        IntCond::Ne => {
            if c == 0 {
                Some(ValFact::from_nonzero(wmask))
            } else if c == wmask && wmask > 0 {
                Some(ValFact::from_range(0, wmask - 1, wmask))
            } else if sc == smin && smin < smax {
                Some(ValFact::from_signed_range(smin + 1, smax, wmask))
            } else if sc == smax && smin < smax {
                Some(ValFact::from_signed_range(smin, smax - 1, wmask))
            } else {
                None
            }
        }
        IntCond::Ult if c > 0 => Some(ValFact::from_range(0, c - 1, wmask)),
        IntCond::Ule => Some(ValFact::from_range(0, c, wmask)),
        IntCond::Ugt if c < wmask => Some(ValFact::from_range(c + 1, wmask, wmask)),
        IntCond::Uge => Some(ValFact::from_range(c, wmask, wmask)),
        IntCond::Slt if sc > smin => Some(ValFact::from_signed_range(smin, sc - 1, wmask)),
        IntCond::Sle => Some(ValFact::from_signed_range(smin, sc, wmask)),
        IntCond::Sgt if sc < smax => Some(ValFact::from_signed_range(sc + 1, smax, wmask)),
        IntCond::Sge => Some(ValFact::from_signed_range(sc, smax, wmask)),
        IntCond::Ult | IntCond::Ugt | IntCond::Slt | IntCond::Sgt => None,
    }
}

/// Evaluates `icmp(cond, a, b)` on scalar integer facts of bit width `width`.
/// Returns `Some(true)` / `Some(false)` only when provably constant across all concrete inputs.
pub fn eval_icmp_facts(cond: IntCond, width: u32, a: ValFact, b: ValFact) -> Option<bool> {
    if !(1..=128).contains(&width) {
        return None;
    }
    let m = width_mask(width);
    let a = a.tighten(m);
    let b = b.tighten(m);

    if let (Some(ca), Some(cb)) = (a.is_constant(), b.is_constant()) {
        return Some(compare(cond, ca, cb, width));
    }

    let bits_disjoint = (a.bits.ones & b.bits.zeros) != 0 || (a.bits.zeros & b.bits.ones) != 0;
    let ranges_disjoint = a.range.hi < b.range.lo
        || b.range.hi < a.range.lo
        || a.srange.hi < b.srange.lo
        || b.srange.hi < a.srange.lo;
    let must_ne = bits_disjoint || ranges_disjoint;

    match cond {
        IntCond::Eq => must_ne.then_some(false),
        IntCond::Ne => must_ne.then_some(true),
        IntCond::Ult => {
            if a.range.hi < b.range.lo {
                Some(true)
            } else if a.range.lo >= b.range.hi {
                Some(false)
            } else {
                None
            }
        }
        IntCond::Ule => {
            if a.range.hi <= b.range.lo {
                Some(true)
            } else if a.range.lo > b.range.hi {
                Some(false)
            } else {
                None
            }
        }
        IntCond::Ugt => {
            if a.range.lo > b.range.hi {
                Some(true)
            } else if a.range.hi <= b.range.lo {
                Some(false)
            } else {
                None
            }
        }
        IntCond::Uge => {
            if a.range.lo >= b.range.hi {
                Some(true)
            } else if a.range.hi < b.range.lo {
                Some(false)
            } else {
                None
            }
        }
        IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => {
            let (a_lo, a_hi) = (a.srange.lo, a.srange.hi);
            let (b_lo, b_hi) = (b.srange.lo, b.srange.hi);
            match cond {
                IntCond::Slt => {
                    if a_hi < b_lo {
                        Some(true)
                    } else if a_lo >= b_hi {
                        Some(false)
                    } else {
                        None
                    }
                }
                IntCond::Sle => {
                    if a_hi <= b_lo {
                        Some(true)
                    } else if a_lo > b_hi {
                        Some(false)
                    } else {
                        None
                    }
                }
                IntCond::Sgt => {
                    if a_lo > b_hi {
                        Some(true)
                    } else if a_hi <= b_lo {
                        Some(false)
                    } else {
                        None
                    }
                }
                IntCond::Sge => {
                    if a_lo >= b_hi {
                        Some(true)
                    } else if a_hi < b_lo {
                        Some(false)
                    } else {
                        None
                    }
                }
                IntCond::Eq | IntCond::Ne | IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge => None,
            }
        }
    }
}

/// Compact tag describing an instruction's local expression for bounded re-evaluation in
/// [`ValueInfo::fact_at`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ExprKind {
    None,
    Freeze,
    Not,
    Zext,
    Sext,
    Trunc,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
    Add,
    Sub,
    Mul,
    Udiv,
    Urem,
    Umin,
    Umax,
    UaddSat,
    UsubSat,
    Select,
    Icmp(IntCond),
    /// Overflow bit (`Project(SaddOverflow(a, b), 1)`).
    SaddOverflowFlag,
    /// Overflow bit (`Project(UaddOverflow(a, b), 1)`).
    UaddOverflowFlag,
    SsubOverflowFlag,
    UsubOverflowFlag,
    SmulOverflowFlag,
    UmulOverflowFlag,
    /// Acyclic 1- or 2-predecessor block parameter (`op0`, optional `op1`).
    AcyclicParam,
}

impl ExprKind {
    #[inline]
    const fn to_op(self) -> Op {
        match self {
            ExprKind::Freeze => Op::Freeze,
            ExprKind::Not => Op::Not,
            ExprKind::Zext => Op::Zext,
            ExprKind::Sext => Op::Sext,
            ExprKind::Trunc => Op::Trunc,
            ExprKind::And => Op::And,
            ExprKind::Or => Op::Or,
            ExprKind::Xor => Op::Xor,
            ExprKind::Shl => Op::Shl,
            ExprKind::Lshr => Op::Lshr,
            ExprKind::Ashr => Op::Ashr,
            ExprKind::Add => Op::Add,
            ExprKind::Sub => Op::Sub,
            ExprKind::Mul => Op::Mul,
            ExprKind::Udiv => Op::Udiv,
            ExprKind::Urem => Op::Urem,
            ExprKind::Umin => Op::Umin,
            ExprKind::Umax => Op::Umax,
            ExprKind::UaddSat => Op::UaddSat,
            ExprKind::UsubSat => Op::UsubSat,
            ExprKind::Select => Op::Select,
            ExprKind::Icmp(_) => Op::Icmp,
            ExprKind::SaddOverflowFlag => Op::SaddOverflow,
            ExprKind::UaddOverflowFlag => Op::UaddOverflow,
            ExprKind::SsubOverflowFlag => Op::SsubOverflow,
            ExprKind::UsubOverflowFlag => Op::UsubOverflow,
            ExprKind::SmulOverflowFlag => Op::SmulOverflow,
            ExprKind::UmulOverflowFlag => Op::UmulOverflow,
            ExprKind::None | ExprKind::AcyclicParam => Op::Param,
        }
    }
}

/// One sparse refinement entry `(val, fact)` stored in per-block scratch buffers during analysis.
#[derive(Clone, Copy, PartialEq, Eq)]
struct RefEntry {
    val: u32,
    fact: ValFact,
}

/// Inverted value-indexed refinement entry ordered by dominator DFS entry time `tin`.
///
/// `fact` is pre-accumulated along the virtual dominator chain of its value (`parent_rel`),
/// so a single binary search plus ancestor jump yields the exact combined refinement at any block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ValRefEntry {
    tin: u32,
    tout: u32,
    parent_rel: u32,
    jump_rel: u32,
    jump_len: u32,
    fact: ValFact,
}

impl ValRefEntry {
    const EMPTY: Self = Self {
        tin: NONE, tout: 0, parent_rel: NONE, jump_rel: NONE, jump_len: 0, fact: ValFact::UNKNOWN_ANY,
    };
}

/// Fixed-capacity stack table of refinements holding along one edge or block entry.
#[derive(Clone, Copy, PartialEq, Eq)]
struct EdgeRefinements {
    items: [RefEntry; MAX_EDGE_REFS],
    len: usize,
}

impl EdgeRefinements {
    const EMPTY_ENTRY: RefEntry = RefEntry { val: NONE, fact: ValFact::UNKNOWN_ANY };

    #[inline]
    const fn empty() -> Self {
        Self { items: [Self::EMPTY_ENTRY; MAX_EDGE_REFS], len: 0 }
    }

    #[inline]
    const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn entries(&self) -> &[RefEntry] {
        self.items.get(..self.len).unwrap_or(&[])
    }

    fn push(&mut self, val: u32, fact: ValFact, mask: u128) {
        if val == NONE || mask == 0 || fact.is_unknown(mask) {
            return;
        }
        for i in 0..self.len {
            if let Some(slot) = self.items.get_mut(i).filter(|slot| slot.val == val) {
                slot.fact = slot.fact.refine(fact, mask);
                return;
            }
        }
        if self.len < MAX_EDGE_REFS {
            set_at(&mut self.items, self.len, RefEntry { val, fact });
            self.len += 1;
        }
    }

    #[inline]
    fn get(&self, val: u32) -> Option<ValFact> {
        for entry in self.entries() {
            if entry.val == val {
                return Some(entry.fact);
            }
        }
        None
    }
}

#[derive(Clone, Copy)]
struct InEdge {
    pred: u32,
    ordinal: u32,
    args_start: u32,
}

/// Compact reachable CFG, dominators with O(1) Euler-tour timestamps, and incoming plain edges.
#[blaze::linear]
struct CompactCfg<'c, 'id> {
    brand: core::marker::PhantomData<&'id mut &'id ()>,
    rpo: &'c [u32],
    idom: &'c [u32],
    dom_tins: &'c [u32],
    dom_touts: &'c [u32],
    dom_preorder: Vec<u32>,
    in_start: Vec<u32>,
    in_edges: Vec<InEdge>,
    targets_only: Vec<bool>,
}

impl<'c, 'id> CompactCfg<'c, 'id> {
    fn build<A: Allocator>(
        view: &View<'_>,
        inner: &'c CfgAnalysis<A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        let blocks = view.blocks();

        let mut in_start = LinearGuard::new(
            with alloc = scratch_alloc { Vec::from_elem(0u32, blocks + 1) },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        let mut targets_only = LinearGuard::new(
            with alloc = scratch_alloc { Vec::from_elem(true, blocks) },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        set_at(targets_only.as_mut_slice(), 0, false);
        for b in 0..blocks {
            let is_landing = view
                .block_kinds
                .get(b)
                .copied()
                .and_then(BlockKind::from_byte)
                .map_or(true, BlockKind::is_landing);
            if is_landing {
                set_at(targets_only.as_mut_slice(), b, false);
            }
        }

        let dummy = InEdge { pred: 0, ordinal: NONE, args_start: 0 };
        let mut in_edges = LinearGuard::new(
            Vec::new(),
            move |v: Vec<InEdge>| with alloc = scratch_alloc { v.free() },
        );
        build_csr::<InEdge, Vec<InEdge>>(
            in_start.as_mut_slice(),
            &mut *in_edges,
            |v, n| with alloc = scratch_alloc { v.resize(n, dummy); },
            |emit| {
                for &pred in &inner.rpo {
                    each(view, view.terminator(Block(pred)), |item| {
                        if let Item::Edge(edge) = item {
                            let to = to_idx(edge.block);
                            if to >= blocks {
                                return;
                            }
                            if let Some((start, _)) = edge.args.filter(|&(_, argc)| {
                                argc == view.params(Block(edge.block)).len()
                            }) {
                                emit(to, InEdge { pred, ordinal: edge.ordinal, args_start: to_u32(start) });
                            } else {
                                set_at(targets_only.as_mut_slice(), to, false);
                            }
                        }
                    });
                }
            },
        );

        let mut dom_preorder = LinearGuard::new(
            if inner.dom_settled && blocks > 0 {
                with alloc = scratch_alloc { Vec::from_elem(NONE, inner.rpo.len()) }
            } else {
                Vec::new()
            },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        if inner.dom_settled && blocks > 0 {
            for &b in inner.rpo.iter() {
                let t = inner.dom_tin(b);
                if t != NONE {
                    set_at(dom_preorder.as_mut_slice(), to_idx(t), b);
                }
            }
        }

        Self {
            brand: core::marker::PhantomData,
            rpo: inner.rpo.as_slice(),
            idom: inner.idom.as_slice(),
            dom_tins: inner.dom_tins(),
            dom_touts: inner.dom_touts(),
            dom_preorder: LinearGuard::dismiss(dom_preorder),
            in_start: LinearGuard::dismiss(in_start),
            in_edges: LinearGuard::dismiss(in_edges),
            targets_only: LinearGuard::dismiss(targets_only),
        }
    }

    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        let Self { dom_preorder, in_start, in_edges, targets_only, .. } = self;
        let _targets = LinearGuard::new(targets_only, move |v: Vec<_>| with alloc = scratch_alloc { v.free() });
        let _edges = LinearGuard::new(in_edges, move |v: Vec<_>| with alloc = scratch_alloc { v.free() });
        let _start = LinearGuard::new(in_start, move |v: Vec<_>| with alloc = scratch_alloc { v.free() });
        with alloc = scratch_alloc { dom_preorder.free(); }
    }

    #[inline]
    fn incoming_of(&self, b: u32) -> &[InEdge] {
        let idx = to_idx(b);
        let s = to_idx(at(&self.in_start, idx, 0));
        let e = to_idx(at(&self.in_start, idx + 1, 0));
        self.in_edges.get(s..e).unwrap_or(&[])
    }

    /// O(1) dominance test: `true` when reachable block `anc` dominates reachable block `b`.
    #[inline]
    fn is_dom(&self, b: u32, anc: u32) -> bool {
        let ai = to_idx(anc);
        let bi = to_idx(b);
        let ta = at(self.dom_tins, ai, NONE);
        let tb = at(self.dom_tins, bi, NONE);
        if ta == NONE || tb == NONE {
            return false;
        }
        let oa = at(self.dom_touts, ai, 0);
        let ob = at(self.dom_touts, bi, NONE);
        ta <= tb && ob <= oa
    }
}

impl<'a, 'c, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CompactCfg<'c, 'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Reads an integer constant from `Op::Iconst` or `Op::IconstWide`.
#[inline]
fn read_iconst(view: &View<'_>, inst: usize) -> Option<(u128, u32)> {
    if inst >= view.len() {
        return None;
    }
    let ty = Ty(at(view.tys, inst, 0));
    let width = scalar_int_width(ty, view.head.ptr_bits);
    if width == 0 {
        return None;
    }
    if view.op(inst) == Op::Iconst {
        Some((iconst_value(at(view.data, inst, 0), width), width))
    } else if view.op(inst) == Op::IconstWide {
        let start = to_idx(at(view.data, inst, 0));
        let n = to_idx(ty.const_words());
        let words = view.extra.get(start..start.saturating_add(n))?;
        Some((wide_value(words, width), width))
    } else {
        None
    }
}

/// Extracts compact SoA expression columns for one instruction.
fn extract_expr(view: &View<'_>, inst: usize, width: u32) -> (ExprKind, u32, u32, u32) {
    if width == 0 || inst >= view.len() {
        return (ExprKind::None, NONE, NONE, NONE);
    }
    let op = view.op(inst);
    let unary = |kind| (kind, at(view.data, inst, NONE), NONE, NONE);
    let binary = |kind| {
        let pos = to_idx(at(view.data, inst, 0));
        (kind, at(view.extra, pos, NONE), at(view.extra, pos.saturating_add(1), NONE), NONE)
    };
    match transfer(op) {
        Transfer::Freeze => unary(ExprKind::Freeze),
        Transfer::Not => unary(ExprKind::Not),
        Transfer::Zext => unary(ExprKind::Zext),
        Transfer::Sext => unary(ExprKind::Sext),
        Transfer::Trunc => unary(ExprKind::Trunc),
        Transfer::And => binary(ExprKind::And),
        Transfer::Or => binary(ExprKind::Or),
        Transfer::Xor => binary(ExprKind::Xor),
        Transfer::Shl => binary(ExprKind::Shl),
        Transfer::Lshr => binary(ExprKind::Lshr),
        Transfer::Ashr => binary(ExprKind::Ashr),
        Transfer::Add => binary(ExprKind::Add),
        Transfer::Sub => binary(ExprKind::Sub),
        Transfer::Mul => binary(ExprKind::Mul),
        Transfer::Udiv => binary(ExprKind::Udiv),
        Transfer::Urem => binary(ExprKind::Urem),
        Transfer::Umin => binary(ExprKind::Umin),
        Transfer::Umax => binary(ExprKind::Umax),
        Transfer::UaddSat => binary(ExprKind::UaddSat),
        Transfer::UsubSat => binary(ExprKind::UsubSat),
        Transfer::Select => {
            let pos = to_idx(at(view.data, inst, 0));
            let cond = at(view.extra, pos, NONE);
            let t = at(view.extra, pos.saturating_add(1), NONE);
            let f = at(view.extra, pos.saturating_add(2), NONE);
            (ExprKind::Select, t, f, cond)
        }
        Transfer::Icmp if view.flags(inst) == Flags::NONE => {
            let pos = to_idx(at(view.data, inst, 0));
            let Some(ic) = IntCond::from_word(at(view.extra, pos, u32::MAX)) else {
                return (ExprKind::None, NONE, NONE, NONE);
            };
            let lhs = at(view.extra, pos.saturating_add(1), NONE);
            let rhs = at(view.extra, pos.saturating_add(2), NONE);
            (ExprKind::Icmp(ic), lhs, rhs, NONE)
        }
        Transfer::Project if view.flags(inst) == Flags::NONE => {
            let pos = to_idx(at(view.data, inst, 0));
            let pair = at(view.extra, pos, NONE);
            let field = at(view.extra, pos.saturating_add(1), u32::MAX);
            let pi = to_idx(pair);
            if pi >= view.len() || view.flags(pi) != Flags::NONE {
                return (ExprKind::None, NONE, NONE, NONE);
            }
            let Transfer::Overflow(value, flag) = transfer(view.op(pi)) else {
                return (ExprKind::None, NONE, NONE, NONE);
            };
            let ppos = to_idx(at(view.data, pi, 0));
            let a = at(view.extra, ppos, NONE);
            let b = at(view.extra, ppos.saturating_add(1), NONE);
            let aw = scalar_int_width(Ty(at(view.tys, to_idx(a), 0)), view.head.ptr_bits);
            let bw = scalar_int_width(Ty(at(view.tys, to_idx(b), 0)), view.head.ptr_bits);
            if aw == 0 || aw != bw {
                return (ExprKind::None, NONE, NONE, NONE);
            }
            match field {
                0 if aw == width => (value, a, b, NONE),
                1 if width == 1 => (flag, a, b, NONE),
                0 | 1 | 2.. => (ExprKind::None, NONE, NONE, NONE),
            }
        }
        Transfer::Overflow(..) | Transfer::Opaque | Transfer::Count | Transfer::Icmp | Transfer::Project => {
            (ExprKind::None, NONE, NONE, NONE)
        }
    }
}

soa! {
    unmanaged
    /// Per-instruction facts, scalar integer widths, stability, compact expression operands, and
    /// defining block packed into one single-slab SoA.
    #[derive(Clone, Copy, Debug)]
    struct InstExprRow, InstExprSoa, InstExprRef {
        base_fact: ValFact => base_facts / base_facts_mut,
        op0: u32 => op0s / op0s_mut,
        op1: u32 => op1s / op1s_mut,
        op2: u32 => op2s / op2s_mut,
        owner: u32 => owners / owners_mut,
        expr_kind: ExprKind => expr_kinds / expr_kinds_mut,
        width: u8 => widths / widths_mut,
        stable: bool => stables / stables_mut,
    }
}

soa! {
    unmanaged
    /// Per-block dominator Euler-tour timestamps and nearest-refinement dominator in one SoA slab.
    #[derive(Clone, Copy, Debug)]
    struct BlockDomRow, BlockDomSoa, BlockDomRef {
        dom_tin: u32 => dom_tins / dom_tins_mut,
        dom_tout: u32 => dom_touts / dom_touts_mut,
        nearest_ref_dom: u32 => nearest_ref_doms / nearest_ref_doms_mut,
    }
}

const INST_VISITED: u8 = 1 << 0;
const INST_WIDENED: u8 = 1 << 1;
const INST_PARAM_CHANGED: u8 = 1 << 2;

soa! {
    unmanaged
    /// Per-instruction scratch state during [`ValueInfo::analyze`] (visited/widened/param_changed
    /// flags + refinement stamp in one SoA slab).
    #[derive(Clone, Copy, Debug)]
    struct AnalyzeInstRow, AnalyzeInstSoa, AnalyzeInstRef {
        ref_stamp: u32 => ref_stamps / ref_stamps_mut,
        flags: u8 => flags / flags_mut,
    }
}

const BLK_COMPUTED: u8 = 1 << 0;

soa! {
    unmanaged
    /// Per-block scratch refinement spans & nearest-dominator links during [`ValueInfo::analyze`].
    #[derive(Clone, Copy, Debug)]
    struct AnalyzeBlockRow, AnalyzeBlockSoa, AnalyzeBlockRef {
        cur_span: (u32, u32) => cur_spans / cur_spans_mut,
        cur_nearest_ref_dom: u32 => cur_nearest_ref_doms / cur_nearest_ref_doms_mut,
        next_span: (u32, u32) => next_spans / next_spans_mut,
        next_nearest_ref_dom: u32 => next_nearest_ref_doms / next_nearest_ref_doms_mut,
        flags: u8 => flags / flags_mut,
        assume_span: (u32, u32) => assume_spans / assume_spans_mut,
    }
}

/// Unified, SoA, dominator-scoped abstract-interpretation results for one LIR function.
///
/// Memory is `O(insts + blocks + sparse_refinements)`. Every query is non-recursive, bounded,
/// and deterministic:
/// - `dominates`: O(1) via dominator-tree DFS Euler-tour timestamps (`dom_tin` / `dom_tout`).
/// - `dom_ref`: O(1) reject via `has_ref` bitset, else O(log K) virtual dom-tree lookup over
///   value-indexed inverted CSR `val_ref_off` / `val_ref_entries`.
/// - `fact_at`: O(1) `nearest_ref_dom` early-stop + fixed 16-slot stack DAG memo.
///
/// Stores zero allocator (`#[blaze::linear]`): tear down with [`ValueInfo::free`] or
/// [`DropWith::drop_with`] using the matching `&BrandedAlloc<'id, A>`.
#[blaze::linear]
pub struct ValueInfo<'id> {
    inst_count: usize,
    block_count: usize,
    /// Per-instruction global sound facts, scalar widths, stability, expression columns, and owner.
    insts: InstExprSoa<'id>,
    /// Per-block dominator Euler-tour timestamps and nearest-refinement dominator (empty if skipped).
    block_dom: BlockDomSoa<'id>,
    /// Bitset over instructions: bit `v` is set iff `v` has at least one refinement.
    has_ref: Vec<u64>,
    /// Inverted CSR offsets keyed by instruction id (`inst_count + 1`, or empty if no refs).
    val_ref_off: Vec<u32>,
    /// Inverted refinement entries grouped by `val`, sorted by ascending `tin`.
    val_ref_entries: Vec<ValRefEntry>,
    /// Deterministic analysis work counter for complexity regression tests.
    #[cfg(test)]
    analyze_work: u64,
}

impl core::fmt::Debug for ValueInfo<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mut d = f.debug_struct("ValueInfo");
        d.field("inst_count", &self.inst_count)
            .field("block_count", &self.block_count)
            .field("insts", &self.insts)
            .field("block_dom", &self.block_dom)
            .field("has_ref", &self.has_ref.as_slice())
            .field("val_ref_off", &self.val_ref_off.as_slice())
            .field("val_ref_entries", &self.val_ref_entries.as_slice());
        #[cfg(test)]
        d.field("analyze_work", &self.analyze_work);
        d.finish()
    }
}

/// Fixed 16-slot stack-allocated DAG memoization table for [`eval_expr_at`] (zero heap alloc).
struct EvalMemo {
    keys: [u32; MEMO_SLOTS],
    vals: [ValFact; MEMO_SLOTS],
    len: usize,
}

impl EvalMemo {
    #[inline]
    const fn new() -> Self {
        Self { keys: [NONE; MEMO_SLOTS], vals: [ValFact::UNKNOWN_ANY; MEMO_SLOTS], len: 0 }
    }

    #[inline]
    fn get(&self, key: u32) -> Option<ValFact> {
        for i in 0..self.len {
            if at(&self.keys, i, NONE) == key {
                return Some(at(&self.vals, i, ValFact::UNKNOWN_ANY));
            }
        }
        None
    }

    #[inline]
    fn insert(&mut self, key: u32, val: ValFact) {
        if key == NONE || self.len >= MEMO_SLOTS {
            return;
        }
        for i in 0..self.len {
            if at(&self.keys, i, NONE) == key {
                set_at(&mut self.vals, i, val);
                return;
            }
        }
        set_at(&mut self.keys, self.len, key);
        set_at(&mut self.vals, self.len, val);
        self.len += 1;
    }
}

/// Stack frame for iterative bounded-depth expression re-evaluation.
#[derive(Clone, Copy)]
struct EvalFrame {
    inst: u32,
    kind: ExprKind,
    width: u32,
    mask: u128,
    cached: ValFact,
    second: u32,
    first_val: ValFact,
    has_first: bool,
    src_width: u32,
}

impl EvalFrame {
    const EMPTY: Self = Self {
        inst: NONE,
        kind: ExprKind::None,
        width: 0,
        mask: 0,
        cached: ValFact::UNKNOWN_ANY,
        second: NONE,
        first_val: ValFact::UNKNOWN_ANY,
        has_first: false,
        src_width: 0,
    };
}

/// Shared non-recursive, bounded-depth (`<= MAX_EVAL_DEPTH`, `<= MAX_EVAL_STEPS`) expression
/// evaluator over the SoA instruction columns, using a stack-allocated 16-slot DAG memo.
///
/// `direct(inst, work)` returns `(fact, early_stop)` where `early_stop == true` guarantees
/// `fact` already incorporates every active dominator refinement and needs no child expansion.
fn eval_expr_at(
    insts: &InstExprSoa<'_>,
    root: usize,
    memo: &mut EvalMemo,
    work: &mut u64,
    mut direct: impl FnMut(usize, &mut u64) -> (ValFact, bool),
) -> ValFact {
    let (_, op0, op1, op2, _, expr_kind, widths, stable) = insts.columns();
    let mut stack = [EvalFrame::EMPTY; MAX_EVAL_DEPTH];
    let mut sp: usize = 0;
    let mut steps: usize = 0;
    let mut next_inst: Option<usize> = Some(root);
    let mut cur_val = ValFact::UNKNOWN_ANY;

    loop {
        if let Some(v) = next_inst.take() {
            let v_u32 = to_u32(v);
            if let Some(memo_v) = memo.get(v_u32) {
                cur_val = memo_v;
                continue;
            }
            steps += 1;
            *work += 1;
            let w = u32::from(at(widths, v, 0));
            if w == 0 {
                cur_val = ValFact::UNKNOWN_ANY;
                continue;
            }
            let m = width_mask(w);
            let (cached, early_stop) = direct(v, work);
            if early_stop || cached.is_constant().is_some() || !at(stable, v, false) {
                cur_val = cached;
                memo.insert(v_u32, cur_val);
                continue;
            }
            if sp >= MAX_EVAL_DEPTH || steps >= MAX_EVAL_STEPS {
                cur_val = cached;
                continue;
            }
            let kind = at(expr_kind, v, ExprKind::None);
            match kind {
                ExprKind::None => {
                    cur_val = cached;
                    memo.insert(v_u32, cur_val);
                }
                ExprKind::Freeze | ExprKind::Not | ExprKind::Zext | ExprKind::Sext | ExprKind::Trunc => {
                    let src = to_idx(at(op0, v, NONE));
                    let src_w = u32::from(at(widths, src, 0));
                    if src_w == 0 {
                        cur_val = cached;
                        memo.insert(v_u32, cur_val);
                    } else {
                        set_at(
                            &mut stack,
                            sp,
                            EvalFrame {
                                inst: v_u32,
                                kind,
                                width: w,
                                mask: m,
                                cached,
                                second: NONE,
                                first_val: ValFact::UNKNOWN_ANY,
                                has_first: false,
                                src_width: src_w,
                            },
                        );
                        sp += 1;
                        next_inst = Some(src);
                    }
                }
                ExprKind::Select => {
                    let cond = to_idx(at(op2, v, NONE));
                    let t = at(op0, v, NONE);
                    let f = at(op1, v, NONE);
                    let (cond_fact, _) = direct(cond, work);
                    if let Some(cv) = cond_fact.is_constant() {
                        let chosen = if (cv & 1) != 0 { t } else { f };
                        set_at(
                            &mut stack,
                            sp,
                            EvalFrame {
                                inst: v_u32,
                                kind: ExprKind::Freeze,
                                width: w,
                                mask: m,
                                cached,
                                second: NONE,
                                first_val: ValFact::UNKNOWN_ANY,
                                has_first: false,
                                src_width: w,
                            },
                        );
                        sp += 1;
                        next_inst = Some(to_idx(chosen));
                    } else {
                        set_at(
                            &mut stack,
                            sp,
                            EvalFrame {
                                inst: v_u32,
                                kind: ExprKind::Select,
                                width: w,
                                mask: m,
                                cached,
                                second: f,
                                first_val: ValFact::UNKNOWN_ANY,
                                has_first: false,
                                src_width: w,
                            },
                        );
                        sp += 1;
                        next_inst = Some(to_idx(t));
                    }
                }
                ExprKind::AcyclicParam => {
                    let a0 = at(op0, v, NONE);
                    let a1 = at(op1, v, NONE);
                    if a0 == NONE {
                        cur_val = cached;
                        memo.insert(v_u32, cur_val);
                    } else {
                        let eff = if a1 == NONE { ExprKind::Freeze } else { ExprKind::AcyclicParam };
                        set_at(
                            &mut stack,
                            sp,
                            EvalFrame {
                                inst: v_u32,
                                kind: eff,
                                width: w,
                                mask: m,
                                cached,
                                second: a1,
                                first_val: ValFact::UNKNOWN_ANY,
                                has_first: false,
                                src_width: w,
                            },
                        );
                        sp += 1;
                        next_inst = Some(to_idx(a0));
                    }
                }
                ExprKind::Icmp(ic) => {
                    let lhs = at(op0, v, NONE);
                    let rhs = at(op1, v, NONE);
                    let op_w = u32::from(at(widths, to_idx(lhs), 0));
                    if op_w == 0 {
                        cur_val = cached;
                        memo.insert(v_u32, cur_val);
                    } else if lhs == rhs && at(stable, to_idx(lhs), false) {
                        let truth = matches!(
                            ic,
                            IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge
                        );
                        cur_val = cached.refine(ValFact::constant(u128::from(truth), 1), 1);
                        memo.insert(v_u32, cur_val);
                    } else {
                        set_at(
                            &mut stack,
                            sp,
                            EvalFrame {
                                inst: v_u32,
                                kind,
                                width: w,
                                mask: m,
                                cached,
                                second: rhs,
                                first_val: ValFact::UNKNOWN_ANY,
                                has_first: false,
                                src_width: op_w,
                            },
                        );
                        sp += 1;
                        next_inst = Some(to_idx(lhs));
                    }
                }
                ExprKind::SaddOverflowFlag | ExprKind::UaddOverflowFlag
                | ExprKind::SsubOverflowFlag | ExprKind::UsubOverflowFlag
                | ExprKind::SmulOverflowFlag | ExprKind::UmulOverflowFlag => {
                    let lhs = at(op0, v, NONE);
                    let rhs = at(op1, v, NONE);
                    let op_w = u32::from(at(widths, to_idx(lhs), 0));
                    if op_w == 0 || op_w != u32::from(at(widths, to_idx(rhs), 0)) {
                        cur_val = cached;
                        memo.insert(v_u32, cur_val);
                    } else {
                        set_at(
                            &mut stack,
                            sp,
                            EvalFrame {
                                inst: v_u32,
                                kind,
                                width: w,
                                mask: m,
                                cached,
                                second: rhs,
                                first_val: ValFact::UNKNOWN_ANY,
                                has_first: false,
                                src_width: op_w,
                            },
                        );
                        sp += 1;
                        next_inst = Some(to_idx(lhs));
                    }
                }
                ExprKind::And
                | ExprKind::Or
                | ExprKind::Xor
                | ExprKind::Shl
                | ExprKind::Lshr
                | ExprKind::Ashr
                | ExprKind::Add
                | ExprKind::Sub
                | ExprKind::Mul
                | ExprKind::Udiv
                | ExprKind::Urem
                | ExprKind::Umin
                | ExprKind::Umax
                | ExprKind::UaddSat
                | ExprKind::UsubSat => {
                    let lhs = at(op0, v, NONE);
                    let rhs = at(op1, v, NONE);
                    set_at(
                        &mut stack,
                        sp,
                        EvalFrame {
                            inst: v_u32,
                            kind,
                            width: w,
                            mask: m,
                            cached,
                            second: rhs,
                            first_val: ValFact::UNKNOWN_ANY,
                            has_first: false,
                            src_width: w,
                        },
                    );
                    sp += 1;
                    next_inst = Some(to_idx(lhs));
                }
            }
            continue;
        }

        if sp == 0 {
            return cur_val;
        }
        let top = sp - 1;
        let frame = at(&stack, top, EvalFrame::EMPTY);
        if !frame.has_first && frame.second != NONE {
            let second = to_idx(frame.second);
            set_at(
                &mut stack,
                top,
                EvalFrame { first_val: cur_val, has_first: true, second: NONE, ..frame },
            );
            next_inst = Some(second);
            continue;
        }
        sp = top;
        let computed = match frame.kind {
            ExprKind::Freeze => cur_val.tighten(frame.mask),
            ExprKind::Not => eval_not(cur_val, frame.mask),
            ExprKind::Zext => eval_zext(cur_val, frame.src_width, frame.width),
            ExprKind::Sext => eval_sext(cur_val, frame.src_width, frame.width),
            ExprKind::Trunc => eval_trunc(cur_val, frame.width),
            ExprKind::Select | ExprKind::AcyclicParam => frame.first_val.meet(cur_val, frame.mask),
            ExprKind::Icmp(ic) => match eval_icmp_facts(ic, frame.src_width, frame.first_val, cur_val) {
                Some(truth) => ValFact::constant(u128::from(truth), 1),
                None => ValFact::unknown(1),
            },
            ExprKind::SaddOverflowFlag | ExprKind::UaddOverflowFlag
            | ExprKind::SsubOverflowFlag | ExprKind::UsubOverflowFlag
            | ExprKind::SmulOverflowFlag | ExprKind::UmulOverflowFlag => {
                match eval_overflow_flag(frame.kind.to_op(), frame.src_width, frame.first_val, cur_val) {
                    Some(ov) => ValFact::constant(u128::from(ov), 1),
                    None => ValFact::unknown(1),
                }
            }
            ExprKind::None => ValFact::unknown(frame.mask),
            ExprKind::And | ExprKind::Or | ExprKind::Xor | ExprKind::Shl | ExprKind::Lshr | ExprKind::Ashr
            | ExprKind::Add | ExprKind::Sub | ExprKind::Mul | ExprKind::Udiv | ExprKind::Urem | ExprKind::Umin
            | ExprKind::Umax | ExprKind::UaddSat | ExprKind::UsubSat => {
                eval_op_fact(frame.kind.to_op(), frame.width, frame.src_width, frame.first_val, cur_val, None)
            }
        };
        cur_val = frame.cached.refine(computed, frame.mask);
        memo.insert(frame.inst, cur_val);
    }
}

/// Internal scratch state during [`ValueInfo::analyze`].
#[blaze::linear]
struct Analyzer<'v, 'a, 'c, 'id> {
    view: &'a View<'v>,
    cfg: &'a CompactCfg<'c, 'id>,
    insts: InstExprSoa<'id>,
    inst_state: AnalyzeInstSoa<'id>,
    block_state: AnalyzeBlockSoa<'id>,
    cur_entries: Vec<RefEntry>,
    next_entries: Vec<RefEntry>,
    /// Current monotonic round id (incremented at the start of every `run_round`).
    cur_round_id: u32,
    /// Minimum stamp that may still exist in `cur_entries` or `next_entries`.
    min_active_round: u32,
    /// Accumulated analysis work steps (for complexity regression tests).
    work: u64,
}

impl<'v, 'a, 'c, 'id> Analyzer<'v, 'a, 'c, 'id> {
    #[blaze::consumes]
    fn into_insts<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) -> InstExprSoa<'id> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        let Self { insts, inst_state, block_state, cur_entries, next_entries, .. } = self;
        let _next = LinearGuard::new(next_entries, move |v: Vec<_>| with alloc = scratch_alloc { v.free() });
        let _cur = LinearGuard::new(cur_entries, move |v: Vec<_>| with alloc = scratch_alloc { v.free() });
        let _block = LinearGuard::new(block_state, move |v| v.free(alloc));
        inst_state.free(alloc);
        insts
    }

    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.into_insts(alloc).free(alloc);
    }
    #[inline]
    fn width_of(&self, inst: usize) -> u32 {
        u32::from(at(self.insts.widths(), inst, 0))
    }

    #[inline]
    fn is_stable(&self, inst: usize) -> bool {
        at(self.insts.stables(), inst, false)
    }

    #[inline]
    fn inst_flag(&self, inst: usize, bit: u8) -> bool {
        (at(self.inst_state.flags(), inst, 0) & bit) != 0
    }

    #[inline]
    fn set_inst_flag(&mut self, inst: usize, bit: u8, val: bool) {
        if let Some(slot) = self.inst_state.flags_mut().get_mut(inst) {
            if val {
                *slot |= bit;
            } else {
                *slot &= !bit;
            }
        }
    }

    #[inline]
    fn block_computed(&self, idx: usize) -> bool {
        (at(self.block_state.flags(), idx, 0) & BLK_COMPUTED) != 0
    }

    #[inline]
    fn block_refs_slice(&self, b: u32) -> &[RefEntry] {
        let idx = to_idx(b);
        let (span, entries) = if self.block_computed(idx) {
            (at(self.block_state.next_spans(), idx, (0, 0)), self.next_entries.as_slice())
        } else {
            (at(self.block_state.cur_spans(), idx, (0, 0)), self.cur_entries.as_slice())
        };
        let s = to_idx(span.0);
        let l = to_idx(span.1);
        entries.get(s..s.saturating_add(l)).unwrap_or(&[])
    }

    #[inline]
    fn nearest_ref_dom_of(&self, b: u32) -> u32 {
        let idx = to_idx(b);
        if self.block_computed(idx) {
            at(self.block_state.next_nearest_ref_doms(), idx, NONE)
        } else {
            at(self.block_state.cur_nearest_ref_doms(), idx, NONE)
        }
    }

    /// Dominator-tree-guided lookup of branch refinements for `val` at block `b`.
    /// Rejects unrefined values in O(1) via `ref_stamp` and jumps directly across
    /// `nearest_ref_dom` links without visiting unrefined intermediate blocks.
    fn dom_ref(&self, b: u32, val: u32, mask: u128, work: &mut u64) -> ValFact {
        if at(self.inst_state.ref_stamps(), to_idx(val), 0) < self.min_active_round {
            return ValFact::unknown(mask);
        }
        let mut acc = ValFact::unknown(mask);
        let mut has_any = false;
        let mut cur = self.nearest_ref_dom_of(b);
        let limit = self.cfg.idom.len().min(MAX_DOM_WALK).saturating_add(1);
        for _ in 0..limit {
            if cur == NONE {
                break;
            }
            *work += 1;
            for entry in self.block_refs_slice(cur) {
                *work += 1;
                if entry.val == val {
                    acc = if has_any { acc.refine(entry.fact, mask) } else { entry.fact.tighten(mask) };
                    has_any = true;
                }
            }
            if cur == 0 {
                break;
            }
            let parent = at(self.cfg.idom, to_idx(cur), NONE);
            if parent == NONE || parent == cur {
                break;
            }
            let next = self.nearest_ref_dom_of(parent);
            if next == cur {
                break;
            }
            cur = next;
        }
        acc
    }

    #[inline]
    fn direct_fact(&self, b: u32, extra_refs: Option<&EdgeRefinements>, inst: usize, work: &mut u64) -> ValFact {
        let w = self.width_of(inst);
        if w == 0 {
            return ValFact::UNKNOWN_ANY;
        }
        let m = width_mask(w);
        if !self.is_stable(inst) {
            return ValFact::unknown(m);
        }
        let base = if self.inst_flag(inst, INST_VISITED) {
            at(self.insts.base_facts(), inst, ValFact::unknown(m))
        } else {
            ValFact::unknown(m)
        };
        let v_u32 = to_u32(inst);
        let mut f = base.refine(self.dom_ref(b, v_u32, m, work), m);
        if let Some(ef) = extra_refs.and_then(|er| er.get(v_u32)) {
            f = f.refine(ef, m);
        }
        f
    }

    /// Iterative bounded-depth expression evaluation at block `b` (optionally with extra edge
    /// refinements `extra_refs` holding along an outgoing edge out of `b`), using a fixed
    /// 16-slot stack DAG memo and exact `nearest_ref_dom` early-stop.
    #[inline]
    fn fact_at_block(&self, b: u32, extra_refs: Option<&EdgeRefinements>, root: usize, work: &mut u64) -> ValFact {
        let b_idx = to_idx(b);
        let can_nrd = extra_refs.is_none() && self.block_computed(b_idx);
        let b_nrd = if can_nrd { at(self.block_state.next_nearest_ref_doms(), b_idx, NONE) } else { NONE };
        let mut memo = EvalMemo::new();
        eval_expr_at(
            &self.insts,
            root,
            &mut memo,
            work,
            |v, w| {
                let fact = self.direct_fact(b, extra_refs, v, w);
                let owner_v = at(self.insts.owners(), v, NONE);
                let early_stop = can_nrd
                    && self.inst_flag(v, INST_VISITED)
                    && owner_v != NONE
                    && self.block_computed(to_idx(owner_v))
                    && at(self.block_state.next_nearest_ref_doms(), to_idx(owner_v), NONE) == b_nrd;
                (fact, early_stop)
            },
        )
    }

    /// Evaluates one non-`Param` instruction in block `b`.
    fn eval_inst_in_block(&self, b: u32, inst: usize, work: &mut u64) -> ValFact {
        *work += 1;
        let w = self.width_of(inst);
        if w == 0 {
            return ValFact::UNKNOWN_ANY;
        }
        let m = width_mask(w);
        if !self.is_stable(inst) {
            return ValFact::unknown(m);
        }
        if let Some((c, _)) = read_iconst(self.view, inst) {
            return ValFact::constant(c, m);
        }
        let op = self.view.op(inst);
        let kind = at(self.insts.expr_kinds(), inst, ExprKind::None);
        match kind {
            ExprKind::None | ExprKind::AcyclicParam => {
                if matches!(op, Op::Clz | Op::Ctz | Op::Popcnt) {
                    ValFact::from_range(0, u128::from(w), m)
                } else {
                    ValFact::unknown(m)
                }
            }
            ExprKind::Freeze | ExprKind::Not | ExprKind::Zext | ExprKind::Sext | ExprKind::Trunc => {
                let src = to_idx(at(self.insts.op0s(), inst, NONE));
                let src_w = self.width_of(src);
                if src_w == 0 {
                    return ValFact::unknown(m);
                }
                let fa = self.fact_at_block(b, None, src, work);
                eval_op_fact(op, w, src_w, fa, ValFact::UNKNOWN_ANY, None)
            }
            ExprKind::Select => {
                let cond = to_idx(at(self.insts.op2s(), inst, NONE));
                let t = to_idx(at(self.insts.op0s(), inst, NONE));
                let f = to_idx(at(self.insts.op1s(), inst, NONE));
                let fc = self.fact_at_block(b, None, cond, work);
                let ft = self.fact_at_block(b, None, t, work);
                let ff = self.fact_at_block(b, None, f, work);
                eval_op_fact(Op::Select, w, w, ft, ff, Some(fc))
            }
            ExprKind::Icmp(ic) => {
                let lhs = at(self.insts.op0s(), inst, NONE);
                let rhs = at(self.insts.op1s(), inst, NONE);
                let op_w = self.width_of(to_idx(lhs));
                if op_w == 0 {
                    return ValFact::unknown(1);
                }
                if lhs == rhs && self.is_stable(to_idx(lhs)) {
                    let truth = matches!(
                        ic,
                        IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge
                    );
                    return ValFact::constant(u128::from(truth), 1);
                }
                let fl = self.fact_at_block(b, None, to_idx(lhs), work);
                let fr = self.fact_at_block(b, None, to_idx(rhs), work);
                match eval_icmp_facts(ic, op_w, fl, fr) {
                    Some(truth) => ValFact::constant(u128::from(truth), 1),
                    None => ValFact::unknown(1),
                }
            }
            ExprKind::SaddOverflowFlag | ExprKind::UaddOverflowFlag
            | ExprKind::SsubOverflowFlag | ExprKind::UsubOverflowFlag
            | ExprKind::SmulOverflowFlag | ExprKind::UmulOverflowFlag => {
                let lhs = to_idx(at(self.insts.op0s(), inst, NONE));
                let rhs = to_idx(at(self.insts.op1s(), inst, NONE));
                let op_w = self.width_of(lhs);
                if op_w == 0 || op_w != self.width_of(rhs) {
                    return ValFact::unknown(1);
                }
                let fl = self.fact_at_block(b, None, lhs, work);
                let fr = self.fact_at_block(b, None, rhs, work);
                match eval_overflow_flag(kind.to_op(), op_w, fl, fr) {
                    Some(ov) => ValFact::constant(u128::from(ov), 1),
                    None => ValFact::unknown(1),
                }
            }
            ExprKind::And | ExprKind::Or | ExprKind::Xor | ExprKind::Shl | ExprKind::Lshr | ExprKind::Ashr
            | ExprKind::Add | ExprKind::Sub | ExprKind::Mul | ExprKind::Udiv | ExprKind::Urem | ExprKind::Umin
            | ExprKind::Umax | ExprKind::UaddSat | ExprKind::UsubSat => {
                let lhs = to_idx(at(self.insts.op0s(), inst, NONE));
                let rhs = to_idx(at(self.insts.op1s(), inst, NONE));
                let fa = self.fact_at_block(b, None, lhs, work);
                let fb = self.fact_at_block(b, None, rhs, work);
                eval_op_fact(kind.to_op(), w, w, fa, fb, None)
            }
        }
    }

    /// Records a refinement on `v` and propagates it backward up to 4 hops through
    /// `Freeze`, `Zext`, `Sext`, and `Trunc`.
    fn push_refined_value(&self, mut v: u32, mut fact: ValFact, out: &mut EdgeRefinements) {
        for _ in 0..4 {
            let idx = to_idx(v);
            let w = self.width_of(idx);
            if w == 0 || !self.is_stable(idx) {
                return;
            }
            if read_iconst(self.view, idx).is_some() {
                return;
            }
            let m = width_mask(w);
            let tightened = fact.tighten(m);
            if tightened.is_unknown(m) {
                return;
            }
            out.push(v, tightened, m);

            match refinement(self.view.op(idx)) {
                Refine::Freeze => {
                    v = at(self.view.data, idx, NONE);
                    fact = tightened;
                }
                Refine::Zext => {
                    let src = at(self.view.data, idx, NONE);
                    let src_w = self.width_of(to_idx(src));
                    if src_w == 0 {
                        return;
                    }
                    let src_m = width_mask(src_w);
                    if tightened.range.lo > src_m {
                        return;
                    }
                    let src_ones = tightened.bits.ones & src_m;
                    let src_zeros = (tightened.bits.zeros & src_m) | !src_m;
                    if (src_zeros & src_ones) != 0 {
                        return;
                    }
                    let src_hi = min_u128(tightened.range.hi, src_m);
                    v = src;
                    fact = ValFact::from_parts(
                        KnownBits { zeros: src_zeros, ones: src_ones },
                        ConstRange { lo: tightened.range.lo, hi: src_hi },
                        tightened.nonzero,
                        src_m,
                    );
                }
                Refine::Sext => {
                    let src = at(self.view.data, idx, NONE);
                    let src_w = self.width_of(to_idx(src));
                    if src_w == 0 || src_w > w {
                        return;
                    }
                    let src_m = width_mask(src_w);
                    let sign_bit = 1u128 << (src_w - 1);
                    let ext_mask = m & !src_m;
                    let mut src_ones = tightened.bits.ones & src_m;
                    let mut src_zeros = (tightened.bits.zeros & src_m) | !src_m;
                    if (tightened.bits.ones & ext_mask) != 0 {
                        src_ones |= sign_bit;
                    }
                    if (tightened.bits.zeros & ext_mask) != 0 {
                        src_zeros |= sign_bit;
                    }
                    if (src_zeros & src_ones) != 0 {
                        return;
                    }
                    let src_range = if tightened.range.hi < sign_bit {
                        tightened.range
                    } else if tightened.range.lo >= (ext_mask | sign_bit) {
                        ConstRange { lo: tightened.range.lo & src_m, hi: tightened.range.hi & src_m }
                    } else {
                        ConstRange::full(src_m)
                    };
                    let src_smin = signed_min(src_w);
                    let src_smax = signed_max(src_w);
                    let slo = max_i128(tightened.srange.lo, src_smin);
                    let shi = min_i128(tightened.srange.hi, src_smax);
                    if slo > shi {
                        return;
                    }
                    v = src;
                    fact = ValFact {
                        bits: KnownBits { zeros: src_zeros, ones: src_ones },
                        range: src_range,
                        srange: SignedRange { lo: slo, hi: shi },
                        nonzero: tightened.nonzero,
                        width: src_w,
                    }
                    .tighten(src_m);
                }
                Refine::Trunc => {
                    let src = at(self.view.data, idx, NONE);
                    let src_w = self.width_of(to_idx(src));
                    if src_w == 0 || src_w < w {
                        return;
                    }
                    let src_m = width_mask(src_w);
                    let src_ones = tightened.bits.ones & m;
                    let src_zeros = (tightened.bits.zeros & m) | !src_m;
                    v = src;
                    fact = ValFact::from_parts(
                        KnownBits { zeros: src_zeros, ones: src_ones },
                        ConstRange::full(src_m),
                        tightened.nonzero,
                        src_m,
                    );
                }
                Refine::Other
                | Refine::Not | Refine::And | Refine::Xor | Refine::Lshr | Refine::Add | Refine::Sub | Refine::Icmp => return,
            }
        }
    }

    /// Unwraps up to 4 boolean wrapper layers (`Freeze`, `Not`, `Xor(_, 1)`, `Icmp(Eq|Ne, i1, 0|1)`,
    /// `Trunc(Zext(i1)|Select(c, 0|1, 1|0))`).
    fn unwrap_bool_cond(&self, pred: u32, mut cond_v: u32, mut want_true: bool, work: &mut u64) -> (u32, bool) {
        for _ in 0..4 {
            let idx = to_idx(cond_v);
            if idx >= self.view.len() {
                break;
            }
            let ty = Ty(at(self.view.tys, idx, 0));
            let flagless = self.view.flags(idx) == Flags::NONE;
            match refinement(self.view.op(idx)) {
                Refine::Freeze => {
                    cond_v = at(self.view.data, idx, NONE);
                }
                Refine::Not if flagless && ty == Ty::I1 => {
                    cond_v = at(self.view.data, idx, NONE);
                    want_true = !want_true;
                }
                Refine::Xor if flagless && ty == Ty::I1 => {
                    let pos = to_idx(at(self.view.data, idx, 0));
                    let a = at(self.view.extra, pos, NONE);
                    let b = at(self.view.extra, pos.saturating_add(1), NONE);
                    if let Some(av) = self.fact_at_block(pred, None, to_idx(a), work).is_constant() {
                        cond_v = b;
                        if (av & 1) != 0 {
                            want_true = !want_true;
                        }
                    } else if let Some(bv) = self.fact_at_block(pred, None, to_idx(b), work).is_constant() {
                        cond_v = a;
                        if (bv & 1) != 0 {
                            want_true = !want_true;
                        }
                    } else {
                        break;
                    }
                }
                Refine::Icmp if flagless => {
                    let pos = to_idx(at(self.view.data, idx, 0));
                    let Some(ic) = IntCond::from_word(at(self.view.extra, pos, u32::MAX)) else {
                        break;
                    };
                    if ic != IntCond::Eq && ic != IntCond::Ne {
                        break;
                    }
                    let lhs = at(self.view.extra, pos.saturating_add(1), NONE);
                    let rhs = at(self.view.extra, pos.saturating_add(2), NONE);
                    let (val, c) = if let Some(k) =
                        self.fact_at_block(pred, None, to_idx(rhs), work).is_constant().filter(|&k| k <= 1)
                    {
                        (lhs, k)
                    } else if let Some(k) =
                        self.fact_at_block(pred, None, to_idx(lhs), work).is_constant().filter(|&k| k <= 1)
                    {
                        (rhs, k)
                    } else {
                        break;
                    };
                    let vi = to_idx(val);
                    let inner_i1 = if vi < self.view.len() && Ty(at(self.view.tys, vi, 0)) == Ty::I1 {
                        val
                    } else if vi < self.view.len() && self.view.op(vi) == Op::Zext {
                        let src = at(self.view.data, vi, NONE);
                        if to_idx(src) < self.view.len() && Ty(at(self.view.tys, to_idx(src), 0)) == Ty::I1 {
                            src
                        } else {
                            break;
                        }
                    } else {
                        break;
                    };
                    let is_inv = (c == 0 && ic == IntCond::Eq) || (c == 1 && ic == IntCond::Ne);
                    cond_v = inner_i1;
                    if is_inv {
                        want_true = !want_true;
                    }
                }
                Refine::Trunc if flagless && ty == Ty::I1 => {
                    let src = at(self.view.data, idx, NONE);
                    let si = to_idx(src);
                    if si >= self.view.len() {
                        break;
                    }
                    if self.view.op(si) == Op::Zext {
                        let inner = at(self.view.data, si, NONE);
                        if to_idx(inner) < self.view.len() && Ty(at(self.view.tys, to_idx(inner), 0)) == Ty::I1 {
                            cond_v = inner;
                        } else {
                            break;
                        }
                    } else if self.view.op(si) == Op::Select {
                        let sat = to_idx(at(self.view.data, si, 0));
                        let cv = at(self.view.extra, sat, NONE);
                        let tv = at(self.view.extra, sat.saturating_add(1), NONE);
                        let fv = at(self.view.extra, sat.saturating_add(2), NONE);
                        let tc = self.fact_at_block(pred, None, to_idx(tv), work).is_constant();
                        let fc = self.fact_at_block(pred, None, to_idx(fv), work).is_constant();
                        if tc == Some(1) && fc == Some(0) {
                            cond_v = cv;
                        } else if tc == Some(0) && fc == Some(1) {
                            cond_v = cv;
                            want_true = !want_true;
                        } else {
                            break;
                        }
                    } else {
                        break;
                    }
                }
                Refine::Other
                | Refine::Not | Refine::Zext | Refine::Sext | Refine::Trunc | Refine::And | Refine::Xor | Refine::Lshr | Refine::Add
                | Refine::Sub | Refine::Icmp => break,
            }
        }
        (cond_v, want_true)
    }

    /// Derives sound [`ValFact`] refinements implied by taking outgoing edge `edge`.
    fn derive_edge_refinements(
        &self, edge: &InEdge, mut out: EdgeRefinements, work: &mut u64,
    ) -> EdgeRefinements {
        *work += 1;
        let pred = edge.pred;
        let ordinal = edge.ordinal;
        let term = self.view.terminator(Block(pred));
        let term_op = self.view.op(term);

        if term_op == Op::Switch {
            if ordinal >= 1 && ordinal != NONE {
                self.derive_switch_case_refinement(term, edge, &mut out);
            }
            return out;
        }
        if term_op != Op::Br {
            return out;
        }

        let br_cond = at(self.view.extra, to_idx(at(self.view.data, term, 0)), NONE);
        self.derive_condition(pred, br_cond, ordinal == 0, &mut out, work);
        out
    }

    fn derive_condition(
        &self, pred: u32, cond: u32, truth: bool, out: &mut EdgeRefinements, work: &mut u64,
    ) {
        // DFS keeps at most one pending sibling per level.
        let mut stack = [(NONE, false, 0usize); MAX_COND_DEPTH + 1];
        set_at(&mut stack, 0, (cond, truth, 0));
        let mut len = 1usize;
        while len > 0 {
            len -= 1;
            *work += 1;
            let (raw_c, raw_true, depth) = at(&stack, len, (NONE, false, 0));
            let (cond_v, want_true) = self.unwrap_bool_cond(pred, raw_c, raw_true, work);
            let idx = to_idx(cond_v);
            if idx >= self.view.len() {
                continue;
            }
            // Refine the boolean condition value itself (`1` on true edge, `0` on false edge).
            if self.width_of(idx) == 1 && self.is_stable(idx) && read_iconst(self.view, idx).is_none() {
                out.push(cond_v, ValFact::constant(u128::from(want_true), 1), 1);
            }
            let op = self.view.op(idx);
            let flagless = self.view.flags(idx) == Flags::NONE;
            if ((op == Op::And && want_true) || (op == Op::Or && !want_true))
                && flagless
                && self.width_of(idx) == 1
            {
                let pos = to_idx(at(self.view.data, idx, 0));
                let a = at(self.view.extra, pos, NONE);
                let b = at(self.view.extra, pos.saturating_add(1), NONE);
                if depth < MAX_COND_DEPTH {
                    set_at(&mut stack, len, (b, want_true, depth + 1));
                    set_at(&mut stack, len + 1, (a, want_true, depth + 1));
                    len += 2;
                }
                continue;
            }
            if op != Op::Icmp || !flagless {
                continue;
            }
            self.derive_icmp_refinements(pred, idx, want_true, out, work);
        }
    }

    /// O(1) switch-case scrutinee refinement using the case's `edge.args_start` offset in
    /// `view.extra` (case constant words sit immediately before `[target_block, argc, args...]`).
    fn derive_switch_case_refinement(&self, term: usize, edge: &InEdge, out: &mut EdgeRefinements) {
        if edge.ordinal == 0 || edge.ordinal == NONE {
            return;
        }
        let start = to_idx(at(self.view.data, term, 0));
        let scrutinee = at(self.view.extra, start, NONE);
        let si = to_idx(scrutinee);
        let w = self.width_of(si);
        if w == 0 || !self.is_stable(si) {
            return;
        }
        let sty = Ty(at(self.view.tys, si, 0));
        let w_words = to_idx(sty.const_words());
        if w_words == 0 {
            return;
        }
        let def_argc = to_idx(at(self.view.extra, start.saturating_add(2), 0));
        let cases_start = start.saturating_add(4).saturating_add(def_argc);
        let Some(val_end) = to_idx(edge.args_start).checked_sub(2) else {
            return;
        };
        let Some(val_start) = val_end.checked_sub(w_words) else {
            return;
        };
        if val_start < cases_start {
            return;
        }
        if let Some(words) = self.view.extra.get(val_start..val_end) {
            let c = wide_value(words, w);
            self.push_refined_value(scrutinee, ValFact::constant(c, width_mask(w)), out);
        }
    }

    fn derive_icmp_refinements(
        &self,
        pred: u32,
        icmp_idx: usize,
        want_true: bool,
        out: &mut EdgeRefinements,
        work: &mut u64,
    ) {
        let pos = to_idx(at(self.view.data, icmp_idx, 0));
        let Some(raw_cond) = IntCond::from_word(at(self.view.extra, pos, u32::MAX)) else {
            return;
        };
        let lhs = at(self.view.extra, pos.saturating_add(1), NONE);
        let rhs = at(self.view.extra, pos.saturating_add(2), NONE);
        let w = self.width_of(to_idx(lhs));
        if w == 0 {
            return;
        }
        let wmask = width_mask(w);
        let eff = if want_true { raw_cond } else { raw_cond.invert() };

        let fl = self.fact_at_block(pred, None, to_idx(lhs), work);
        let fr = self.fact_at_block(pred, None, to_idx(rhs), work);

        let (expr, rel, c) = if let Some(rc) = fr.is_constant() {
            (lhs, eff, rc & wmask)
        } else if let Some(lc) = fl.is_constant() {
            (rhs, eff.swap(), lc & wmask)
        } else {
            // Non-constant comparison refinements between two variables.
            match eff {
                IntCond::Eq => {
                    self.push_refined_value(lhs, fr, out);
                    self.push_refined_value(rhs, fl, out);
                }
                IntCond::Ult => {
                    if fr.range.hi > 0 {
                        self.push_refined_value(lhs, ValFact::from_range(0, fr.range.hi - 1, wmask), out);
                    }
                    if fl.range.lo < wmask {
                        self.push_refined_value(rhs, ValFact::from_range(fl.range.lo + 1, wmask, wmask), out);
                    }
                }
                IntCond::Ule => {
                    self.push_refined_value(lhs, ValFact::from_range(0, fr.range.hi, wmask), out);
                    self.push_refined_value(rhs, ValFact::from_range(fl.range.lo, wmask, wmask), out);
                }
                IntCond::Ugt => {
                    if fl.range.hi > 0 {
                        self.push_refined_value(rhs, ValFact::from_range(0, fl.range.hi - 1, wmask), out);
                    }
                    if fr.range.lo < wmask {
                        self.push_refined_value(lhs, ValFact::from_range(fr.range.lo + 1, wmask, wmask), out);
                    }
                }
                IntCond::Uge => {
                    self.push_refined_value(rhs, ValFact::from_range(0, fl.range.hi, wmask), out);
                    self.push_refined_value(lhs, ValFact::from_range(fr.range.lo, wmask, wmask), out);
                }
                IntCond::Slt => {
                    let smin = signed_min(w);
                    let smax = signed_max(w);
                    if fr.srange.hi > smin {
                        self.push_refined_value(lhs, ValFact::from_signed_range(smin, fr.srange.hi - 1, wmask), out);
                    }
                    if fl.srange.lo < smax {
                        self.push_refined_value(rhs, ValFact::from_signed_range(fl.srange.lo + 1, smax, wmask), out);
                    }
                }
                IntCond::Sle => {
                    let smin = signed_min(w);
                    let smax = signed_max(w);
                    self.push_refined_value(lhs, ValFact::from_signed_range(smin, fr.srange.hi, wmask), out);
                    self.push_refined_value(rhs, ValFact::from_signed_range(fl.srange.lo, smax, wmask), out);
                }
                IntCond::Sgt => {
                    let smin = signed_min(w);
                    let smax = signed_max(w);
                    if fl.srange.hi > smin {
                        self.push_refined_value(rhs, ValFact::from_signed_range(smin, fl.srange.hi - 1, wmask), out);
                    }
                    if fr.srange.lo < smax {
                        self.push_refined_value(lhs, ValFact::from_signed_range(fr.srange.lo + 1, smax, wmask), out);
                    }
                }
                IntCond::Sge => {
                    let smin = signed_min(w);
                    let smax = signed_max(w);
                    self.push_refined_value(rhs, ValFact::from_signed_range(smin, fl.srange.hi, wmask), out);
                    self.push_refined_value(lhs, ValFact::from_signed_range(fr.srange.lo, smax, wmask), out);
                }
                IntCond::Ne => {}
            }
            return;
        };

        let direct_opt = constant_refinement(rel, c, w);
        if let Some(df) = direct_opt {
            self.push_refined_value(expr, df, out);
        }

        // Upper-bounded shifted range checks: `Sub(x, sub_c) <=u upper` and `Add(x, neg_c) <=u upper`.
        let upper_opt: Option<u128> = match rel {
            IntCond::Ult if c > 0 => Some(c - 1),
            IntCond::Ule | IntCond::Eq => Some(c),
            IntCond::Ult | IntCond::Ne | IntCond::Ugt | IntCond::Uge
            | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
        };
        let expr_idx = to_idx(expr);
        if expr_idx >= self.view.len() {
            return;
        }
        if let Some(upper) = upper_opt {
            match refinement(self.view.op(expr_idx)) {
                Refine::Sub => {
                    let epos = to_idx(at(self.view.data, expr_idx, 0));
                    let sl = at(self.view.extra, epos, NONE);
                    let sr = at(self.view.extra, epos.saturating_add(1), NONE);
                    if let Some(sub_c) = self.fact_at_block(pred, None, to_idx(sr), work).is_constant() {
                        if let Some(hi) = sub_c.checked_add(upper).filter(|&hi| hi <= wmask) {
                            self.push_refined_value(sl, ValFact::from_range(sub_c, hi, wmask), out);
                        }
                    }
                }
                Refine::Add => {
                    let epos = to_idx(at(self.view.data, expr_idx, 0));
                    let al = at(self.view.extra, epos, NONE);
                    let ar = at(self.view.extra, epos.saturating_add(1), NONE);
                    let pair = if let Some(k) = self.fact_at_block(pred, None, to_idx(ar), work).is_constant() {
                        Some((al, k))
                    } else {
                        self.fact_at_block(pred, None, to_idx(al), work).is_constant().map(|k| (ar, k))
                    };
                    if let Some((inner_x, c_neg)) = pair.filter(|&(_, c)| c != 0 && c <= wmask) {
                        let sub_c = (wmask - c_neg).saturating_add(1);
                        if let Some(hi) = sub_c.checked_add(upper).filter(|&hi| hi <= wmask) {
                            self.push_refined_value(inner_x, ValFact::from_range(sub_c, hi, wmask), out);
                        }
                    }
                }
                Refine::Other
                | Refine::Freeze | Refine::Not | Refine::Zext | Refine::Sext | Refine::Trunc | Refine::And | Refine::Xor | Refine::Lshr
                | Refine::Icmp => {}
            }
        }

        // XOR-range identity: propagates BOTH known 1-bits and known 0-bits symmetrically between
        // `a` and `b`, and backward through `Freeze`/`Zext`/`Sext`/`Trunc`.
        let implies_zero = matches!((rel, c), (IntCond::Eq | IntCond::Ule, 0) | (IntCond::Ult, 1));
        let xor_masks: Option<(u32, u32, u128, u128)> = match refinement(self.view.op(expr_idx)) {
            Refine::Xor => {
                let (eq_mask, flip_mask) = match rel {
                    IntCond::Eq => (!c & wmask, c & wmask),
                    IntCond::Ult if c > 0 => (hi_mask_for_max(c - 1, w, wmask), 0),
                    IntCond::Ule => (hi_mask_for_max(c, w, wmask), 0),
                    IntCond::Ult | IntCond::Ne | IntCond::Ugt | IntCond::Uge
                    | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => (0, 0),
                };
                if eq_mask != 0 || flip_mask != 0 {
                    let epos = to_idx(at(self.view.data, expr_idx, 0));
                    let a = at(self.view.extra, epos, NONE);
                    let b = at(self.view.extra, epos.saturating_add(1), NONE);
                    Some((a, b, eq_mask, flip_mask))
                } else {
                    None
                }
            }
            Refine::Lshr if implies_zero => {
                let epos = to_idx(at(self.view.data, expr_idx, 0));
                let inner = at(self.view.extra, epos, NONE);
                let shift = at(self.view.extra, epos.saturating_add(1), NONE);
                let inner_idx = to_idx(inner);
                if inner_idx < self.view.len() && self.view.op(inner_idx) == Op::Xor {
                    let Some(sc) = self.fact_at_block(pred, None, to_idx(shift), work).is_constant() else {
                        return;
                    };
                    let amount = u32::try_from(sc % u128::from(w)).unwrap_or(0);
                    let eq_mask = if amount == 0 { wmask } else { wmask & !width_mask(amount) };
                    let xpos = to_idx(at(self.view.data, inner_idx, 0));
                    let a = at(self.view.extra, xpos, NONE);
                    let b = at(self.view.extra, xpos.saturating_add(1), NONE);
                    Some((a, b, eq_mask, 0))
                } else {
                    None
                }
            }
            Refine::And if implies_zero => {
                let epos = to_idx(at(self.view.data, expr_idx, 0));
                let x0 = at(self.view.extra, epos, NONE);
                let x1 = at(self.view.extra, epos.saturating_add(1), NONE);
                let (xor_v, mask_c) = if let Some(mc) = self.fact_at_block(pred, None, to_idx(x1), work).is_constant() {
                    (x0, mc & wmask)
                } else if let Some(mc) = self.fact_at_block(pred, None, to_idx(x0), work).is_constant() {
                    (x1, mc & wmask)
                } else {
                    (NONE, 0)
                };
                let xor_idx = to_idx(xor_v);
                if mask_c != 0 && xor_idx < self.view.len() && self.view.op(xor_idx) == Op::Xor {
                    let xpos = to_idx(at(self.view.data, xor_idx, 0));
                    let a = at(self.view.extra, xpos, NONE);
                    let b = at(self.view.extra, xpos.saturating_add(1), NONE);
                    Some((a, b, mask_c, 0))
                } else {
                    None
                }
            }
            Refine::Other
            | Refine::Freeze | Refine::Not | Refine::Zext | Refine::Sext | Refine::Trunc | Refine::And | Refine::Lshr
            | Refine::Add | Refine::Sub | Refine::Icmp => None,
        };

        if let Some((a, b, eq_mask, flip_mask)) = xor_masks {
            let fa = self.fact_at_block(pred, None, to_idx(a), work);
            let fb = self.fact_at_block(pred, None, to_idx(b), work);

            let a_ones = ((fb.bits.ones & eq_mask) | (fb.bits.zeros & flip_mask)) & wmask;
            let a_zeros = (((fb.bits.zeros & eq_mask) | (fb.bits.ones & flip_mask)) & wmask) | !wmask;
            if (a_zeros & a_ones) == 0 && (a_ones != 0 || (a_zeros & wmask) != 0) {
                self.push_refined_value(a, ValFact::from_bits(KnownBits { zeros: a_zeros, ones: a_ones }, wmask), out);
            }

            let b_ones = ((fa.bits.ones & eq_mask) | (fa.bits.zeros & flip_mask)) & wmask;
            let b_zeros = (((fa.bits.zeros & eq_mask) | (fa.bits.ones & flip_mask)) & wmask) | !wmask;
            if (b_zeros & b_ones) == 0 && (b_ones != 0 || (b_zeros & wmask) != 0) {
                self.push_refined_value(b, ValFact::from_bits(KnownBits { zeros: b_zeros, ones: b_ones }, wmask), out);
            }
        }
    }

    /// Runs one full RPO pass over reachable blocks, recomputing `block_refs` and `base_fact`
    /// in strictly `O(V + E + N)` time by hoisting per-edge refinements out of inner candidate
    /// and block-parameter loops.
    /// Returns `true` if any `base_fact` or block refinement changed.
    fn run_round<A: Allocator + Copy>(
        &mut self,
        widen_changed_params: bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> bool {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        let mut changed = false;
        let mut work: u64 = 0;
        self.cur_round_id = self.cur_round_id.saturating_add(1);
        self.min_active_round = if self.cur_entries.is_empty() {
            self.cur_round_id
        } else {
            self.cur_round_id.saturating_sub(1)
        };
        for f in self.inst_state.flags_mut().iter_mut() {
            *f &= !INST_PARAM_CHANGED;
        }
        self.next_entries.clear();
        {
            let (_, _, next_spans, next_nrds, blk_flags, _) = self.block_state.columns_mut();
            next_spans.fill((0, 0));
            next_nrds.fill(NONE);
            blk_flags.fill(0);
        }

        let has_assumes = self.view.ops.contains(&Op::Assume.to_byte());
        if has_assumes {
            self.block_state.assume_spans_mut().fill((NONE, 0));
        }
        let mut assumptions = LinearGuard::new(
            Vec::new(),
            move |v: Vec<RefEntry>| with alloc = scratch_alloc { v.free() },
        );
        let mut param_acc = LinearGuard::new(
            Vec::new(),
            move |v: Vec<(ValFact, bool)>| with alloc = scratch_alloc { v.free() },
        );
        // Reusable per-block buffer holding edge refinements computed ONCE per incoming edge.
        let mut edge_refs_buf = LinearGuard::new(
            Vec::new(),
            move |v: Vec<EdgeRefinements>| with alloc = scratch_alloc { v.free() },
        );

        for &b in self.cfg.rpo.iter() {
            work += 1;
            let b_idx = to_idx(b);
            let mut refs = EdgeRefinements::empty();
            let targets_only_b = at(&self.cfg.targets_only, b_idx, false);
            let edges = if targets_only_b { self.cfg.incoming_of(b) } else { &[] };
            let params = self.view.params(Block(b));
            let has_params = params.start < params.end;
            let do_multi_pred_refs = edges.len() > 1 && edges.len() <= MAX_MULTI_PRED_REF_EDGES;
            let need_edge_refs =
                targets_only_b && !edges.is_empty() && (edges.len() == 1 || do_multi_pred_refs || has_params);

            edge_refs_buf.clear();
            if need_edge_refs {
                for edge in edges {
                    let er = if edges.len() == 1 && edge.pred == b && !has_params {
                        EdgeRefinements::empty()
                    } else if !has_assumes {
                        self.derive_edge_refinements(edge, EdgeRefinements::empty(), &mut work)
                    } else {
                        // Cache once per predecessor, even for a many-way switch.
                        // These facts hold at exit only. Never add them to the
                        // predecessor's entry span or its instruction facts.
                        let pi = to_idx(edge.pred);
                        let (start, len) = at(self.block_state.assume_spans(), pi, (NONE, 0));
                        let mut out = EdgeRefinements::empty();
                        if start == NONE {
                            for inst in self.view.block(Block(edge.pred)) {
                                work += 1;
                                if self.view.op(inst) == Op::Assume {
                                    let cond = at(self.view.data, inst, NONE);
                                    self.derive_condition(edge.pred, cond, true, &mut out, &mut work);
                                }
                            }
                            let span = (to_u32(assumptions.len()), to_u32(out.len));
                            set_at(self.block_state.assume_spans_mut(), pi, span);
                            with alloc = scratch_alloc { assumptions.extend_from_slice(out.entries()); }
                        } else {
                            let offset = to_idx(start);
                            if let Some(entries) = assumptions.get(offset..offset + to_idx(len)) {
                                for entry in entries {
                                    out.push(entry.val, entry.fact, width_mask(self.width_of(to_idx(entry.val))));
                                }
                            }
                        }
                        self.derive_edge_refinements(edge, out, &mut work)
                    };
                    with alloc = scratch_alloc { edge_refs_buf.push(er); }
                }
            }

            if targets_only_b {
                if let [sole] = edges {
                    if let Some(&er) = edge_refs_buf.first().filter(|_| sole.pred != b) {
                        refs = er;
                    }
                } else if let Some((&first, rest)) = edges.split_first().filter(|_| do_multi_pred_refs) {
                    let first_er_opt = edge_refs_buf.first().filter(|er| !er.is_empty());
                    let mut cands = [NONE; MAX_EDGE_REFS * 2];
                    let mut n_cands: usize = 0;
                    let mut add_cand = |v: u32| {
                        if v == NONE || n_cands >= cands.len() {
                            return;
                        }
                        for i in 0..n_cands {
                            if at(&cands, i, NONE) == v {
                                return;
                            }
                        }
                        set_at(&mut cands, n_cands, v);
                        n_cands += 1;
                    };
                    if let Some(first_er) = first_er_opt {
                        for entry in first_er.entries() {
                            add_cand(entry.val);
                        }
                    }
                    let idom_b = at(self.cfg.idom, b_idx, NONE);
                    let mut walk_p = self.nearest_ref_dom_of(first.pred);
                    for _ in 0..4 {
                        if walk_p == NONE || (idom_b != NONE && self.cfg.is_dom(idom_b, walk_p)) {
                            break;
                        }
                        for entry in self.block_refs_slice(walk_p) {
                            add_cand(entry.val);
                        }
                        if walk_p == 0 {
                            break;
                        }
                        let parent_p = at(self.cfg.idom, to_idx(walk_p), NONE);
                        if parent_p == NONE || parent_p == walk_p {
                            break;
                        }
                        let next_p = self.nearest_ref_dom_of(parent_p);
                        if next_p == walk_p {
                            break;
                        }
                        walk_p = next_p;
                    }

                    for ci in 0..n_cands {
                        let cv = at(&cands, ci, NONE);
                        let cv_idx = to_idx(cv);
                        let w = self.width_of(cv_idx);
                        if w == 0 || !self.is_stable(cv_idx) {
                            continue;
                        }
                        let def_b = at(self.insts.owners(), cv_idx, NONE);
                        if def_b == NONE || def_b == b || !self.cfg.is_dom(b, def_b) {
                            continue;
                        }
                        let m = width_mask(w);
                        let mut acc = self.fact_at_block(first.pred, first_er_opt, cv_idx, &mut work);
                        if acc.is_unknown(m) {
                            continue;
                        }
                        for (ei, edge) in rest.iter().enumerate() {
                            let er_opt = edge_refs_buf.get(ei + 1).filter(|er| !er.is_empty());
                            let ef = self.fact_at_block(edge.pred, er_opt, cv_idx, &mut work);
                            acc = acc.meet(ef, m);
                            if acc.is_unknown(m) {
                                break;
                            }
                        }
                        if !acc.is_unknown(m) {
                            // Only store if tighter than what `idom[b]` already knows.
                            let parent_f = if idom_b != NONE {
                                self.direct_fact(idom_b, None, cv_idx, &mut work)
                            } else {
                                at(self.insts.base_facts(), cv_idx, ValFact::unknown(m))
                            };
                            if parent_f.refine(acc, m) != parent_f {
                                refs.push(cv, acc, m);
                            }
                        }
                    }
                }
            }

            // Record block `b`'s sparse refinements, stamp refined values, and update `nearest_ref_dom`.
            let prev_span = at(self.block_state.cur_spans(), b_idx, (0, 0));
            let prev_slice = self
                .cur_entries
                .get(to_idx(prev_span.0)..to_idx(prev_span.0).saturating_add(to_idx(prev_span.1)))
                .unwrap_or(&[]);
            if prev_slice != refs.entries() {
                changed = true;
            }
            let start = to_u32(self.next_entries.len());
            {
                let ref_stamps = self.inst_state.ref_stamps_mut();
                for entry in refs.entries() {
                    set_at(ref_stamps, to_idx(entry.val), self.cur_round_id);
                }
            }
            with alloc = scratch_alloc { self.next_entries.extend_from_slice(refs.entries()); }
            let rlen = to_u32(refs.entries().len());
            let nrd = if rlen > 0 {
                b
            } else if b == 0 {
                NONE
            } else {
                let idom_b = at(self.cfg.idom, b_idx, NONE);
                if idom_b != NONE { self.nearest_ref_dom_of(idom_b) } else { NONE }
            };
            {
                let (_, _, next_spans, next_nrds, blk_flags, _) = self.block_state.columns_mut();
                set_at(next_spans, b_idx, (start, rlen));
                set_at(next_nrds, b_idx, nrd);
                if let Some(slot) = blk_flags.get_mut(b_idx) {
                    *slot |= BLK_COMPUTED;
                }
            }

            // Update `Op::Param`s of block `b`.
            if has_params {
                if !targets_only_b || edges.is_empty() {
                    for param in params.start..params.end {
                        let w = self.width_of(param);
                        let next_f = if w == 0 { ValFact::UNKNOWN_ANY } else { ValFact::unknown(width_mask(w)) };
                        if !self.inst_flag(param, INST_VISITED)
                            || at(self.insts.base_facts(), param, ValFact::UNKNOWN_ANY) != next_f
                        {
                            set_at(self.insts.base_facts_mut(), param, next_f);
                            self.set_inst_flag(param, INST_VISITED, true);
                            changed = true;
                        }
                    }
                } else {
                    let n_params = params.end - params.start;
                    param_acc.clear();
                    for _ in 0..n_params {
                        with alloc = scratch_alloc { param_acc.push((ValFact::UNKNOWN_ANY, false)); }
                    }
                    for (ei, edge) in edges.iter().enumerate() {
                        let er_opt = edge_refs_buf.get(ei).filter(|er| !er.is_empty());
                        let args_start = to_idx(edge.args_start);
                        for (k, param) in (params.start..params.end).enumerate() {
                            if self.inst_flag(param, INST_WIDENED) {
                                continue;
                            }
                            let w = self.width_of(param);
                            if w == 0 {
                                continue;
                            }
                            let m = width_mask(w);
                            let raw_arg = at(self.view.extra, args_start.saturating_add(k), NONE);
                            let arg_idx = to_idx(raw_arg);
                            if raw_arg == NONE || arg_idx >= self.view.len() {
                                set_at(&mut param_acc, k, (ValFact::unknown(m), true));
                                continue;
                            }
                            if arg_idx == param {
                                // Self-copy edge adds no new values to the param's concrete set.
                                continue;
                            }
                            if !self.inst_flag(arg_idx, INST_VISITED) {
                                // Optimistically skip unvisited back-edge arg until visited in a
                                // subsequent round (verified by true fixpoint convergence).
                                continue;
                            }
                            let edge_f = self.fact_at_block(edge.pred, er_opt, arg_idx, &mut work);
                            if let Some(slot) = param_acc.get_mut(k) {
                                if !slot.1 {
                                    *slot = (edge_f, true);
                                } else {
                                    slot.0 = slot.0.meet(edge_f, m);
                                }
                            }
                        }
                    }
                    for (k, param) in (params.start..params.end).enumerate() {
                        let w = self.width_of(param);
                        if w == 0 {
                            self.set_inst_flag(param, INST_VISITED, true);
                            continue;
                        }
                        let m = width_mask(w);
                        let next_f = if self.inst_flag(param, INST_WIDENED) {
                            ValFact::unknown(m)
                        } else if let Some(&(acc_f, true)) = param_acc.get(k) {
                            acc_f.tighten(m)
                        } else {
                            ValFact::unknown(m)
                        };
                        let prev_f = at(self.insts.base_facts(), param, ValFact::unknown(m));
                        let was_visited = self.inst_flag(param, INST_VISITED);
                        if !was_visited || next_f != prev_f {
                            if was_visited && next_f != prev_f {
                                self.set_inst_flag(param, INST_PARAM_CHANGED, true);
                                if widen_changed_params {
                                    self.set_inst_flag(param, INST_WIDENED | INST_VISITED, true);
                                    set_at(self.insts.base_facts_mut(), param, ValFact::unknown(m));
                                    changed = true;
                                    continue;
                                }
                            }
                            set_at(self.insts.base_facts_mut(), param, next_f);
                            self.set_inst_flag(param, INST_VISITED, true);
                            changed = true;
                        }
                    }
                }
            }

            // Update non-param instructions of block `b`.
            let block_end = self.view.block(Block(b)).end;
            for inst in params.end..block_end {
                let next_f = self.eval_inst_in_block(b, inst, &mut work);
                let prev_f = at(self.insts.base_facts(), inst, ValFact::UNKNOWN_ANY);
                if !self.inst_flag(inst, INST_VISITED) || next_f != prev_f {
                    set_at(self.insts.base_facts_mut(), inst, next_f);
                    self.set_inst_flag(inst, INST_VISITED, true);
                    changed = true;
                }
            }
        }

        {
            let (cur_spans, cur_nrds, next_spans, next_nrds, _, _) = self.block_state.columns_mut();
            for (dst, &src) in cur_spans.iter_mut().zip(next_spans.iter()) {
                *dst = src;
            }
            for (dst, &src) in cur_nrds.iter_mut().zip(next_nrds.iter()) {
                *dst = src;
            }
        }
        swap_linear(&mut self.cur_entries, &mut self.next_entries);
        self.work = self.work.saturating_add(work);
        changed
    }
}

impl<'a, 'v, 'b, 'c, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for Analyzer<'v, 'b, 'c, 'id>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl<'id> ValueInfo<'id> {
    /// Runs unified abstract interpretation over `view` in branded allocator `alloc`.
    pub fn analyze<A: Allocator + Copy>(view: View<'_>, alloc: &BrandedAlloc<'id, A>) -> ValueInfo<'id> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        let len = view.len();
        let blocks = view.blocks();

        let mut insts = LinearGuard::new(
            InstExprSoa::from_elem_in(
                alloc,
                InstExprRow {
                    base_fact: ValFact::UNKNOWN_ANY,
                    op0: NONE,
                    op1: NONE,
                    op2: NONE,
                    owner: NONE,
                    expr_kind: ExprKind::None,
                    width: 0,
                    stable: true,
                },
                len,
            ),
            move |s| s.free(alloc),
        );

        {
            let (base_fact, op0, op1, op2, _, expr_kind, widths, stable) = insts.columns_mut();
            // Unlike a saved SSA value, a poll argument is supplied anew on
            // resume. Even a dominating condition cannot refine it across polls.
            let rebound = if blocks > 0 && view.ops.contains(&Op::Suspend.to_byte()) {
                view.params(Block(0))
            } else {
                0..0
            };
            for inst in 0..len {
                let op = view.op(inst);
                if op == Op::Uninit || rebound.contains(&inst) {
                    set_at(stable, inst, false);
                }
                let ty = Ty(at(view.tys, inst, 0));
                let w = scalar_int_width(ty, view.head.ptr_bits);
                set_at(widths, inst, to_u8(w));
                if w == 0 {
                    continue;
                }
                let m = width_mask(w);
                if let Some((c, _)) = read_iconst(&view, inst) {
                    set_at(base_fact, inst, ValFact::constant(c, m));
                } else {
                    set_at(base_fact, inst, ValFact::unknown(m));
                }
                if op != Op::Uninit {
                    let (kind, a, b, c) = extract_expr(&view, inst, w);
                    set_at(expr_kind, inst, kind);
                    set_at(op0, inst, a);
                    set_at(op1, inst, b);
                    set_at(op2, inst, c);
                }
            }
        }

        // Fast conservative fallback for empty or oversized CFGs (`blocks > MAX_BLOCKS`).
        if blocks == 0 || blocks > MAX_BLOCKS {
            return ValueInfo {
                inst_count: len,
                block_count: blocks,
                insts: LinearGuard::dismiss(insts),
                block_dom: BlockDomSoa::new(),
                has_ref: Vec::new(),
                val_ref_off: Vec::new(),
                val_ref_entries: Vec::new(),
                #[cfg(test)]
                analyze_work: 0,
            };
        }

        let inner = CfgAnalysis::build(&view, *alloc.alloc());
        if !inner.dom_settled {
            return ValueInfo {
                inst_count: len,
                block_count: blocks,
                insts: LinearGuard::dismiss(insts),
                block_dom: BlockDomSoa::new(),
                has_ref: Vec::new(),
                val_ref_off: Vec::new(),
                val_ref_entries: Vec::new(),
                #[cfg(test)]
                analyze_work: 0,
            };
        }
        let cfg = LinearGuard::new(CompactCfg::build(&view, &inner, alloc), move |c| c.free(alloc));

        {
            let owners = insts.owners_mut();
            for b in 0..blocks {
                let b_u32 = to_u32(b);
                for inst in view.block(Block(b_u32)) {
                    set_at(owners, inst, b_u32);
                }
            }
        }

        // Mark strictly-acyclic 1- or 2-predecessor block parameters for local re-evaluation.
        {
            let (_, op0, op1, _, _, expr_kind, widths, _) = insts.columns_mut();
            for &b in inner.rpo.iter() {
                let b_idx = to_idx(b);
                if !at(&cfg.targets_only, b_idx, false) {
                    continue;
                }
                let edges = cfg.incoming_of(b);
                if edges.is_empty() || edges.len() > 2 {
                    continue;
                }
                let b_ord = inner.rpo_num(b);
                let all_earlier = edges.iter().all(|e| inner.rpo_num(e.pred) < b_ord);
                if !all_earlier {
                    continue;
                }
                let params = view.params(Block(b));
                for (k, param) in (params.start..params.end).enumerate() {
                    if at(widths, param, 0) == 0 {
                        continue;
                    }
                    let p_u32 = to_u32(param);
                    let a0 = edges
                        .first()
                        .map_or(NONE, |e| at(view.extra, to_idx(e.args_start).saturating_add(k), NONE));
                    let a1 = edges
                        .get(1)
                        .map_or(NONE, |e| at(view.extra, to_idx(e.args_start).saturating_add(k), NONE));
                    if a0 != NONE && a0 != p_u32 && a1 != p_u32 {
                        set_at(expr_kind, param, ExprKind::AcyclicParam);
                        set_at(op0, param, a0);
                        set_at(op1, param, a1);
                    }
                }
            }
        }

        let inst_state = LinearGuard::new(
            AnalyzeInstSoa::from_elem_in(alloc, AnalyzeInstRow { ref_stamp: 0, flags: 0 }, len),
            move |s| s.free(alloc),
        );
        let block_state = LinearGuard::new(
            AnalyzeBlockSoa::from_elem_in(
                alloc,
                AnalyzeBlockRow {
                    cur_span: (0u32, 0u32),
                    cur_nearest_ref_dom: NONE,
                    next_span: (0u32, 0u32),
                    next_nearest_ref_dom: NONE,
                    assume_span: (NONE, 0),
                    flags: 0,
                },
                blocks,
            ),
            move |s| s.free(alloc),
        );
        let mut analyzer = LinearGuard::new(
            Analyzer {
                view: &view,
                cfg: &cfg,
                insts: LinearGuard::dismiss(insts),
                inst_state: LinearGuard::dismiss(inst_state),
                block_state: LinearGuard::dismiss(block_state),
                cur_entries: Vec::new(),
                next_entries: Vec::new(),
                cur_round_id: 0,
                min_active_round: 1,
                work: 0,
            },
            move |a| a.free(alloc),
        );

        // Constants are immediately visited; entry params & non-target params are visited at unknown.
        for inst in 0..len {
            if read_iconst(&view, inst).is_some() {
                analyzer.set_inst_flag(inst, INST_VISITED, true);
            }
        }

        let mut converged = false;
        for _ in 0..MAX_ROUNDS {
            if !analyzer.run_round(false, alloc) {
                converged = true;
                break;
            }
        }

        // If optimistic iteration did not reach fixpoint in `MAX_ROUNDS`, soundly widen every
        // non-converged `Op::Param` to `unknown(mask)` and stabilize to true fixpoint.
        if !converged {
            for inst in 0..len {
                if analyzer.inst_flag(inst, INST_PARAM_CHANGED) {
                    let w = analyzer.width_of(inst);
                    analyzer.set_inst_flag(inst, INST_WIDENED, true);
                    if w > 0 {
                        set_at(analyzer.insts.base_facts_mut(), inst, ValFact::unknown(width_mask(w)));
                    }
                }
            }
            for _ in 0..MAX_STABILIZE_ROUNDS {
                if !analyzer.run_round(true, alloc) {
                    converged = true;
                    break;
                }
            }
        }

        // Unconditional soundness backstop: if a pathological graph still did not converge,
        // reset every `Op::Param` to `unknown(mask)` and run one non-optimistic forward RPO pass.
        if !converged {
            for inst in 0..len {
                let w = analyzer.width_of(inst);
                let is_const = read_iconst(&view, inst).is_some();
                if view.op(inst) == Op::Param {
                    analyzer.set_inst_flag(inst, INST_WIDENED | INST_VISITED, true);
                    if w > 0 {
                        set_at(analyzer.insts.base_facts_mut(), inst, ValFact::unknown(width_mask(w)));
                    }
                } else if !is_const {
                    analyzer.set_inst_flag(inst, INST_VISITED, false);
                    if w > 0 {
                        set_at(analyzer.insts.base_facts_mut(), inst, ValFact::unknown(width_mask(w)));
                    }
                }
            }
            {
                let (cur_spans, cur_nrds, _, _, _, _) = analyzer.block_state.columns_mut();
                cur_spans.fill((0, 0));
                cur_nrds.fill(NONE);
            }
            analyzer.cur_entries.clear();
            let _ = analyzer.run_round(true, alloc);
        }

        // Compute `block_dom` (`dom_tin`, `dom_tout`, `nearest_ref_dom`) in one O(B) RPO pass.
        let mut block_dom = LinearGuard::new(
            BlockDomSoa::from_elem_in(
                alloc,
                BlockDomRow { dom_tin: NONE, dom_tout: NONE, nearest_ref_dom: NONE },
                blocks,
            ),
            move |s| s.free(alloc),
        );
        {
            let (dom_tins, dom_touts, nearest_ref_doms) = block_dom.columns_mut();
            for (dst, &src) in dom_tins.iter_mut().zip(inner.dom_tins().iter()) {
                *dst = src;
            }
            for (dst, &src) in dom_touts.iter_mut().zip(inner.dom_touts().iter()) {
                *dst = src;
            }
            let cur_spans = analyzer.block_state.cur_spans();
            for &b in inner.rpo.iter() {
                let b_idx = to_idx(b);
                let (_, rlen) = at(cur_spans, b_idx, (0, 0));
                let nrd = if rlen > 0 {
                    b
                } else if b == 0 {
                    NONE
                } else {
                    let idom_b = inner.idom(b);
                    if idom_b != NONE { at(nearest_ref_doms, to_idx(idom_b), NONE) } else { NONE }
                };
                set_at(nearest_ref_doms, b_idx, nrd);
            }
        }

        // Pack sparse refinements into an inverted value-indexed CSR ordered by dominator DFS
        // preorder (`dom_tin` strictly increasing per value), with `has_ref` bitset and
        // pre-accumulated virtual dom-tree ancestor links (`parent_rel`).
        let mut has_ref = LinearGuard::new(
            if analyzer.cur_entries.is_empty() {
                Vec::new()
            } else {
                with alloc = scratch_alloc { Vec::from_elem(0u64, crate::arith::ceil_div_usize(len, 64)) }
            },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        let mut val_ref_off = LinearGuard::new(
            if analyzer.cur_entries.is_empty() {
                Vec::new()
            } else {
                with alloc = scratch_alloc { Vec::from_elem(0u32, len + 1) }
            },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        let mut val_ref_entries = LinearGuard::new(Vec::new(), move |v: Vec<_>| with alloc = scratch_alloc { v.free() });
        if !analyzer.cur_entries.is_empty() {
            let cur_spans = analyzer.block_state.cur_spans();
            for &b in cfg.dom_preorder.iter() {
                let (s, l) = at(cur_spans, to_idx(b), (0, 0));
                let s_idx = to_idx(s);
                let e_idx = s_idx.saturating_add(to_idx(l));
                if let Some(slice) = analyzer.cur_entries.get(s_idx..e_idx) {
                    for entry in slice {
                        let v = to_idx(entry.val);
                        if v < len {
                            if let Some(c) = val_ref_off.get_mut(v + 1) {
                                *c += 1;
                            }
                            if let Some(word) = has_ref.get_mut(v >> 6) {
                                *word |= 1u64 << (v & 63);
                            }
                        }
                    }
                }
            }
            for v in 0..len {
                let prev = at(val_ref_off.as_slice(), v, 0);
                if let Some(cur) = val_ref_off.get_mut(v + 1) {
                    *cur += prev;
                }
            }
            let total_refs = to_idx(at(val_ref_off.as_slice(), len, 0));
            with alloc = scratch_alloc { val_ref_entries.resize(total_refs, ValRefEntry::EMPTY); }
            let mut val_csr = LinearGuard::new(
                with alloc = scratch_alloc { Soa::<(u32, u32)>::from_elem((0u32, NONE), len) },
                move |s: Soa<(u32, u32)>| with alloc = scratch_alloc { s.free() },
            );
            let (val_fill, val_top) = val_csr.columns_mut();
            let widths = analyzer.insts.widths();

            for &b in cfg.dom_preorder.iter() {
                let b_idx = to_idx(b);
                let b_tin = inner.dom_tin(b);
                let b_tout = at(inner.dom_touts(), b_idx, 0);
                if b_tin == NONE {
                    continue;
                }
                let (s, l) = at(cur_spans, b_idx, (0, 0));
                let s_idx = to_idx(s);
                let e_idx = s_idx.saturating_add(to_idx(l));
                if let Some(slice) = analyzer.cur_entries.get(s_idx..e_idx) {
                    for entry in slice {
                        let v = to_idx(entry.val);
                        if v >= len {
                            continue;
                        }
                        let start = to_idx(at(val_ref_off.as_slice(), v, 0));
                        let count = to_idx(at(val_fill, v, 0));
                        let mut p = at(val_top, v, NONE);
                        while p != NONE {
                            let pe = at(val_ref_entries.as_slice(), start + to_idx(p), ValRefEntry::EMPTY);
                            if pe.tout >= b_tout {
                                break;
                            }
                            let next_p = pe.parent_rel;
                            if next_p == p {
                                p = NONE;
                                break;
                            }
                            p = next_p;
                        }
                        let m = width_mask(u32::from(at(widths, v, 0)));
                        // Merge two consecutive equal-length jumps plus the new edge.
                        // This skew binary decomposition costs one link per entry and
                        // lets queries skip entire expired subtrees in logarithmic time.
                        let mut jump_rel = p;
                        let mut jump_len = u32::from(p != NONE);
                        let cum_fact = if p != NONE {
                            let pe = at(val_ref_entries.as_slice(), start + to_idx(p), ValRefEntry::EMPTY);
                            if pe.jump_rel != NONE {
                                if let Some(mid) = start.checked_add(to_idx(pe.jump_rel))
                                    .and_then(|i| val_ref_entries.get(i))
                                {
                                    if mid.jump_len == pe.jump_len {
                                        jump_rel = mid.jump_rel;
                                        jump_len = 1 + 2 * pe.jump_len;
                                    }
                                }
                            }
                            pe.fact.refine(entry.fact, m)
                        } else {
                            entry.fact.tighten(m)
                        };
                        set_at(
                            val_ref_entries.as_mut_slice(),
                            start + count,
                            ValRefEntry { tin: b_tin, tout: b_tout, parent_rel: p, jump_rel, jump_len, fact: cum_fact },
                        );
                        set_at(val_top, v, to_u32(count));
                        set_at(val_fill, v, to_u32(count + 1));
                    }
                }
            }
        }

        #[cfg(test)]
        let analyze_work = analyzer.work;
        #[cfg(not(test))]
        let _ = analyzer.work;

        let insts = LinearGuard::dismiss(analyzer).into_insts(alloc);
        ValueInfo {
            inst_count: len,
            block_count: blocks,
            insts,
            block_dom: LinearGuard::dismiss(block_dom),
            has_ref: LinearGuard::dismiss(has_ref),
            val_ref_off: LinearGuard::dismiss(val_ref_off),
            val_ref_entries: LinearGuard::dismiss(val_ref_entries),
            #[cfg(test)]
            analyze_work,
        }
    }

    /// Lazily populates `slot` with [`ValueInfo::analyze`] if `None` and returns a shared
    /// reference, preserving linearity with zero implicit drop.
    pub fn get_or_analyze<'s, A: Allocator + Copy>(
        #[blaze::consumes] slot: &'s mut Option<Self>,
        view: View<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> &'s Self {
        slot.get_or_insert_with(|| Self::analyze(view, alloc))
    }

    /// Consumes `self`, freeing all owned SoA and CSR buffers in `alloc` (panic-safe).
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        let Self { insts, block_dom, has_ref, val_ref_off, val_ref_entries, .. } = self;
        let _entries = LinearGuard::new(val_ref_entries, move |v: Vec<_>| with alloc = scratch_alloc { v.free() });
        let _off = LinearGuard::new(val_ref_off, move |v: Vec<_>| with alloc = scratch_alloc { v.free() });
        let _has_ref = LinearGuard::new(has_ref, move |v: Vec<_>| with alloc = scratch_alloc { v.free() });
        let _block_dom = LinearGuard::new(block_dom, move |v| v.free(alloc));
        insts.free(alloc);
    }

    #[inline]
    fn width_of(&self, inst: usize) -> u32 {
        u32::from(at(self.insts.widths(), inst, 0))
    }

    #[inline]
    fn is_stable(&self, inst: usize) -> bool {
        at(self.insts.stables(), inst, false)
    }

    #[inline]
    fn value_has_ref(&self, val: usize) -> bool {
        let word = at(&self.has_ref, val >> 6, 0u64);
        (word & (1u64 << (val & 63))) != 0
    }

    /// Only field one of a checked scalar pair decodes to an overflow flag.
    pub(super) fn overflow_operands(&self, inst: usize) -> Option<(Op, u32, u32, u32)> {
        let op = self.insts.expr_kinds().get(inst)?.to_op();
        let Transfer::Overflow(..) = transfer(op) else {
            return None;
        };
        let lhs = *self.insts.op0s().get(inst)?;
        let rhs = *self.insts.op1s().get(inst)?;
        Some((op, self.width_of(to_idx(lhs)), lhs, rhs))
    }

    /// `true` when full dominator + abstract-interpretation analysis ran (i.e., `base_fact`
    /// already incorporates each instruction's defining-block facts and refinements).
    #[inline]
    pub(crate) fn has_dom_analysis(&self) -> bool {
        !self.block_dom.is_empty()
    }

    /// Accumulated work steps performed during [`Self::analyze`], for complexity tests.
    #[cfg(test)]
    #[inline]
    pub(super) fn analyze_work(&self) -> u64 {
        self.analyze_work
    }

    /// O(1) reject via `has_ref` bitset, else O(log K) virtual dom-tree lookup over `val`'s
    /// inverted CSR refinements (`val_ref_off` / `val_ref_entries`).
    fn dom_ref(&self, b: u32, val: u32, mask: u128, work: &mut u64) -> ValFact {
        let v_idx = to_idx(val);
        if !self.value_has_ref(v_idx) {
            return ValFact::unknown(mask);
        }
        let b_idx = to_idx(b);
        let b_tin = at(self.block_dom.dom_tins(), b_idx, NONE);
        if b_tin == NONE {
            return ValFact::unknown(mask);
        }
        let b_tout = at(self.block_dom.dom_touts(), b_idx, 0);
        let s = to_idx(at(&self.val_ref_off, v_idx, 0));
        let e = to_idx(at(&self.val_ref_off, v_idx + 1, 0));
        let Some(slice) = self.val_ref_entries.get(s..e) else {
            return ValFact::unknown(mask);
        };
        if slice.is_empty() {
            return ValFact::unknown(mask);
        }
        let pos = slice.partition_point(|entry| {
            *work += 1;
            entry.tin <= b_tin
        });
        if pos == 0 {
            return ValFact::unknown(mask);
        }
        let mut idx = pos - 1;
        for _ in 0..slice.len() {
            *work += 1;
            let Some(entry) = slice.get(idx) else {
                break;
            };
            if entry.tout >= b_tout {
                return entry.fact;
            }
            // A jump is safe only when its endpoint also fails to contain b.
            let jump = to_idx(entry.jump_rel);
            if jump < idx && slice.get(jump).is_some_and(|target| target.tout < b_tout) {
                idx = jump;
                continue;
            }
            let parent = entry.parent_rel;
            if parent == NONE {
                break;
            }
            let p_idx = to_idx(parent);
            if p_idx >= idx {
                break;
            }
            idx = p_idx;
        }
        ValFact::unknown(mask)
    }

    #[inline]
    fn direct_fact(&self, b: u32, inst: usize, work: &mut u64) -> ValFact {
        let w = self.width_of(inst);
        if w == 0 {
            return ValFact::UNKNOWN_ANY;
        }
        let m = width_mask(w);
        if !self.is_stable(inst) {
            return ValFact::unknown(m);
        }
        let base = at(self.insts.base_facts(), inst, ValFact::unknown(m));
        if self.block_dom.is_empty() || to_idx(b) >= self.block_count {
            return base;
        }
        base.refine(self.dom_ref(b, to_u32(inst), m, work), m)
    }

    /// Global flow-insensitive fact of `inst` (O(1) lookup, without dominator-branch walk).
    #[inline]
    pub fn base_fact(&self, inst: usize) -> ValFact {
        at(self.insts.base_facts(), inst, ValFact::UNKNOWN_ANY)
    }

    /// `true` when `inst` is globally provably in `{0, 1}` (O(1), suitable for `egraph.rs`).
    #[inline]
    pub fn is_bool_01_global(&self, inst: usize) -> bool {
        self.width_of(inst) > 0 && self.base_fact(inst).is_bool_01()
    }

    /// `true` when block `anc` dominates `block` in the reachable CFG (O(1) Euler-tour test).
    #[inline]
    pub fn dominates(&self, anc: Block, block: Block) -> bool {
        if self.block_dom.is_empty() {
            return anc == block && to_idx(anc.0) < self.block_count;
        }
        let a_idx = to_idx(anc.0);
        let b_idx = to_idx(block.0);
        let tins = self.block_dom.dom_tins();
        let touts = self.block_dom.dom_touts();
        let a_tin = at(tins, a_idx, NONE);
        let b_tin = at(tins, b_idx, NONE);
        a_tin != NONE
            && b_tin != NONE
            && a_tin <= b_tin
            && at(touts, b_idx, 0) <= at(touts, a_idx, 0)
    }

    fn fact_at_with_memo(&self, block: Block, inst: usize, memo: &mut EvalMemo, work: &mut u64) -> ValFact {
        if inst >= self.inst_count {
            return ValFact::UNKNOWN_ANY;
        }
        let b = block.0;
        let b_idx = to_idx(b);
        let tins = self.block_dom.dom_tins();
        let nrds = self.block_dom.nearest_ref_doms();
        let owners = self.insts.owners();
        let has_dom = !self.block_dom.is_empty() && at(tins, b_idx, NONE) != NONE;
        let b_nrd = if has_dom { at(nrds, b_idx, NONE) } else { NONE };
        eval_expr_at(
            &self.insts,
            inst,
            memo,
            work,
            |v, w| {
                let fact = self.direct_fact(b, v, w);
                let owner_v = at(owners, v, NONE);
                let early_stop = has_dom
                    && owner_v != NONE
                    && at(tins, to_idx(owner_v), NONE) != NONE
                    && at(nrds, to_idx(owner_v), NONE) == b_nrd;
                (fact, early_stop)
            },
        )
    }

    /// Sound [`ValFact`] of `inst` when observed inside `block`.
    ///
    /// Re-evaluates local scalar expressions up to depth `<= 6` using `block`'s dominator-scoped
    /// refinements, a 16-slot stack DAG memo, and O(1) `nearest_ref_dom` early-stop.
    pub fn fact_at(&self, block: Block, inst: usize) -> ValFact {
        let mut memo = EvalMemo::new();
        let mut work = 0u64;
        self.fact_at_with_memo(block, inst, &mut memo, &mut work)
    }

    /// [`Self::fact_at`] accumulating exact evaluation + lookup steps into `work` (test-only).
    #[cfg(test)]
    pub(super) fn fact_at_counted(&self, block: Block, inst: usize, work: &mut u64) -> ValFact {
        let mut memo = EvalMemo::new();
        self.fact_at_with_memo(block, inst, &mut memo, work)
    }

    /// Provable [`KnownBits`] of `inst` inside `block`.
    #[inline]
    pub fn known_bits(&self, block: Block, inst: usize) -> KnownBits {
        self.fact_at(block, inst).bits
    }

    /// Provable unsigned inclusive [`ConstRange`] of `inst` inside `block`.
    #[inline]
    pub fn range(&self, block: Block, inst: usize) -> ConstRange {
        self.fact_at(block, inst).range
    }

    /// `true` when `inst` is provably `!= 0` inside `block`.
    #[inline]
    pub fn is_nonzero(&self, block: Block, inst: usize) -> bool {
        self.width_of(inst) > 0 && self.fact_at(block, inst).is_nonzero()
    }

    /// `true` when `inst` is provably in `{0, 1}` inside `block`.
    #[inline]
    pub fn is_bool_01(&self, block: Block, inst: usize) -> bool {
        self.width_of(inst) > 0 && self.fact_at(block, inst).is_bool_01()
    }

    /// Provable unsigned `u64` upper bound of `inst` inside `block`, if it fits in `u64`.
    #[inline]
    pub fn max_u64(&self, block: Block, inst: usize) -> Option<u64> {
        if self.width_of(inst) == 0 {
            return None;
        }
        self.fact_at(block, inst).max_u64()
    }

    /// Evaluates `icmp(cond, lhs, rhs)` inside `block`, returning `Some(true)` / `Some(false)`
    /// whenever the comparison is statically decided by [`KnownBits`] or [`ConstRange`].
    /// Shares one 16-slot stack DAG memo across both operands.
    pub fn eval_icmp(&self, block: Block, cond: IntCond, lhs: usize, rhs: usize) -> Option<bool> {
        let w = self.width_of(lhs);
        if w == 0 || w != self.width_of(rhs) {
            return None;
        }
        if lhs == rhs && self.is_stable(lhs) {
            return Some(matches!(
                cond,
                IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge
            ));
        }
        let mut memo = EvalMemo::new();
        let mut work = 0u64;
        let fa = self.fact_at_with_memo(block, lhs, &mut memo, &mut work);
        let fb = self.fact_at_with_memo(block, rhs, &mut memo, &mut work);
        eval_icmp_facts(cond, w, fa, fb)
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ValueInfo<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

#[cfg(test)]
mod tests {
    use crate::simplify::must_ok;
    use blaze_own::{Alloc, BrandedAlloc, Erased, LinearGuard, testing::TestHeap};
    use crate::{GuardedVec, simplify::scratch_vec};

    use super::{ConstRange, KnownBits, ValFact, ValueInfo, eval_icmp_facts, eval_op_fact, width_mask};
    use crate::{
        Block, BlockKind, Flags, IntCond, Op, Ty,
        arith::{binary, compare, convert, unary},
        builder::{Builder, Full, Param, Variadic},
        func::Conv,
    };

    #[test]
    fn xor_range_known_nonzero_positive_and_negative_controls() {
        // Positive: `(a ^ ((pos & 0x3fffff) | 0x400000 | (tag << 23))) <u 0x400000` proves bit 22
        // of `a` is `1`, so `a != 0` and `a == 0 -> false` on `hit`, while unrefined on `miss`.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I32)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let [entry, hit, miss] = [(); 3].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let (a, pos, tag) = (b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32));
        let a64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, a);
        let zero = b.iconst(Ty::I32, 0);
        let zero64 = b.iconst(Ty::I64, 0);
        let low_mask = b.iconst(Ty::I32, 0x3f_ffff);
        let bit22 = b.iconst(Ty::I32, 0x40_0000);
        let sh23 = b.iconst(Ty::I32, 23);
        let pos_lo = b.binary(Op::And, Flags::NONE, pos, low_mask);
        let with_bit = b.binary(Op::Or, Flags::NONE, pos_lo, bit22);
        let tag_hi = b.binary(Op::Shl, Flags::NONE, tag, sh23);
        let entry_val = b.binary(Op::Or, Flags::NONE, with_bit, tag_hi);
        let diff = b.binary(Op::Xor, Flags::NONE, a, entry_val);
        let cond = b.icmp(IntCond::Ult, diff, bit22);
        b.br(Flags::NONE, cond, (hit, &[]), (miss, &[]));

        b.begin(hit);
        let _eq0 = b.icmp(IntCond::Eq, a, zero);
        let _eq0_64 = b.icmp(IntCond::Eq, a64, zero64);
        b.ret(&[a]);

        b.begin(miss);
        let mret = b.iconst(Ty::I32, 0);
        b.ret(&[mret]);

        let func = must_ok(b.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info = LinearGuard::new(ValueInfo::analyze(func.view(), balloc), |v| v.free(balloc));

            assert!(info.is_nonzero(hit, a.index()));
            assert_ne!(info.known_bits(hit, a.index()).ones & 0x40_0000, 0);
            assert_eq!(info.eval_icmp(hit, IntCond::Eq, a.index(), zero.index()), Some(false));
            assert_eq!(info.eval_icmp(hit, IntCond::Ne, a.index(), zero.index()), Some(true));
            assert_eq!(info.eval_icmp(hit, IntCond::Uge, a.index(), bit22.index()), Some(true));
            // Widened `a64 = zext(a)` also proves `a64 != 0` in `hit`.
            assert!(info.is_nonzero(hit, a64.index()));
            assert_eq!(info.eval_icmp(hit, IntCond::Eq, a64.index(), zero64.index()), Some(false));
            // On `miss`, `a` is NOT proven nonzero.
            assert!(!info.is_nonzero(miss, a.index()));
            assert_eq!(info.eval_icmp(miss, IntCond::Eq, a.index(), zero.index()), None);
        });

        // Negative control: bit 21 (`0x20_0000`) is strictly below bound `0x40_0000`, so `a == 0`
        // is satisfiable (`y = 0`) and MUST NOT be reported nonzero.
        let mut bn = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig_n = bn.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        bn.set_signature(sig_n);
        let [en, hn, mn] = [(); 3].map(|_| bn.create_block(BlockKind::Normal));
        bn.begin(en);
        let (an, yn) = (bn.param(Ty::I32), bn.param(Ty::I32));
        let zn = bn.iconst(Ty::I32, 0);
        let bit21 = bn.iconst(Ty::I32, 0x20_0000);
        let bound = bn.iconst(Ty::I32, 0x40_0000);
        let tagged = bn.binary(Op::Or, Flags::NONE, yn, bit21);
        let diff_n = bn.binary(Op::Xor, Flags::NONE, an, tagged);
        let cond_n = bn.icmp(IntCond::Ult, diff_n, bound);
        bn.br(Flags::NONE, cond_n, (hn, &[]), (mn, &[]));
        bn.begin(hn);
        bn.ret(&[an]);
        bn.begin(mn);
        bn.ret(&[zn]);

        let func_n = must_ok(bn.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info_n = LinearGuard::new(ValueInfo::analyze(func_n.view(), balloc), |v| v.free(balloc));
            assert!(!info_n.is_nonzero(hn, an.index()));
            assert_eq!(info_n.eval_icmp(hn, IntCond::Eq, an.index(), zn.index()), None);
        });

        // `Lshr(Xor(a, b), 22) == 0` and `And(Xor(a, b), 0xffc0_0000) == 0` forms also propagate bits.
        let mut bl = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig_l = bl.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        bl.set_signature(sig_l);
        let [el, hl, ml] = [(); 3].map(|_| bl.create_block(BlockKind::Normal));
        bl.begin(el);
        let (al, yl) = (bl.param(Ty::I32), bl.param(Ty::I32));
        let zl = bl.iconst(Ty::I32, 0);
        let sh22 = bl.iconst(Ty::I32, 22);
        let b22l = bl.iconst(Ty::I32, 0x40_0000);
        let tag_l = bl.binary(Op::Or, Flags::NONE, yl, b22l);
        let x_l = bl.binary(Op::Xor, Flags::NONE, al, tag_l);
        let hi_l = bl.binary(Op::Lshr, Flags::NONE, x_l, sh22);
        let c_l = bl.icmp(IntCond::Eq, hi_l, zl);
        bl.br(Flags::NONE, c_l, (hl, &[]), (ml, &[]));
        bl.begin(hl);
        bl.ret(&[al]);
        bl.begin(ml);
        bl.ret(&[zl]);

        let func_l = must_ok(bl.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info_l = LinearGuard::new(ValueInfo::analyze(func_l.view(), balloc), |v| v.free(balloc));
            assert!(info_l.is_nonzero(hl, al.index()));
            assert_ne!(info_l.known_bits(hl, al.index()).ones & 0x40_0000, 0);
            assert!(!info_l.is_nonzero(ml, al.index()));
        });
    }

    #[test]
    fn xor_range_two_pred_merge_with_and_without_zero_edge() {
        // Positive 2-pred merge: both edges satisfy XOR-range with bit 22 set.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I32)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let [entry, check1, hit, miss] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let (pl0, y0, pl1, y1) = (b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32));
        let bit22 = b.iconst(Ty::I32, 0x40_0000);
        let max_lo = b.iconst(Ty::I32, 0x3f_ffff);
        let el0 = b.binary(Op::Or, Flags::NONE, y0, bit22);
        let d0 = b.binary(Op::Xor, Flags::NONE, pl0, el0);
        let hit0 = b.icmp(IntCond::Ult, d0, bit22);
        b.br(Flags::NONE, hit0, (hit, &[pl0]), (check1, &[]));

        b.begin(check1);
        let el1 = b.binary(Op::Or, Flags::NONE, y1, bit22);
        let d1 = b.binary(Op::Xor, Flags::NONE, pl1, el1);
        let hit1 = b.icmp(IntCond::Ule, d1, max_lo);
        b.br(Flags::NONE, hit1, (hit, &[pl1]), (miss, &[]));

        b.begin(hit);
        let prev_entry = b.param(Ty::I32);
        let zero = b.iconst(Ty::I32, 0);
        b.ret(&[prev_entry]);

        b.begin(miss);
        let mret = b.iconst(Ty::I32, 0);
        b.ret(&[mret]);

        let func = must_ok(b.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info = LinearGuard::new(ValueInfo::analyze(func.view(), balloc), |v| v.free(balloc));
            assert!(info.is_nonzero(hit, prev_entry.index()));
            assert_ne!(info.known_bits(hit, prev_entry.index()).ones & 0x40_0000, 0);
            assert_eq!(info.eval_icmp(hit, IntCond::Eq, prev_entry.index(), zero.index()), Some(false));
            assert_eq!(info.eval_icmp(hit, IntCond::Ne, prev_entry.index(), zero.index()), Some(true));
        });

        // Negative 2-pred merge: one edge satisfies XOR-range, the other passes `0`.
        let mut bn = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig_n = bn.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        bn.set_signature(sig_n);
        let [en, fallback, hn] = [(); 3].map(|_| bn.create_block(BlockKind::Normal));
        bn.begin(en);
        let (p0, yy0) = (bn.param(Ty::I32), bn.param(Ty::I32));
        let b22 = bn.iconst(Ty::I32, 0x40_0000);
        let e0 = bn.binary(Op::Or, Flags::NONE, yy0, b22);
        let dx = bn.binary(Op::Xor, Flags::NONE, p0, e0);
        let h0 = bn.icmp(IntCond::Ult, dx, b22);
        bn.br(Flags::NONE, h0, (hn, &[p0]), (fallback, &[]));

        bn.begin(fallback);
        let z_arg = bn.iconst(Ty::I32, 0);
        bn.jump((hn, &[z_arg]));

        bn.begin(hn);
        let merged = bn.param(Ty::I32);
        let zn = bn.iconst(Ty::I32, 0);
        bn.ret(&[merged]);

        let func_n = must_ok(bn.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info_n = LinearGuard::new(ValueInfo::analyze(func_n.view(), balloc), |v| v.free(balloc));
            assert!(!info_n.is_nonzero(hn, merged.index()));
            assert_eq!(info_n.eval_icmp(hn, IntCond::Eq, merged.index(), zn.index()), None);
        });
    }

    #[test]
    fn dominating_offset_lt_8_bounds_select_shift_and_negative_control() {
        // Positive: `offset < 8` dominates `guarded`, where `sel = select(offset == 3, 9, offset << 1)`
        // (even defined in `entry` before the branch!) must yield `max_u64 == Some(14)`.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, guarded, unguarded] = [(); 3].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let offset = b.param(Ty::I64);
        let c1 = b.iconst(Ty::I64, 1);
        let c3 = b.iconst(Ty::I64, 3);
        let c8 = b.iconst(Ty::I64, 8);
        let c9 = b.iconst(Ty::I64, 9);
        let shl = b.binary(Op::Shl, Flags::NONE, offset, c1);
        let is3 = b.icmp(IntCond::Eq, offset, c3);
        let sel = b.select(Flags::NONE, is3, c9, shl);
        let lt8 = b.icmp(IntCond::Ult, offset, c8);
        b.br(Flags::NONE, lt8, (guarded, &[]), (unguarded, &[]));

        b.begin(guarded);
        b.ret(&[sel]);

        b.begin(unguarded);
        b.ret(&[sel]);

        let func = must_ok(b.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info = LinearGuard::new(ValueInfo::analyze(func.view(), balloc), |v| v.free(balloc));

            assert_eq!(info.max_u64(guarded, offset.index()), Some(7));
            assert_eq!(info.max_u64(guarded, shl.index()), Some(14));
            assert_eq!(info.max_u64(guarded, sel.index()), Some(14));
            assert_eq!(info.range(guarded, sel.index()), ConstRange { lo: 0, hi: 14 });
            assert_eq!(info.known_bits(guarded, offset.index()).zeros, !7u128);

            // Negative control on `entry` and `unguarded` (no `< 8` guard): upper bound must exceed 64.
            assert!(info.max_u64(entry, sel.index()).map_or(true, |m| m > 64));
            assert!(info.max_u64(unguarded, sel.index()).map_or(true, |m| m > 64));
            // On `unguarded`, `!(offset < 8)` implies `offset >= 8` (nonzero).
            assert!(info.is_nonzero(unguarded, offset.index()));
            assert_eq!(info.range(unguarded, offset.index()).lo, 8);
        });
    }

    #[test]
    fn sub_range_check_refines_lo_and_hi() {
        // `(x - 4) <u 6` => `x in [4, 9]` (nonzero and upper-bounded by 9).
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let [entry, in_range, out_range] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let x = b.param(Ty::I32);
        let c4 = b.iconst(Ty::I32, 4);
        let c6 = b.iconst(Ty::I32, 6);
        let diff = b.binary(Op::Sub, Flags::NONE, x, c4);
        let ok = b.icmp(IntCond::Ult, diff, c6);
        b.br(Flags::NONE, ok, (in_range, &[]), (out_range, &[]));
        b.begin(in_range);
        b.ret(&[x]);
        b.begin(out_range);
        b.ret(&[c4]);

        let func = must_ok(b.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info = LinearGuard::new(ValueInfo::analyze(func.view(), balloc), |v| v.free(balloc));
            assert_eq!(info.range(in_range, x.index()), ConstRange { lo: 4, hi: 9 });
            assert!(info.is_nonzero(in_range, x.index()));
            assert_eq!(info.max_u64(in_range, x.index()), Some(9));
        });
    }

    #[test]
    fn cyclic_bool_01_loop_param_positive_and_negative_controls() {
        // Positive: loop with BOTH a growing counter `i = i + 1` (must widen soundly!) AND a
        // cyclic `{0, 1}` param `was_rep` initialized to `0` and updated by `select(cond, 1, was_rep)`.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I1)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let (n, flag) = (b.param(Ty::I64), b.param(Ty::I1));
        let zero64 = b.iconst(Ty::I64, 0);
        let zero32 = b.iconst(Ty::I32, 0);
        b.jump((header, &[zero64, zero32]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let was_rep = b.param(Ty::I32);
        let more = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, more, (body, &[]), (exit, &[]));

        b.begin(body);
        let one64 = b.iconst(Ty::I64, 1);
        let one32 = b.iconst(Ty::I32, 1);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one64);
        let rep_next = b.select(Flags::NONE, flag, one32, was_rep);
        b.jump((header, &[i_next, rep_next]));

        b.begin(exit);
        b.ret(&[was_rep]);

        let func = must_ok(b.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info = LinearGuard::new(ValueInfo::analyze(func.view(), balloc), |v| v.free(balloc));

            assert!(info.is_bool_01(header, was_rep.index()));
            assert!(info.is_bool_01(body, was_rep.index()));
            assert!(info.is_bool_01(exit, was_rep.index()));
            assert!(info.is_bool_01_global(was_rep.index()));
            assert_eq!(info.range(header, was_rep.index()), ConstRange { lo: 0, hi: 1 });
            // Counter `i` must have widened soundly (not stuck at `[0, 3]`).
            assert!(!info.is_bool_01(header, i.index()));
            assert_eq!(info.range(header, i.index()), ConstRange::full(width_mask(64)));
        });

        // Negative control: incoming `2` on back-edge breaks `{0, 1}` invariant.
        let mut bn = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig_n = bn.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I1)],
            &[Param::of(Ty::I32)],
        );
        bn.set_signature(sig_n);
        let [en, hn, bodyn, exitn] = [(); 4].map(|_| bn.create_block(BlockKind::Normal));
        bn.begin(en);
        let (nn, fn_flag) = (bn.param(Ty::I64), bn.param(Ty::I1));
        let z64 = bn.iconst(Ty::I64, 0);
        let z32 = bn.iconst(Ty::I32, 0);
        bn.jump((hn, &[z64, z32]));
        bn.begin(hn);
        let in_v = bn.param(Ty::I64);
        let rep_bad = bn.param(Ty::I32);
        let more_n = bn.icmp(IntCond::Ult, in_v, nn);
        bn.br(Flags::NONE, more_n, (bodyn, &[]), (exitn, &[]));
        bn.begin(bodyn);
        let o64 = bn.iconst(Ty::I64, 1);
        let two32 = bn.iconst(Ty::I32, 2);
        let in_next = bn.binary(Op::Add, Flags::NONE, in_v, o64);
        let bad_next = bn.select(Flags::NONE, fn_flag, two32, rep_bad);
        bn.jump((hn, &[in_next, bad_next]));
        bn.begin(exitn);
        bn.ret(&[rep_bad]);

        let func_n = must_ok(bn.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info_n = LinearGuard::new(ValueInfo::analyze(func_n.view(), balloc), |v| v.free(balloc));
            assert!(!info_n.is_bool_01(hn, rep_bad.index()));
            assert!(!info_n.is_bool_01_global(rep_bad.index()));
            assert_eq!(info_n.range(hn, rep_bad.index()), ConstRange { lo: 0, hi: 2 });
        });
    }

    #[test]
    fn transfer_functions_and_icmp_sound_against_exhaustive_small_width_oracle() {
        let w = 4u32;
        let m = width_mask(w);

        // Representative 4-bit abstract facts covering constants, ranges, bitmasks, sign splits,
        // and full unknown.
        let heap = Erased::new(TestHeap);
        let scratch = heap.handle();
        let mut facts = scratch_vec(0, scratch);
        for c in 0..16u128 {
            with alloc = scratch { facts.push(ValFact::constant(c, m)) };
        }
        for (lo, hi) in [
            (0u128, 1u128),
            (0, 3),
            (0, 7),
            (0, 15),
            (1, 5),
            (2, 6),
            (3, 12),
            (4, 7),
            (6, 9),
            (8, 11),
            (8, 15),
            (10, 15),
            (12, 14),
        ] {
            with alloc = scratch { facts.push(ValFact::from_range(lo, hi, m)) };
        }
        for (zeros, ones) in [
            (!m | 0b0001, 0u128),        // even
            (!m, 0b0001),                // odd
            (!m | 0b0011, 0),            // multiple of 4
            (!m | 0b1000, 0b0010),       // non-negative with bit 1 set
            (!m | 0b0100, 0b1000),       // negative with bit 2 clear
            (!m, 0b0101),                // bits 0 and 2 set
            (!m | 0b1010, 0b0001),       // bits 1,3 clear, bit 0 set
        ] {
            with alloc = scratch { facts.push(ValFact::from_bits(KnownBits { zeros, ones }, m)) };
        }
        for (slo, shi) in [(-2i128, 2i128), (-4, 3), (-8, 2), (-8, 6), (-7, 7), (-3, -1)] {
            with alloc = scratch { facts.push(ValFact::from_signed_range(slo, shi, m)) };
        }

        let check_invariants = |f: ValFact, mask: u128, label: &str| {
            let bw = super::width_of_mask(mask);
            assert!(f.bits.is_consistent(), "{label}: inconsistent bits {f:?}");
            assert!(f.range.lo <= f.range.hi, "{label}: inverted range {f:?}");
            assert!(f.range.hi <= mask, "{label}: range exceeds mask {f:?}");
            assert!(f.srange.lo <= f.srange.hi, "{label}: inverted srange {f:?}");
            assert!(
                f.srange.lo >= super::signed_min(bw) && f.srange.hi <= super::signed_max(bw),
                "{label}: srange out of width bounds {f:?}"
            );
            assert_eq!(f.bits.ones & !mask, 0, "{label}: ones above mask {f:?}");
            assert_eq!(f.bits.zeros | mask, u128::MAX, "{label}: zeros missing high bits {f:?}");
            assert_eq!(f.nonzero, f.range.lo > 0, "{label}: nonzero out of sync {f:?}");
        };

        let bin_ops = [
            Op::And,
            Op::Or,
            Op::Xor,
            Op::Shl,
            Op::Lshr,
            Op::Ashr,
            Op::Add,
            Op::Sub,
            Op::Mul,
            Op::Umin,
            Op::Umax,
        ];

        for &op in &bin_ops {
            for &fa in facts.iter() {
                for &fb in facts.iter() {
                    let res = eval_op_fact(op, w, w, fa, fb, None);
                    check_invariants(res, m, op.name());
                    for a in 0..16u128 {
                        if !fa.contains(a) {
                            continue;
                        }
                        for b in 0..16u128 {
                            if !fb.contains(b) {
                                continue;
                            }
                            let Ok(concrete) = binary(op, a, b, w) else {
                                panic!("missing result for {op:?}({a}, {b})");
                            };
                            assert!(
                                res.contains(concrete),
                                "UNSOUND {op:?}({a:#x}, {b:#x}) = {concrete:#x} not in {res:?} for fa={fa:?}, fb={fb:?}"
                            );
                        }
                    }
                }
            }
        }

        // Unary `Not`, `Zext` (4->8), `Sext` (4->8), `Trunc` (8->4).
        let m8 = width_mask(8);
        for &fa in facts.iter() {
            let not_f = eval_op_fact(Op::Not, w, w, fa, ValFact::UNKNOWN_ANY, None);
            check_invariants(not_f, m, "not");
            let zext_f = eval_op_fact(Op::Zext, 8, w, fa, ValFact::UNKNOWN_ANY, None);
            check_invariants(zext_f, m8, "zext");
            let sext_f = eval_op_fact(Op::Sext, 8, w, fa, ValFact::UNKNOWN_ANY, None);
            check_invariants(sext_f, m8, "sext");
            for a in 0..16u128 {
                if !fa.contains(a) {
                    continue;
                }
                assert!(unary(Op::Not, a, w).is_some_and(|v| not_f.contains(v)));
                assert!(convert(Op::Zext, a, w, 8).is_some_and(|v| zext_f.contains(v)));
                assert!(convert(Op::Sext, a, w, 8).is_some_and(|v| sext_f.contains(v)));
            }
        }

        // Truncation 8 -> 4 across non-wrapping, wrapping, and bit-constrained 8-bit facts.
        let facts8 = [
            ValFact::from_range(0, 7, m8),
            ValFact::from_range(3, 12, m8),
            ValFact::from_range(16, 23, m8),
            ValFact::from_range(14, 18, m8),
            ValFact::from_range(0, 255, m8),
            ValFact::from_bits(KnownBits { zeros: !m8 | 0x05, ones: 0x12 }, m8),
        ];
        for fa in facts8 {
            let trunc_f = eval_op_fact(Op::Trunc, w, 8, fa, ValFact::UNKNOWN_ANY, None);
            check_invariants(trunc_f, m, "trunc");
            for a in 0..256u128 {
                if !fa.contains(a) {
                    continue;
                }
                assert!(convert(Op::Trunc, a, 8, w).is_some_and(|v| trunc_f.contains(v)));
            }
        }

        // Exhaustive soundness check of `eval_icmp_facts` across all 10 `IntCond`s.
        for &cond in &IntCond::ALL {
            for &fa in facts.iter() {
                for &fb in facts.iter() {
                    if let Some(expected) = eval_icmp_facts(cond, w, fa, fb) {
                        for a in 0..16u128 {
                            if !fa.contains(a) {
                                continue;
                            }
                            for b in 0..16u128 {
                                if !fb.contains(b) {
                                    continue;
                                }
                                assert_eq!(
                                    compare(cond, a, b, w),
                                    expected,
                                    "UNSOUND icmp({cond:?}, {a:#x}, {b:#x}) != {expected} for fa={fa:?}, fb={fb:?}"
                                );
                            }
                        }
                    }
                }
            }
        }

        // Compare each proven flag to every concrete pair represented by the input facts.
        for ov_op in [
            Op::SaddOverflow, Op::UaddOverflow, Op::SsubOverflow,
            Op::UsubOverflow, Op::SmulOverflow, Op::UmulOverflow,
        ] {
            for &fa in facts.iter() {
                for &fb in facts.iter() {
                    if let Some(expected) = super::eval_overflow_flag(ov_op, w, fa, fb) {
                        for a in 0..16u128 {
                            if !fa.contains(a) {
                                continue;
                            }
                            for b in 0..16u128 {
                                if !fb.contains(b) {
                                    continue;
                                }
                                let concrete_ov = crate::arith::overflow(ov_op, a, b, w).map(|(_, flag)| flag);
                                assert_eq!(
                                    concrete_ov,
                                    Some(expected),
                                    "UNSOUND {ov_op:?}({a:#x}, {b:#x}) ov={concrete_ov:?} != {expected} for fa={fa:?}, fb={fb:?}"
                                );
                            }
                        }
                    }
                }
            }
        }

        // Smoke-check `Block(0)` dominance on a trivial single-block function.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let e = b.create_block(BlockKind::Normal);
        b.begin(e);
        let c = b.iconst(Ty::I32, 5);
        b.ret(&[c]);
        let f = must_ok(b.finish_checked());
        BrandedAlloc::scope(TestHeap, |balloc| {
            let info = LinearGuard::new(ValueInfo::analyze(f.view(), balloc), |v| v.free(balloc));
            assert!(info.dominates(Block(0), Block(0)));
            assert_eq!(info.max_u64(Block(0), c.index()), Some(5));
        });
    }

    #[test]
    fn sub_and_mul_flags_cover_every_four_bit_interval_pair() {
        // Compute in a wider type so the oracle itself never wraps.
        for signed in [false, true] {
            let (min, max) = if signed { (-8i128, 7i128) } else { (0, 15) };
            let interval = |lo: i128, hi: i128| {
                if signed {
                    ValFact::from_signed_range(lo, hi, 15)
                } else {
                    ValFact::from_range(must_ok(u128::try_from(lo)), must_ok(u128::try_from(hi)), 15)
                }
            };
            for lo in min..=max {
                for hi in lo..=max {
                    let a = interval(lo, hi);
                    for low in min..=max {
                        for high in low..=max {
                            let b = interval(low, high);
                            let sub = super::eval_sub_overflow_flag(signed, 4, a, b);
                            let mul = super::eval_mul_overflow_flag(signed, 4, a, b);
                            for x in lo..=hi {
                                for y in low..=high {
                                    if let Some(flag) = sub {
                                        assert_eq!(flag, !(min..=max).contains(&(x - y)), "{a:?} - {b:?}");
                                    }
                                    if let Some(flag) = mul {
                                        assert_eq!(flag, !(min..=max).contains(&(x * y)), "{a:?} * {b:?}");
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn overflow_flags_reject_mismatched_widths_and_invalid_ranges() {
        use super::{eval_add_overflow_flag, eval_mul_overflow_flag, eval_sub_overflow_flag};

        // Constructors take masks. Both 15 and 8 have a bit length of four.
        let neg = u128::from((-120i8).cast_unsigned());
        let narrow = ValFact::unknown(15);
        assert_eq!(eval_sub_overflow_flag(true, 8, narrow, ValFact::constant(neg, 8)), None);
        assert_eq!(eval_mul_overflow_flag(true, 8, narrow, ValFact::constant(10, 8)), None);

        let m = width_mask(8);
        let wide = ValFact::unknown(width_mask(15));
        let ten = ValFact::constant(10, m);
        let zero = ValFact::constant(0, m);
        assert_eq!(eval_add_overflow_flag(true, 8, ValFact::unknown(m), zero), Some(false));
        assert_eq!(eval_mul_overflow_flag(true, 8, ValFact::from_range(1, 12, m), ten), Some(false));
        assert_eq!(eval_sub_overflow_flag(true, 8, wide, ValFact::constant(neg, m)), None);
        assert_eq!(eval_mul_overflow_flag(true, 8, wide, ten), None);

        let mut high = ten;
        high.range.hi = m + 1;
        let mut low_signed = ten;
        low_signed.srange.lo = -129;
        let mut high_signed = ten;
        high_signed.srange.hi = 128;
        let mut empty = ten;
        empty.range.lo = 11;
        let mut empty_signed = ten;
        empty_signed.srange.hi = 9;
        let wide_ten = ValFact::constant(10, width_mask(15));
        for signed in [false, true] {
            for eval in [eval_add_overflow_flag, eval_sub_overflow_flag, eval_mul_overflow_flag] {
                assert_eq!(eval(signed, 8, ten, ten), Some(false));
                for bad in [wide_ten, high, low_signed, high_signed, empty, empty_signed] {
                    assert_eq!(eval(signed, 8, bad, ten), None);
                    assert_eq!(eval(signed, 8, ten, bad), None);
                }
            }
        }
    }

    #[test]
    fn overflow_at_host_width_and_one_bit() {
        use super::{eval_mul_overflow_flag, eval_sub_overflow_flag};

        let signed = |x| ValFact::from_signed_range(x, x, u128::MAX);
        let min = signed(i128::MIN);
        let max = signed(i128::MAX);
        let one = signed(1);
        let neg = signed(-1);
        let two = signed(2);
        let cross = ValFact::from_signed_range(-2, 2, u128::MAX);
        assert_eq!(eval_sub_overflow_flag(true, 128, min, one), Some(true));
        assert_eq!(eval_sub_overflow_flag(true, 128, max, neg), Some(true));
        assert_eq!(eval_sub_overflow_flag(true, 128, min, min), Some(false));
        assert_eq!(eval_sub_overflow_flag(true, 128, max, cross), None);
        assert_eq!(eval_mul_overflow_flag(true, 128, min, neg), Some(true));
        assert_eq!(eval_mul_overflow_flag(true, 128, min, one), Some(false));
        assert_eq!(eval_mul_overflow_flag(true, 128, min, two), Some(true));
        assert_eq!(eval_mul_overflow_flag(true, 128, max, cross), None);
        assert_eq!(eval_mul_overflow_flag(false, 128, neg, two), Some(true));
        assert_eq!(eval_mul_overflow_flag(false, 128, neg, one), Some(false));
        let bit = ValFact::constant(1, 1);
        let zero = ValFact::constant(0, 1);
        for is_signed in [true, false] {
            assert_eq!(eval_mul_overflow_flag(is_signed, 1, bit, bit), Some(is_signed));
            assert_eq!(eval_sub_overflow_flag(is_signed, 1, zero, bit), Some(true));
        }
    }

    #[test]
    fn assume_refines_both_checked_fields_only_in_successors() {
        for (op, lo, hi) in [
            (Op::UaddOverflow, 4, 12), (Op::SaddOverflow, 4, 12),
            (Op::UsubOverflow, 0, 8), (Op::SsubOverflow, 0, 8),
            (Op::UmulOverflow, 4, 20), (Op::SmulOverflow, 4, 20),
        ] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I32)], &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let [entry, left, right] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let x = b.param(Ty::I32);
            let selector = b.param(Ty::I32);
            let two = b.iconst(Ty::I32, 2);
            let ten = b.iconst(Ty::I32, 10);
            let pair = b.overflow(op, x, two);
            let result = b.project(pair, 0);
            let flag = b.project(pair, 1);
            let lower = b.icmp(IntCond::Uge, x, two);
            let upper = b.icmp(IntCond::Ule, x, ten);
            let bounds = b.binary(Op::And, Flags::NONE, lower, upper);
            let frozen = b.unary(Op::Freeze, Flags::NONE, bounds);
            let inverted = b.unary(Op::Not, Flags::NONE, frozen);
            let one = b.iconst(Ty::I1, 1);
            let restored = b.binary(Op::Xor, Flags::NONE, inverted, one);
            let wide = b.convert(Op::Zext, Flags::NONE, Ty::I32, restored);
            let zero = b.iconst(Ty::I32, 0);
            let valid = b.icmp(IntCond::Ne, wide, zero);
            b.assume(valid);
            let split = b.icmp(IntCond::Eq, selector, ten);
            b.br(Flags::NONE, split, (left, &[]), (right, &[]));
            b.begin(left);
            b.ret(&[result]);
            b.begin(right);
            b.ret(&[result]);
            let func = must_ok(b.finish_checked());
            BrandedAlloc::scope(TestHeap, |balloc| {
                let info = LinearGuard::new(ValueInfo::analyze(func.view(), balloc), |v| v.free(balloc));
                assert_eq!(info.fact_at(entry, flag.index()).is_constant(), None, "{op:?}");
                for block in [left, right] {
                    assert_eq!(info.fact_at(block, flag.index()).is_constant(), Some(0), "{op:?}");
                    assert_eq!(info.range(block, result.index()), ConstRange { lo, hi }, "{op:?}");
                }
            });
        }
    }

    #[test]
    fn linear_work_on_256_way_switch_and_deep_diamond_cfg() {
        use crate::{Func, Value};

        fn build_switch_cfg(k: usize, scratch: Alloc<'_>) -> (Func<TestHeap>, Block, GuardedVec<'_, Block>, Value, Value, Value) {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I32), Param::of(Ty::I32)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let mut case_blks = scratch_vec(k, scratch);
            for _ in 0..k {
                with alloc = scratch { case_blks.push(b.create_block(BlockKind::Normal)) };
            }
            let default_blk = b.create_block(BlockKind::Normal);
            let merge = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let scrutinee = b.param(Ty::I32);
            let y = b.param(Ty::I32);
            let mask255 = b.iconst(Ty::I32, 0xff);
            // Depth-5 Fibonacci-like diamond DAG: `d5 = 13 * (scrutinee & 0xff)`.
            // Without the 16-slot stack memo, expanding `d5` would blow up exponentially.
            let d0 = b.binary(Op::And, Flags::NONE, scrutinee, mask255);
            let d1 = b.binary(Op::Add, Flags::NONE, d0, d0);
            let d2 = b.binary(Op::Add, Flags::NONE, d1, d0);
            let d3 = b.binary(Op::Add, Flags::NONE, d2, d1);
            let d4 = b.binary(Op::Add, Flags::NONE, d3, d2);
            let d5 = b.binary(Op::Add, Flags::NONE, d4, d3);
            let mut cases = scratch_vec(k, scratch);
            for (i, &cb) in case_blks.iter().enumerate() {
                let cv = u128::try_from(i).unwrap_or(0);
                with alloc = scratch { cases.push((cv, (cb, &[][..]))) };
            }
            b.switch(scrutinee, (default_blk, &[]), &cases);

            for (i, &cb) in case_blks.iter().enumerate() {
                b.begin(cb);
                let ci = b.iconst(Ty::I32, u128::try_from(i).unwrap_or(0));
                let _eq = b.icmp(IntCond::Eq, scrutinee, ci);
                let sum = b.binary(Op::Add, Flags::NONE, d5, y);
                b.jump((merge, &[sum]));
            }

            b.begin(default_blk);
            let zero = b.iconst(Ty::I32, 0);
            b.jump((merge, &[zero]));

            b.begin(merge);
            let merged = b.param(Ty::I32);
            b.ret(&[merged]);

            let Ok(func) = b.finish_checked() else {
                panic!("synthetic switch CFG failed verification");
            };
            (func, entry, case_blks, scrutinee, d5, y)
        }

        fn build_deep_diamond_cfg(depth: usize) -> (Func<TestHeap>, Block, Block, Block, Value, Value, Value) {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I32), Param::of(Ty::I1)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let heap = Erased::new(TestHeap);
            let scratch = heap.handle();
            let mut heads = scratch_vec(depth + 1, scratch);
            let mut lefts = scratch_vec(depth, scratch);
            let mut rights = scratch_vec(depth, scratch);
            for _ in 0..depth {
                with alloc = scratch { heads.push(b.create_block(BlockKind::Normal)) };
                with alloc = scratch { lefts.push(b.create_block(BlockKind::Normal)) };
                with alloc = scratch { rights.push(b.create_block(BlockKind::Normal)) };
            }
            with alloc = scratch { heads.push(b.create_block(BlockKind::Normal)) };
            let cold = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let x = b.param(Ty::I32);
            let flag = b.param(Ty::I1);
            let c100 = b.iconst(Ty::I32, 100);
            let c1 = b.iconst(Ty::I32, 1);
            // Depth-5 diamond DAG above the guard.
            let g0 = b.binary(Op::Add, Flags::NONE, x, c1);
            let g1 = b.binary(Op::Add, Flags::NONE, g0, g0);
            let g2 = b.binary(Op::Add, Flags::NONE, g1, g0);
            let g3 = b.binary(Op::Add, Flags::NONE, g2, g1);
            let guard = b.icmp(IntCond::Ult, x, c100);
            let Some(&h0) = heads.first() else {
                panic!("missing diamond head 0");
            };
            b.br(Flags::NONE, guard, (h0, &[x]), (cold, &[]));

            for i in 0..depth {
                let Some(&hi) = heads.get(i) else {
                    panic!("missing diamond head");
                };
                let Some(&li) = lefts.get(i) else {
                    panic!("missing diamond left");
                };
                let Some(&ri) = rights.get(i) else {
                    panic!("missing diamond right");
                };
                let Some(&hnext) = heads.get(i + 1) else {
                    panic!("missing diamond next head");
                };
                b.begin(hi);
                let acc = b.param(Ty::I32);
                b.br(Flags::NONE, flag, (li, &[]), (ri, &[]));

                b.begin(li);
                let lv = b.binary(Op::Xor, Flags::NONE, acc, c1);
                b.jump((hnext, &[lv]));

                b.begin(ri);
                let rv = b.binary(Op::Or, Flags::NONE, acc, c1);
                b.jump((hnext, &[rv]));
            }

            let Some(&hlast) = heads.get(depth) else {
                panic!("missing final diamond head");
            };
            b.begin(hlast);
            let last_acc = b.param(Ty::I32);
            let _still_lt = b.icmp(IntCond::Ult, x, c100);
            let out = b.binary(Op::Add, Flags::NONE, last_acc, g3);
            b.ret(&[out]);

            b.begin(cold);
            let z = b.iconst(Ty::I32, 0);
            b.ret(&[z]);

            let Ok(func) = b.finish_checked() else {
                panic!("synthetic deep diamond CFG failed verification");
            };
            let Some(&l0) = lefts.first() else {
                panic!("missing left 0");
            };
            (func, h0, l0, hlast, x, c100, g3)
        }

        // Measure 64-way vs 256-way switch (4x scale).
        let heap = Erased::new(TestHeap);
        let scratch = heap.handle();
        let (f_sw64, _, _, _, _, _) = build_switch_cfg(64, scratch);
        let work_sw64 = BrandedAlloc::scope(TestHeap, |balloc| {
            let vi_sw64 = LinearGuard::new(ValueInfo::analyze(f_sw64.view(), balloc), |v| v.free(balloc));
            let mut q_sw64 = 0u64;
            for blk in 0..f_sw64.view().blocks() {
                let block = Block(u32::try_from(blk).unwrap_or(0));
                for inst in f_sw64.view().block(block) {
                    let _ = vi_sw64.fact_at_counted(block, inst, &mut q_sw64);
                }
            }
            vi_sw64.analyze_work().saturating_add(q_sw64)
        });

        let (f_sw256, entry_sw, cases_sw, scrut_sw, d5_sw, _) = build_switch_cfg(256, scratch);
        let work_sw256 = BrandedAlloc::scope(TestHeap, |balloc| {
            let vi_sw256 = LinearGuard::new(ValueInfo::analyze(f_sw256.view(), balloc), |v| v.free(balloc));
            let mut q_sw256 = 0u64;
            for blk in 0..f_sw256.view().blocks() {
                let block = Block(u32::try_from(blk).unwrap_or(0));
                for inst in f_sw256.view().block(block) {
                    let _ = vi_sw256.fact_at_counted(block, inst, &mut q_sw256);
                }
            }
            let work_sw256 = vi_sw256.analyze_work().saturating_add(q_sw256);

            // Correctness on 256-way switch: O(1) dominance, case >= 64 refinement, and DAG memo.
            let Some(&case0) = cases_sw.first() else { panic!("missing case 0") };
            let Some(&case127) = cases_sw.get(127) else { panic!("missing case 127") };
            let Some(&case255) = cases_sw.get(255) else { panic!("missing case 255") };
            assert!(vi_sw256.dominates(entry_sw, case255));
            assert!(!vi_sw256.dominates(case0, case255));
            assert_eq!(vi_sw256.fact_at(case0, scrut_sw.index()).is_constant(), Some(0));
            assert_eq!(vi_sw256.fact_at(case127, scrut_sw.index()).is_constant(), Some(127));
            assert_eq!(vi_sw256.fact_at(case255, scrut_sw.index()).is_constant(), Some(255));
            assert_eq!(vi_sw256.fact_at(case255, d5_sw.index()).is_constant(), Some(13 * 255));
            work_sw256
        });

        // Hard linear-time assertions (quadratic 4x scale would be ~16x; linear is ~4x).
        assert!(
            work_sw256 <= work_sw64.saturating_mul(6),
            "256-way switch work grew superlinearly: work_sw64={work_sw64}, work_sw256={work_sw256}"
        );
        let sw256_insts = u64::try_from(f_sw256.view().len()).unwrap_or(1);
        assert!(
            work_sw256 <= sw256_insts.saturating_mul(64),
            "256-way switch work exceeded linear budget: work_sw256={work_sw256}, insts={sw256_insts}"
        );

        // Measure 64-deep vs 256-deep diamond CFG (4x scale; 256-deep has ~770 blocks, depth > 256).
        let (f_d64, _, _, _, _, _, _) = build_deep_diamond_cfg(64);
        let work_d64 = BrandedAlloc::scope(TestHeap, |balloc| {
            let vi_d64 = LinearGuard::new(ValueInfo::analyze(f_d64.view(), balloc), |v| v.free(balloc));
            let mut q_d64 = 0u64;
            for blk in 0..f_d64.view().blocks() {
                let block = Block(u32::try_from(blk).unwrap_or(0));
                for inst in f_d64.view().block(block) {
                    let _ = vi_d64.fact_at_counted(block, inst, &mut q_d64);
                }
            }
            vi_d64.analyze_work().saturating_add(q_d64)
        });

        let (f_d256, h0, l0, h256, x_d, c100_d, g3_d) = build_deep_diamond_cfg(256);
        let work_d256 = BrandedAlloc::scope(TestHeap, |balloc| {
            let vi_d256 = LinearGuard::new(ValueInfo::analyze(f_d256.view(), balloc), |v| v.free(balloc));
            let mut q_d256 = 0u64;
            for blk in 0..f_d256.view().blocks() {
                let block = Block(u32::try_from(blk).unwrap_or(0));
                for inst in f_d256.view().block(block) {
                    let _ = vi_d256.fact_at_counted(block, inst, &mut q_d256);
                }
            }
            let work_d256 = vi_d256.analyze_work().saturating_add(q_d256);

            // Correctness at dom depth 256+ (no MAX_DOM_WALK=32 truncation!).
            assert!(vi_d256.dominates(h0, h256));
            assert!(!vi_d256.dominates(l0, h256));
            assert_eq!(vi_d256.max_u64(h256, x_d.index()), Some(99));
            assert_eq!(vi_d256.eval_icmp(h256, IntCond::Ult, x_d.index(), c100_d.index()), Some(true));
            // `g3 = 5 * (x + 1)` with `x in [0, 99]` => `g3 in [5, 500]`.
            assert_eq!(vi_d256.max_u64(h256, g3_d.index()), Some(500));
            work_d256
        });

        // Hard linear-time assertions for deep diamond CFG.
        assert!(
            work_d256 <= work_d64.saturating_mul(6),
            "deep diamond work grew superlinearly: work_d64={work_d64}, work_d256={work_d256}"
        );
        let d256_insts = u64::try_from(f_d256.view().len()).unwrap_or(1);
        assert!(
            work_d256 <= d256_insts.saturating_mul(64),
            "deep diamond work exceeded linear budget: work_d256={work_d256}, insts={d256_insts}"
        );
    }
}
