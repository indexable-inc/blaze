//! First-class floating-point numeric contracts and reduction monoids
//! (`blaze-ty::numeric_contract`).
//!
//! Makes floating-point relaxation permissions, accumulator precision, transcendental ULP error
//! budgets, and determinism guarantees explicit in Blaze's type and function contract layer so
//! backends (`blaze-lir`, GPU/compute lowerings, tensor-core schedulers) never silently reorder
//! or contract IEEE 754 operations unless the contract permits it.
//!
//! # Refinement Partial Order (`actual.refines(allowed)`)
//!
//! A contract `actual` *refines* (is at least as strict/accurate as) `allowed` — written
//! `actual ⊑ allowed` — iff both ULP budgets are supported and all four inequalities hold:
//!
//! 1. **Accumulator precision** (`actual.accum >= allowed.accum` under `Native < F32 < F64`):
//!    widening the accumulator to equal or higher precision is a refinement; narrowing it is not.
//! 2. **Relaxation flags** (`actual.flags.relaxations() ⊆ allowed.flags.relaxations()`):
//!    `actual` may only exercise a subset of the floating-point relaxations (`REASSOCIATE`,
//!    `CONTRACT_FMA`, `NO_NAN`, `NO_INF`, `NO_SIGNED_ZERO`, `APPROX_RECIP`, `APPROX_FN`)
//!    permitted by `allowed`.
//! 3. **Determinism** (`allowed.flags.is_deterministic() => actual.flags.is_deterministic()`):
//!    if `allowed` requires bit-reproducible execution, `actual` must guarantee it too.
//! 4. **Transcendental ULP budget** (`actual.fast_exp_ulp <= allowed.fast_exp_ulp`):
//!    `actual` may not incur greater ULP error on fast `exp`/`log`/trig than `allowed` permits.
//!
//! Every refinement check returns a zero-sized [`NumericProof`] token (`verify-once`, Rule 74)
//! that downstream passes accept instead of re-checking contracts.

use core::fmt;
use core::ops::{BitAnd, BitOr};

/// Accumulator precision for reductions and fused multiply-accumulate chains.
///
/// Ordered from lowest guaranteed widening to highest (`Native < F32 < F64`), so `a >= b` means
/// `a` provides at least as much accumulator precision as `b`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum AccumTy {
    /// Accumulate in the operands' native element type without forced widening.
    Native = 0,
    /// Widen accumulation to IEEE 754 `f32` (required for `f16`/`bf16`/`fp8` tensor cores).
    F32 = 1,
    /// Widen accumulation to IEEE 754 `f64`.
    F64 = 2,
}

impl AccumTy {
    /// Numeric precision rank (`Native = 0`, `F32 = 1`, `F64 = 2`) for `const fn` ordering.
    #[inline]
    pub const fn rank(self) -> u8 {
        match self {
            Self::Native => 0,
            Self::F32 => 1,
            Self::F64 => 2,
        }
    }

    /// Canonical keyword spelling (`"native"`, `"f32"`, `"f64"`).
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Native => "native",
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }

    /// Parses one canonical accumulator precision keyword.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "native" => Some(Self::Native),
            "f32" => Some(Self::F32),
            "f64" => Some(Self::F64),
            _ => None,
        }
    }

    /// Returns the higher-precision (stricter) of two accumulator precisions.
    #[inline]
    pub const fn max_precision(self, other: Self) -> Self {
        if self.rank() >= other.rank() { self } else { other }
    }

    /// Returns the lower-precision (looser) of two accumulator precisions.
    #[inline]
    pub const fn min_precision(self, other: Self) -> Self {
        if self.rank() <= other.rank() { self } else { other }
    }
}

impl fmt::Display for AccumTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Associative reduction monoid kinds recognized by Blaze's parallel/online reduction lowering.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum MonoidKind {
    /// Addition (`+`, identity `0`).
    Add = 0,
    /// Multiplication (`*`, identity `1`).
    Mul = 1,
    /// Minimum (`min`).
    Min = 2,
    /// Maximum (`max`).
    Max = 3,
    /// Bitwise AND (`&`, identity all-ones).
    BitAnd = 4,
    /// Bitwise OR (`|`, identity `0`).
    BitOr = 5,
    /// Bitwise XOR (`^`, identity `0`).
    BitXor = 6,
}

impl MonoidKind {
    /// Canonical lowercase name of this reduction monoid.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Mul => "mul",
            Self::Min => "min",
            Self::Max => "max",
            Self::BitAnd => "bitand",
            Self::BitOr => "bitor",
            Self::BitXor => "bitxor",
        }
    }

    /// Returns `true` iff this monoid operation is commutative (`a ⊕ b == b ⊕ a`).
    #[inline]
    pub const fn is_commutative(self) -> bool {
        match self {
            Self::Add
            | Self::Mul
            | Self::Min
            | Self::Max
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor => true,
        }
    }

    /// Returns `true` iff this monoid is strictly associative for fixed-width wrapping integers
    /// without needing floating-point `REASSOCIATE` relaxation.
    #[inline]
    pub const fn is_associative_exact_for_int(self) -> bool {
        match self {
            Self::Add
            | Self::Mul
            | Self::Min
            | Self::Max
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor => true,
        }
    }
}

impl fmt::Display for MonoidKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// 8-bit numeric contract flag mask combining floating-point relaxation permissions (bits `0..=6`)
/// and the determinism requirement (bit `7`).
///
/// Relaxation bits (`REASSOCIATE`..`APPROX_FN`) *loosen* IEEE 754 semantics: having fewer set is
/// stricter. `DETERMINISTIC` *tightens* execution semantics: having it set is stricter.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct NumericFlags(u8);

impl NumericFlags {
    /// No relaxation flags set and no determinism requirement.
    pub const NONE: NumericFlags = NumericFlags(0);
    /// Permit algebraic reassociation of floating-point operations (`(a + b) + c == a + (b + c)`).
    pub const REASSOCIATE: NumericFlags = NumericFlags(1 << 0);
    /// Permit contracting multiply-add pairs into fused multiply-add (FMA) instructions.
    pub const CONTRACT_FMA: NumericFlags = NumericFlags(1 << 1);
    /// Assume operands and results are never `NaN`.
    pub const NO_NAN: NumericFlags = NumericFlags(1 << 2);
    /// Assume operands and results are never `±Inf`.
    pub const NO_INF: NumericFlags = NumericFlags(1 << 3);
    /// Allow treating `-0.0` and `+0.0` interchangeably.
    pub const NO_SIGNED_ZERO: NumericFlags = NumericFlags(1 << 4);
    /// Permit approximate reciprocal (`x / y` lowered as `x * rcp(y)`).
    pub const APPROX_RECIP: NumericFlags = NumericFlags(1 << 5);
    /// Permit approximate elementary/transcendental functions (`exp`, `log`, `sin`, `cos`, `sqrt`).
    pub const APPROX_FN: NumericFlags = NumericFlags(1 << 6);
    /// Require bit-identical deterministic results across runs and schedules.
    pub const DETERMINISTIC: NumericFlags = NumericFlags(1 << 7);

    /// Bitmask covering all 7 floating-point relaxation flags (excluding [`Self::DETERMINISTIC`]).
    pub const RELAXATION_MASK: NumericFlags = NumericFlags(0b0111_1111);
    /// Strict IEEE 754 deterministic semantics: zero relaxations, determinism required.
    pub const STRICT: NumericFlags = Self::DETERMINISTIC;
    /// Standard fast GPU/compute relaxation set: reassociation, FMA contraction, finite non-NaN
    /// arithmetic without signed-zero distinction, and approximate transcendentals.
    pub const FAST_COMPUTE: NumericFlags = NumericFlags(
        Self::REASSOCIATE.0
            | Self::CONTRACT_FMA.0
            | Self::NO_NAN.0
            | Self::NO_INF.0
            | Self::NO_SIGNED_ZERO.0
            | Self::APPROX_FN.0,
    );

    /// Canonical flag names in bit order for formatting and parsing.
    pub const WORDS: [(&'static str, NumericFlags); 8] = [
        ("reassociate", Self::REASSOCIATE),
        ("contract_fma", Self::CONTRACT_FMA),
        ("no_nan", Self::NO_NAN),
        ("no_inf", Self::NO_INF),
        ("no_signed_zero", Self::NO_SIGNED_ZERO),
        ("approx_recip", Self::APPROX_RECIP),
        ("approx_fn", Self::APPROX_FN),
        ("deterministic", Self::DETERMINISTIC),
    ];

    /// Constructs [`NumericFlags`] from its raw 8-bit mask.
    #[inline]
    pub const fn from_bits(bits: u8) -> Self {
        Self(bits)
    }

    /// Raw 8-bit mask.
    #[inline]
    pub const fn bits(self) -> u8 {
        self.0
    }

    /// Returns `true` iff no bits are set.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` iff every bit in `flag` is set in `self`.
    #[inline]
    pub const fn contains(self, flag: NumericFlags) -> bool {
        (self.0 & flag.0) == flag.0
    }

    /// Bitwise union (`self | other`).
    #[inline]
    pub const fn union(self, other: NumericFlags) -> NumericFlags {
        NumericFlags(self.0 | other.0)
    }

    /// Bitwise intersection (`self & other`).
    #[inline]
    pub const fn intersection(self, other: NumericFlags) -> NumericFlags {
        NumericFlags(self.0 & other.0)
    }

    /// Bitwise difference (`self & !other`).
    #[inline]
    pub const fn difference(self, other: NumericFlags) -> NumericFlags {
        NumericFlags(self.0 & !other.0)
    }

    /// Returns only the relaxation bits (`bits 0..=6`), masking off [`Self::DETERMINISTIC`].
    #[inline]
    pub const fn relaxations(self) -> NumericFlags {
        NumericFlags(self.0 & Self::RELAXATION_MASK.0)
    }

    /// Returns `true` iff [`Self::DETERMINISTIC`] is set.
    #[inline]
    pub const fn is_deterministic(self) -> bool {
        self.contains(Self::DETERMINISTIC)
    }

    /// Parses one canonical flag keyword.
    pub fn from_word(word: &str) -> Option<Self> {
        Self::WORDS.iter().find(|(w, _)| *w == word).map(|(_, flag)| *flag)
    }
}

impl BitOr for NumericFlags {
    type Output = Self;

    #[inline]
    fn bitor(self, rhs: Self) -> Self::Output {
        self.union(rhs)
    }
}

impl BitAnd for NumericFlags {
    type Output = Self;

    #[inline]
    fn bitand(self, rhs: Self) -> Self::Output {
        self.intersection(rhs)
    }
}

impl fmt::Display for NumericFlags {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_empty() {
            return f.write_str("none");
        }
        let mut first = true;
        for (word, bit) in Self::WORDS {
            if self.contains(bit) {
                if !first {
                    f.write_str(", ")?;
                }
                f.write_str(word)?;
                first = false;
            }
        }
        Ok(())
    }
}

/// Complete floating-point numeric contract attached to a compute kernel, reduction, or function.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NumericContract {
    /// Accumulator precision for reductions and fused multiply-accumulate chains.
    pub accum: AccumTy,
    /// Relaxation permissions (bits `0..=6`) and determinism requirement (bit `7`).
    pub flags: NumericFlags,
    /// Maximum allowed ULP error for fast `exp`/`log`/trig (`0` = IEEE exact, `1..=8` = max ULP).
    pub fast_exp_ulp: u8,
}

impl NumericContract {
    /// Upper bound for bounded fast-transcendental ULP error budgets (`1..=8`).
    pub const MAX_FAST_EXP_ULP: u8 = 8;

    /// Strict IEEE 754 deterministic contract: native precision, no relaxations, `0` ULP error.
    pub const STRICT: Self = Self {
        accum: AccumTy::Native,
        flags: NumericFlags::STRICT,
        fast_exp_ulp: 0,
    };

    /// Reassociative `f32`-accumulating contract enabling parallel/online tree reductions without
    /// FMA contraction or transcendental approximation.
    pub const REASSOCIATIVE_F32: Self = Self {
        accum: AccumTy::F32,
        flags: NumericFlags::REASSOCIATE,
        fast_exp_ulp: 0,
    };

    /// Tensor-core / fast compute `f32`-accumulating contract permitting FMA contraction,
    /// reassociation, finite non-NaN arithmetic, and up to 2 ULP fast `exp`/`log`/trig error.
    pub const TENSOR_CORE_F32: Self = Self {
        accum: AccumTy::F32,
        flags: NumericFlags::FAST_COMPUTE,
        fast_exp_ulp: 2,
    };

    /// Returns `true` iff `self.fast_exp_ulp` is within the supported `0..=8` ULP range.
    #[inline]
    pub const fn is_valid_ulp(self) -> bool {
        self.fast_exp_ulp <= Self::MAX_FAST_EXP_ULP
    }

    /// Partial-order refinement check (`self ⊑ allowed`): returns `true` iff `self` is at least
    /// as strict and accurate as `allowed`, so a callee/body obeying `self` can safely execute
    /// where `allowed` is permitted.
    ///
    /// For two supported ULP budgets, holds iff:
    /// 1. `self.accum >= allowed.accum` (`Native < F32 < F64`),
    /// 2. `self.flags.relaxations() ⊆ allowed.flags.relaxations()`,
    /// 3. `allowed.flags.is_deterministic() => self.flags.is_deterministic()`, and
    /// 4. `self.fast_exp_ulp <= allowed.fast_exp_ulp`.
    #[inline]
    pub const fn refines(self, allowed: NumericContract) -> bool {
        matches!(check_numeric_refinement(self, allowed), Ok(_))
    }

    /// Greatest lower bound (`self ⊓ other`): the loosest contract that refines both `self` and
    /// `other` (stricter accumulator precision, common relaxations, union of determinism, smaller
    /// ULP budget).
    #[inline]
    pub const fn meet(self, other: NumericContract) -> NumericContract {
        assert!(self.is_valid_ulp() && other.is_valid_ulp(), "invalid numeric ULP budget");
        let relax = self.flags.relaxations().intersection(other.flags.relaxations());
        let det = if self.flags.is_deterministic() || other.flags.is_deterministic() {
            NumericFlags::DETERMINISTIC
        } else {
            NumericFlags::NONE
        };
        let fast_exp_ulp = if self.fast_exp_ulp <= other.fast_exp_ulp {
            self.fast_exp_ulp
        } else {
            other.fast_exp_ulp
        };
        NumericContract {
            accum: self.accum.max_precision(other.accum),
            flags: relax.union(det),
            fast_exp_ulp,
        }
    }

    /// Least upper bound (`self ⊔ other`): the strictest contract refined by both `self` and
    /// `other` (lower accumulator precision, union of relaxations, intersection of determinism,
    /// larger ULP budget).
    #[inline]
    pub const fn join(self, other: NumericContract) -> NumericContract {
        assert!(self.is_valid_ulp() && other.is_valid_ulp(), "invalid numeric ULP budget");
        let relax = self.flags.relaxations().union(other.flags.relaxations());
        let det = if self.flags.is_deterministic() && other.flags.is_deterministic() {
            NumericFlags::DETERMINISTIC
        } else {
            NumericFlags::NONE
        };
        let fast_exp_ulp = if self.fast_exp_ulp >= other.fast_exp_ulp {
            self.fast_exp_ulp
        } else {
            other.fast_exp_ulp
        };
        NumericContract {
            accum: self.accum.min_precision(other.accum),
            flags: relax.union(det),
            fast_exp_ulp,
        }
    }

    /// Returns `true` iff this contract permits non-fixed-order online/tree reductions (e.g.
    /// FlashAttention online softmax, warp/workgroup tree reductions): requires `REASSOCIATE`
    /// and must not be pinned to a fixed order by `DETERMINISTIC`.
    #[inline]
    pub const fn allows_online_reduction(self) -> bool {
        self.is_valid_ulp()
            && self.flags.contains(NumericFlags::REASSOCIATE)
            && !self.flags.is_deterministic()
    }

    /// Returns `true` iff this contract permits lowering matmul/dot-product tiles onto hardware
    /// tensor-core / matrix-multiply-accumulate units: requires both `CONTRACT_FMA` and
    /// `REASSOCIATE` with an explicit widened accumulator (`accum != AccumTy::Native`).
    #[inline]
    pub const fn allows_tensor_core(self) -> bool {
        self.is_valid_ulp()
            && self.flags.contains(NumericFlags::CONTRACT_FMA)
            && self.flags.contains(NumericFlags::REASSOCIATE)
            && !matches!(self.accum, AccumTy::Native)
    }

    /// Translates this contract's relaxation flags into the exact 7-bit mask matching
    /// `blaze_lir::Flags` floating-point bits:
    /// - bit 0: `NNAN` (`NO_NAN`)
    /// - bit 1: `NINF` (`NO_INF`)
    /// - bit 2: `NSZ` (`NO_SIGNED_ZERO`)
    /// - bit 3: `ARCP` (`APPROX_RECIP`)
    /// - bit 4: `CONTRACT` (`CONTRACT_FMA`)
    /// - bit 5: `AFN` (`APPROX_FN`)
    /// - bit 6: `REASSOC` (`REASSOCIATE`)
    ///
    /// Bit 7 is always `0` (`DETERMINISTIC` is a semantic obligation, never an LIR fast-math bit).
    #[inline]
    pub const fn lir_fast_math_bits(self) -> u8 {
        assert!(self.is_valid_ulp(), "invalid numeric ULP budget");
        let mut bits = 0u8;
        if self.flags.contains(NumericFlags::NO_NAN) {
            bits |= 1 << 0;
        }
        if self.flags.contains(NumericFlags::NO_INF) {
            bits |= 1 << 1;
        }
        if self.flags.contains(NumericFlags::NO_SIGNED_ZERO) {
            bits |= 1 << 2;
        }
        if self.flags.contains(NumericFlags::APPROX_RECIP) {
            bits |= 1 << 3;
        }
        if self.flags.contains(NumericFlags::CONTRACT_FMA) {
            bits |= 1 << 4;
        }
        if self.flags.contains(NumericFlags::APPROX_FN) {
            bits |= 1 << 5;
        }
        if self.flags.contains(NumericFlags::REASSOCIATE) {
            bits |= 1 << 6;
        }
        bits
    }
}

impl fmt::Display for NumericContract {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "with numeric(accum = {}", self.accum)?;
        for (word, bit) in NumericFlags::WORDS {
            if self.flags.contains(bit) {
                write!(f, ", {word}")?;
            }
        }
        if self.fast_exp_ulp > 0 {
            write!(f, ", fast_exp_ulp = {}", self.fast_exp_ulp)?;
        }
        f.write_str(")")
    }
}

/// Zero-sized proof token witnessing that an `actual` [`NumericContract`] refines an `allowed`
/// [`NumericContract`] (`verify-once`, Rule 74).
///
/// Can only be constructed by [`check_numeric_refinement`].
#[must_use]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NumericProof {
    _private: (),
}

/// Error returned by [`check_numeric_refinement`] when `actual` fails to refine `allowed`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NumericContractError {
    /// `actual` enables floating-point relaxation flags not permitted by `allowed`.
    ExceedsAllowedRelaxation { disallowed: NumericFlags, allowed: NumericFlags },
    /// `allowed` requires deterministic evaluation, which `actual` does not guarantee.
    RequiresDeterminism { actual: NumericContract, allowed: NumericContract },
    /// `actual` uses a lower-precision accumulator than `allowed` requires.
    AccumPrecisionTooLow { actual: AccumTy, required: AccumTy },
    /// `actual` allows more ULP error for fast transcendentals than `allowed` permits.
    UlpBudgetExceeded { actual_ulp: u8, allowed_ulp: u8 },
}

impl fmt::Display for NumericContractError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            NumericContractError::ExceedsAllowedRelaxation { disallowed, allowed } => {
                write!(
                    f,
                    "numeric contract enables disallowed relaxations '{disallowed}' outside allowed '{allowed}'"
                )
            }
            NumericContractError::RequiresDeterminism { actual, allowed } => {
                write!(
                    f,
                    "numeric contract '{actual}' does not guarantee determinism required by '{allowed}'"
                )
            }
            NumericContractError::AccumPrecisionTooLow { actual, required } => {
                write!(
                    f,
                    "numeric contract accumulator precision '{actual}' is lower than required '{required}'"
                )
            }
            NumericContractError::UlpBudgetExceeded { actual_ulp, allowed_ulp } => {
                write!(
                    f,
                    "numeric contract fast_exp_ulp budget {actual_ulp} exceeds allowed maximum {allowed_ulp}"
                )
            }
        }
    }
}

/// Verifies that `actual` refines `allowed` (`actual ⊑ allowed`), returning a zero-sized
/// [`NumericProof`] token on success or a typed [`NumericContractError`] naming the first violated
/// obligation.
#[inline]
pub const fn check_numeric_refinement(
    actual: NumericContract,
    allowed: NumericContract,
) -> Result<NumericProof, NumericContractError> {
    // Bound the permission first. The comparison below then bounds the actual
    // budget transitively, even when both public structs were built by hand.
    if !allowed.is_valid_ulp() {
        return Err(NumericContractError::UlpBudgetExceeded {
            actual_ulp: allowed.fast_exp_ulp,
            allowed_ulp: NumericContract::MAX_FAST_EXP_ULP,
        });
    }
    if actual.accum.rank() < allowed.accum.rank() {
        return Err(NumericContractError::AccumPrecisionTooLow {
            actual: actual.accum,
            required: allowed.accum,
        });
    }
    let disallowed = actual.flags.relaxations().difference(allowed.flags.relaxations());
    if !disallowed.is_empty() {
        return Err(NumericContractError::ExceedsAllowedRelaxation {
            disallowed,
            allowed: allowed.flags.relaxations(),
        });
    }
    if allowed.flags.is_deterministic() && !actual.flags.is_deterministic() {
        return Err(NumericContractError::RequiresDeterminism { actual, allowed });
    }
    if actual.fast_exp_ulp > allowed.fast_exp_ulp {
        return Err(NumericContractError::UlpBudgetExceeded {
            actual_ulp: actual.fast_exp_ulp,
            allowed_ulp: allowed.fast_exp_ulp,
        });
    }
    Ok(NumericProof { _private: () })
}

#[cfg(test)]
mod tests {
    use core::fmt::Write as _;

    use blaze_own::FixedString;

    use super::{
        AccumTy, MonoidKind, NumericContract, NumericContractError, NumericFlags, NumericProof,
        check_numeric_refinement,
    };

    fn fmt_display(v: &impl core::fmt::Display) -> FixedString<256> {
        let mut out = FixedString::new();
        write!(&mut out, "{v}").expect("fits in FixedString<256>");
        out
    }

    #[test]
    fn unsupported_budget_cannot_authorize_lowering_or_refinement() {
        let limit = NumericContract {
            fast_exp_ulp: NumericContract::MAX_FAST_EXP_ULP,
            ..NumericContract::TENSOR_CORE_F32
        };
        assert!(limit.refines(limit));
        for budget in [9, u8::MAX] {
            let bad = NumericContract { fast_exp_ulp: budget, ..limit };
            assert!(!bad.refines(bad));
            assert!(!limit.refines(bad));
            assert!(!bad.refines(limit));
            assert!(!bad.allows_tensor_core());
            assert!(!bad.allows_online_reduction());
        }
    }

    #[test]
    #[should_panic(expected = "invalid numeric ULP budget")]
    fn meet_cannot_hide_invalid_budget() {
        let bad = NumericContract { fast_exp_ulp: 9, ..NumericContract::STRICT };
        bad.meet(NumericContract::STRICT);
    }

    #[test]
    #[should_panic(expected = "invalid numeric ULP budget")]
    fn join_rejects_invalid_budget() {
        let bad = NumericContract { fast_exp_ulp: 9, ..NumericContract::STRICT };
        NumericContract::STRICT.join(bad);
    }

    #[test]
    #[should_panic(expected = "invalid numeric ULP budget")]
    fn invalid_budget_cannot_emit_fast_math_bits() {
        let bad = NumericContract { fast_exp_ulp: 9, ..NumericContract::TENSOR_CORE_F32 };
        bad.lir_fast_math_bits();
    }

    #[test]
    fn numeric_proof_is_zero_sized() {
        assert_eq!(core::mem::size_of::<NumericProof>(), 0);
    }

    #[test]
    fn monoid_properties_and_display() {
        let all = [
            (MonoidKind::Add, "add"),
            (MonoidKind::Mul, "mul"),
            (MonoidKind::Min, "min"),
            (MonoidKind::Max, "max"),
            (MonoidKind::BitAnd, "bitand"),
            (MonoidKind::BitOr, "bitor"),
            (MonoidKind::BitXor, "bitxor"),
        ];
        for (kind, name) in all {
            assert!(kind.is_commutative());
            assert!(kind.is_associative_exact_for_int());
            assert_eq!(fmt_display(&kind).as_str(), name);
        }
    }

    #[test]
    fn strict_vs_fast_contracts_and_predicates() {
        // STRICT forbids online reductions and tensor cores.
        assert!(!NumericContract::STRICT.allows_online_reduction());
        assert!(!NumericContract::STRICT.allows_tensor_core());
        assert!(NumericContract::STRICT.is_valid_ulp());

        // REASSOCIATIVE_F32 permits online reductions, not tensor cores (no CONTRACT_FMA).
        assert!(NumericContract::REASSOCIATIVE_F32.allows_online_reduction());
        assert!(!NumericContract::REASSOCIATIVE_F32.allows_tensor_core());

        // TENSOR_CORE_F32 permits both online reductions and tensor cores.
        assert!(NumericContract::TENSOR_CORE_F32.allows_online_reduction());
        assert!(NumericContract::TENSOR_CORE_F32.allows_tensor_core());
        assert_eq!(NumericContract::TENSOR_CORE_F32.fast_exp_ulp, 2);

        // DETERMINISTIC blocks non-fixed-order online reductions even when REASSOCIATE is set.
        let det_reassoc = NumericContract {
            accum: AccumTy::F32,
            flags: NumericFlags::REASSOCIATE | NumericFlags::DETERMINISTIC,
            fast_exp_ulp: 0,
        };
        assert!(!det_reassoc.allows_online_reduction());

        // Native accumulator does not enable tensor-core widened accumulation.
        let fast_native = NumericContract {
            accum: AccumTy::Native,
            flags: NumericFlags::FAST_COMPUTE,
            fast_exp_ulp: 2,
        };
        assert!(fast_native.allows_online_reduction());
        assert!(!fast_native.allows_tensor_core());

        // STRICT refines a fast native contract, never vice versa.
        assert!(NumericContract::STRICT.refines(fast_native));
        assert!(!fast_native.refines(NumericContract::STRICT));

        // Strict F32 refines both REASSOCIATIVE_F32 and TENSOR_CORE_F32.
        let strict_f32 = NumericContract {
            accum: AccumTy::F32,
            flags: NumericFlags::STRICT,
            fast_exp_ulp: 0,
        };
        assert!(strict_f32.refines(NumericContract::REASSOCIATIVE_F32));
        assert!(strict_f32.refines(NumericContract::TENSOR_CORE_F32));
        assert!(NumericContract::REASSOCIATIVE_F32.refines(NumericContract::TENSOR_CORE_F32));
        assert!(!NumericContract::TENSOR_CORE_F32.refines(NumericContract::REASSOCIATIVE_F32));
    }

    #[test]
    fn lattice_reflexivity_antisymmetry_transitivity_and_bounds() {
        let strict_f64 = NumericContract {
            accum: AccumTy::F64,
            flags: NumericFlags::STRICT,
            fast_exp_ulp: 0,
        };
        let strict_f32 = NumericContract {
            accum: AccumTy::F32,
            flags: NumericFlags::STRICT,
            fast_exp_ulp: 0,
        };
        let fast_native = NumericContract {
            accum: AccumTy::Native,
            flags: NumericFlags::FAST_COMPUTE | NumericFlags::APPROX_RECIP,
            fast_exp_ulp: 8,
        };
        let samples = [
            strict_f64,
            strict_f32,
            NumericContract::STRICT,
            NumericContract::REASSOCIATIVE_F32,
            NumericContract::TENSOR_CORE_F32,
            fast_native,
        ];

        for a in samples {
            // Reflexivity
            assert!(a.refines(a));
            for b in samples {
                // Antisymmetry
                if a.refines(b) && b.refines(a) {
                    assert_eq!(a, b);
                }
                // Meet / join lattice laws
                let m = a.meet(b);
                let j = a.join(b);
                assert!(m.refines(a));
                assert!(m.refines(b));
                assert!(a.refines(j));
                assert!(b.refines(j));
                // Transitivity
                for c in samples {
                    if a.refines(b) && b.refines(c) {
                        assert!(a.refines(c));
                    }
                }
            }
        }
    }

    #[test]
    fn lir_fast_math_bits_match_lir_flags_layout() {
        // bit0=NNAN, bit1=NINF, bit2=NSZ, bit3=ARCP, bit4=CONTRACT, bit5=AFN, bit6=REASSOC
        let single = [
            (NumericFlags::NO_NAN, 1u8 << 0),
            (NumericFlags::NO_INF, 1u8 << 1),
            (NumericFlags::NO_SIGNED_ZERO, 1u8 << 2),
            (NumericFlags::APPROX_RECIP, 1u8 << 3),
            (NumericFlags::CONTRACT_FMA, 1u8 << 4),
            (NumericFlags::APPROX_FN, 1u8 << 5),
            (NumericFlags::REASSOCIATE, 1u8 << 6),
            (NumericFlags::DETERMINISTIC, 0u8),
        ];
        for (flag, expected_bit) in single {
            let c = NumericContract { accum: AccumTy::Native, flags: flag, fast_exp_ulp: 0 };
            assert_eq!(c.lir_fast_math_bits(), expected_bit);
        }

        assert_eq!(NumericContract::STRICT.lir_fast_math_bits(), 0x00);
        assert_eq!(NumericContract::REASSOCIATIVE_F32.lir_fast_math_bits(), 1 << 6);
        // FAST_COMPUTE has all 6 relaxation bits except APPROX_RECIP (bit 3).
        assert_eq!(NumericContract::TENSOR_CORE_F32.lir_fast_math_bits(), 0x77);
        // All 8 flags set still masks cleanly to 7-bit LIR `Flags::FAST` (`0x7f`).
        let all_flags = NumericContract {
            accum: AccumTy::F64,
            flags: NumericFlags::from_bits(0xff),
            fast_exp_ulp: 8,
        };
        assert_eq!(all_flags.lir_fast_math_bits(), 0x7f);
    }

    #[test]
    fn check_numeric_refinement_ok_and_every_error_variant() {
        // Ok: strict F64 refines TENSOR_CORE_F32.
        let strict_f64 = NumericContract {
            accum: AccumTy::F64,
            flags: NumericFlags::STRICT,
            fast_exp_ulp: 0,
        };
        let proof = check_numeric_refinement(strict_f64, NumericContract::TENSOR_CORE_F32)
            .expect("strict F64 refines TENSOR_CORE_F32");
        assert_eq!(proof, check_numeric_refinement(NumericContract::STRICT, NumericContract::STRICT).unwrap());

        // Error 1: AccumPrecisionTooLow (Native < F32).
        assert_eq!(
            check_numeric_refinement(NumericContract::STRICT, NumericContract::TENSOR_CORE_F32),
            Err(NumericContractError::AccumPrecisionTooLow {
                actual: AccumTy::Native,
                required: AccumTy::F32,
            })
        );

        // Error 2: ExceedsAllowedRelaxation (TENSOR_CORE_F32 relaxes more than REASSOCIATIVE_F32).
        let expected_disallowed =
            NumericFlags::FAST_COMPUTE.difference(NumericFlags::REASSOCIATE);
        assert_eq!(
            check_numeric_refinement(
                NumericContract::TENSOR_CORE_F32,
                NumericContract::REASSOCIATIVE_F32,
            ),
            Err(NumericContractError::ExceedsAllowedRelaxation {
                disallowed: expected_disallowed,
                allowed: NumericFlags::REASSOCIATE,
            })
        );

        // Error 3: RequiresDeterminism (non-deterministic contract where STRICT is required).
        let nondet = NumericContract {
            accum: AccumTy::Native,
            flags: NumericFlags::NONE,
            fast_exp_ulp: 0,
        };
        assert_eq!(
            check_numeric_refinement(nondet, NumericContract::STRICT),
            Err(NumericContractError::RequiresDeterminism {
                actual: nondet,
                allowed: NumericContract::STRICT,
            })
        );

        // Error 4: UlpBudgetExceeded (fast_exp_ulp 4 > allowed 2).
        let loose_ulp = NumericContract {
            accum: AccumTy::F32,
            flags: NumericFlags::FAST_COMPUTE,
            fast_exp_ulp: 4,
        };
        assert_eq!(
            check_numeric_refinement(loose_ulp, NumericContract::TENSOR_CORE_F32),
            Err(NumericContractError::UlpBudgetExceeded { actual_ulp: 4, allowed_ulp: 2 })
        );
    }

    #[test]
    fn display_canonical_with_numeric_spelling() {
        assert_eq!(
            fmt_display(&NumericContract::STRICT).as_str(),
            "with numeric(accum = native, deterministic)"
        );
        assert_eq!(
            fmt_display(&NumericContract::REASSOCIATIVE_F32).as_str(),
            "with numeric(accum = f32, reassociate)"
        );
        assert_eq!(
            fmt_display(&NumericContract::TENSOR_CORE_F32).as_str(),
            "with numeric(accum = f32, reassociate, contract_fma, no_nan, no_inf, no_signed_zero, approx_fn, fast_exp_ulp = 2)"
        );
        let bare = NumericContract {
            accum: AccumTy::F64,
            flags: NumericFlags::NONE,
            fast_exp_ulp: 0,
        };
        assert_eq!(fmt_display(&bare).as_str(), "with numeric(accum = f64)");
        assert_eq!(fmt_display(&NumericFlags::NONE).as_str(), "none");
        assert_eq!(
            fmt_display(&(NumericFlags::REASSOCIATE | NumericFlags::CONTRACT_FMA)).as_str(),
            "reassociate, contract_fma"
        );
    }
}
