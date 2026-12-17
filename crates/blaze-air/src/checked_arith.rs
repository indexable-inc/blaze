//! Inclusive integer ranges for AIR. Portable proofs cover both pointer widths.
//! A proof concerns one operation on the supplied ranges, including every pair
//! of operands, even when the two operands are correlated at run time.

use core::fmt;
use blaze_own::blaze_int::Cast;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TargetPtrBits { Bits32, Bits64 }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntKind {
    I8, I16, I32, I64, I128, Isize,
    U8, U16, U32, U64, U128, Usize,
    SignedBits(u16), UnsignedBits(u16),
}

impl IntKind {
    pub const fn is_valid(self) -> bool {
        matches!(self.bit_width(), 1..=128)
    }

    pub const fn is_signed(self) -> bool {
        match self {
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128 | Self::Isize | Self::SignedBits(_) => true,
            Self::U8 | Self::U16 | Self::U32 | Self::U64 | Self::U128 | Self::Usize | Self::UnsignedBits(_) => false,
        }
    }

    /// Maximum runtime width. Proofs resolve pointer kinds before checking bounds.
    pub const fn bit_width(self) -> u32 {
        match self {
            Self::I8 | Self::U8 => 8,
            Self::I16 | Self::U16 => 16,
            Self::I32 | Self::U32 => 32,
            Self::I64 | Self::U64 | Self::Isize | Self::Usize => 64,
            Self::I128 | Self::U128 => 128,
            Self::SignedBits(n) | Self::UnsignedBits(n) => Cast::<u16, u32>::widen(n),
        }
    }

    fn for_target(self, ptr_bits: TargetPtrBits) -> Self {
        match self {
            Self::Isize => if ptr_bits == TargetPtrBits::Bits32 { Self::I32 } else { Self::I64 },
            Self::Usize => if ptr_bits == TargetPtrBits::Bits32 { Self::U32 } else { Self::U64 },
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128 | Self::SignedBits(_)
            | Self::U8 | Self::U16 | Self::U32 | Self::U64 | Self::U128 | Self::UnsignedBits(_) => self,
        }
    }

    /// An unknown target admits all values possible on either platform.
    pub fn full_interval_for_target(self, ptr_bits: Option<TargetPtrBits>) -> IntInterval {
        let kind = self.for_target(ptr_bits.unwrap_or(TargetPtrBits::Bits64));
        IntInterval { lo: kind.min_i128().into(), hi: kind.max_u128().into() }
    }

    // Keep invalid widths printable with conservative bounds. Proofs reject them.
    const fn padding(self) -> u32 {
        if self.is_valid() { 128 - self.bit_width() } else { 0 }
    }

    pub const fn min_i128(self) -> i128 {
        if self.is_signed() { i128::MIN >> self.padding() } else { 0 }
    }

    pub const fn max_u128(self) -> u128 {
        let mask = u128::MAX >> self.padding();
        if self.is_signed() { mask >> 1 } else { mask }
    }
}

impl fmt::Display for IntKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Isize => f.write_str("isize"),
            Self::Usize => f.write_str("usize"),
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128 | Self::SignedBits(_) =>
                write!(f, "i{}", self.bit_width()),
            Self::U8 | Self::U16 | Self::U32 | Self::U64 | Self::U128 | Self::UnsignedBits(_) =>
                write!(f, "u{}", self.bit_width()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckedArithOp { Add, Sub, Mul, Div, Rem, Shl, Shr }

impl CheckedArithOp {
    pub const fn op_noun(self) -> &'static str {
        match self {
            Self::Add => "sum",
            Self::Sub => "difference",
            Self::Mul => "product",
            Self::Div => "quotient",
            Self::Rem => "remainder",
            Self::Shl => "left shift",
            Self::Shr => "right shift",
        }
    }

    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::Shl => "<<",
            Self::Shr => ">>",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithOverflowMode {
    CheckedByDefault, ProvenNoOverflow, ExplicitWrapping, ExplicitSaturating, ExplicitChecked,
}

pub const UNPROVED_ARITH_PANIC_WITNESS: &str = "unproved arithmetic adds / {panic}; prove bounds via IntPatTy, use .checked_* / .wrapping_* / .saturating_*, or declare / {panic}";

impl ArithOverflowMode {
    /// Wrapping and saturation still trap on a zero divisor. Only wrapping
    /// shifts handle out-of-range counts.
    fn traps_for_op(self, op: CheckedArithOp) -> bool {
        use CheckedArithOp::{Add, Sub, Mul, Div, Rem, Shl, Shr};
        match self {
            Self::CheckedByDefault => true,
            Self::ProvenNoOverflow | Self::ExplicitChecked => false,
            Self::ExplicitWrapping => match op {
                Add | Sub | Mul | Shl | Shr => false,
                Div | Rem => true,
            },
            Self::ExplicitSaturating => match op {
                Add | Sub | Mul => false,
                Div | Rem | Shl | Shr => true,
            },
        }
    }

    fn requires_panic_for_op(self, op: CheckedArithOp) -> bool {
        self.traps_for_op(op)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProvenNoOverflowToken {
    expr_index: u32,
    op: CheckedArithOp,
    int_kind: IntKind,
    ptr_bits: Option<TargetPtrBits>,
}

impl ProvenNoOverflowToken {
    /// The caller supplies one proof for every arm of the refinement.
    #[blaze::pure]
    pub fn combine_union(tokens: &[Self]) -> Option<Self> {
        let (first, rest) = tokens.split_first()?;
        rest.iter().all(|token| token == first).then_some(*first)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OverflowReason {
    InvalidBitWidth,
    MayOverflowMax,
    MayUnderflowMin,
    MayDivideByZero,
    SignedMinDivNegOne,
    ShiftCountOutOfRange { max_shift: u32 },
}

// Canonical representation makes derived ordering numeric across the sign boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Bound {
    Negative(i128),
    Nonnegative(u128),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct IntVal(Bound);

impl From<i128> for IntVal {
    fn from(value: i128) -> Self {
        if value < 0 { Self(Bound::Negative(value)) } else { Self(Bound::Nonnegative(value.unsigned_abs())) }
    }
}

impl From<u128> for IntVal {
    fn from(value: u128) -> Self { Self(Bound::Nonnegative(value)) }
}

impl IntVal {
    const ZERO: Self = Self(Bound::Nonnegative(0));

    fn magnitude(self) -> u128 {
        match self.0 {
            Bound::Negative(n) => n.unsigned_abs(),
            Bound::Nonnegative(n) => n,
        }
    }

    fn bits(self) -> u128 {
        match self.0 {
            Bound::Negative(n) => u128::from_le_bytes(n.to_le_bytes()),
            Bound::Nonnegative(n) => n,
        }
    }

    fn signed_bits(self) -> i128 {
        i128::from_le_bytes(self.bits().to_le_bytes())
    }

    fn endpoint(self, kind: IntKind, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if kind.is_signed() && self == Self::from(kind.min_i128()) {
            write!(f, "{kind}::MIN")
        } else if self == Self::from(kind.max_u128()) {
            write!(f, "{kind}::MAX")
        } else {
            match self.0 {
                Bound::Negative(n) => write!(f, "{n}"),
                Bound::Nonnegative(n) => write!(f, "{n}"),
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntInterval {
    pub lo: IntVal,
    pub hi: IntVal,
}

impl IntInterval {
    pub fn signed(lo: i128, hi: i128) -> Self {
        Self { lo: lo.into(), hi: hi.into() }
    }

    pub fn unsigned(lo: u128, hi: u128) -> Self {
        Self { lo: lo.into(), hi: hi.into() }
    }

    pub fn full(kind: IntKind) -> Self {
        kind.full_interval_for_target(None)
    }

    pub fn contains(self, n: IntVal) -> bool {
        self.lo <= n && n <= self.hi
    }

    fn validate(self, bounds: Self) -> Result<(), OverflowReason> {
        if self.lo > self.hi || self.lo < bounds.lo {
            Err(OverflowReason::MayUnderflowMin)
        } else if self.hi > bounds.hi {
            Err(OverflowReason::MayOverflowMax)
        } else {
            Ok(())
        }
    }

    fn hull(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OverflowWitness {
    pub op: CheckedArithOp,
    pub int_kind: IntKind,
    pub lhs: IntInterval,
    pub rhs: IntInterval,
    pub reason: OverflowReason,
}

pub struct PanicEffectWitness<'a>(&'a OverflowWitness);

impl OverflowWitness {
    pub fn panic_effect_witness(&self) -> PanicEffectWitness<'_> {
        PanicEffectWitness(self)
    }
}

impl fmt::Display for PanicEffectWitness<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {UNPROVED_ARITH_PANIC_WITNESS}", self.0)
    }
}

impl fmt::Display for OverflowWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kind = self.int_kind;
        for (prefix, interval) in [("lhs in ", self.lhs), (", rhs in ", self.rhs)] {
            f.write_str(prefix)?;
            interval.lo.endpoint(kind, f)?;
            f.write_str("..=")?;
            interval.hi.endpoint(kind, f)?;
        }
        write!(f, " -> {}", self.op.op_noun())?;
        match self.reason {
            OverflowReason::InvalidBitWidth => write!(f, " has invalid integer width for {kind}"),
            OverflowReason::MayOverflowMax => write!(f, " may overflow {kind}::MAX"),
            OverflowReason::MayUnderflowMin => write!(f, " may underflow {kind}::MIN"),
            OverflowReason::MayDivideByZero => f.write_str(" may divide by zero"),
            OverflowReason::SignedMinDivNegOne => {
                write!(f, " may overflow ({kind}::MIN {} -1)", self.op.symbol())
            }
            OverflowReason::ShiftCountOutOfRange { max_shift } => {
                if self.rhs.lo < IntVal::ZERO {
                    write!(f, " count may lie outside 0..={max_shift}")
                } else {
                    write!(f, " count may exceed {max_shift}")
                }
            }
        }
    }
}

// Division and remainder hazards are checked over the whole rectangle before
// evaluating corners. A signed product overflows below MIN iff signs differ.
fn corner(op: CheckedArithOp, kind: IntKind, a: IntVal, b: IntVal) -> Result<IntVal, OverflowReason> {
    use CheckedArithOp::{Add, Sub, Mul, Div, Rem, Shl, Shr};
    use OverflowReason::{MayOverflowMax, MayUnderflowMin};
    let value = if kind.is_signed() {
        let (x, y) = (a.signed_bits(), b.signed_bits());
        let (result, negative) = match op {
            Add => (x.checked_add(y), x < 0),
            Sub => (x.checked_sub(y), x < 0),
            Mul => (x.checked_mul(y), (x < 0) != (y < 0)),
            Div => (x.checked_div(y), false),
            Rem => (x.checked_rem(y), false),
            Shl | Shr => return Err(OverflowReason::ShiftCountOutOfRange { max_shift: kind.bit_width() - 1 }),
        };
        IntVal::from(result.ok_or(if negative { MayUnderflowMin } else { MayOverflowMax })?)
    } else {
        let (x, y) = (a.bits(), b.bits());
        let result = match op {
            Add => x.checked_add(y),
            Sub => x.checked_sub(y),
            Mul => x.checked_mul(y),
            Div => x.checked_div(y),
            Rem => x.checked_rem(y),
            Shl | Shr => return Err(OverflowReason::ShiftCountOutOfRange { max_shift: kind.bit_width() - 1 }),
        };
        IntVal::from(result.ok_or(if op == Sub { MayUnderflowMin } else { MayOverflowMax })?)
    };
    Ok(value)
}

// Truncating division makes the remainder follow the dividend's sign. Its
// magnitude is strictly below the divisor's, even for a divisor of i128::MIN.
fn remainder(kind: IntKind, lhs: IntInterval, rhs: IntInterval) -> Result<IntInterval, OverflowReason> {
    let (a, b) = (rhs.lo.magnitude(), rhs.hi.magnitude());
    if lhs.lo.magnitude().max(lhs.hi.magnitude()) < a.min(b) {
        return Ok(lhs);
    }
    if rhs.lo == rhs.hi
        && corner(CheckedArithOp::Div, kind, lhs.lo, rhs.lo)?
            == corner(CheckedArithOp::Div, kind, lhs.hi, rhs.hi)?
    {
        return Ok(IntInterval {
            lo: corner(CheckedArithOp::Rem, kind, lhs.lo, rhs.lo)?,
            hi: corner(CheckedArithOp::Rem, kind, lhs.hi, rhs.hi)?,
        });
    }
    let limit = a.max(b).checked_sub(1).ok_or(OverflowReason::MayDivideByZero)?;
    let lo = if lhs.lo < IntVal::ZERO {
        let magnitude = i128::try_from(limit).map_err(|_| OverflowReason::MayOverflowMax)?;
        lhs.lo.max(IntVal::from(-magnitude))
    } else {
        IntVal::ZERO
    };
    Ok(IntInterval { lo, hi: lhs.hi.max(IntVal::ZERO).min(IntVal::from(limit)) })
}

fn shift(kind: IntKind, lhs: IntInterval, rhs: IntInterval, left: bool) -> Result<IntInterval, OverflowReason> {
    let width = kind.bit_width();
    let invalid = OverflowReason::ShiftCountOutOfRange { max_shift: width - 1 };
    if rhs.lo > rhs.hi || rhs.lo < IntVal::ZERO || rhs.hi >= IntVal::from(u128::from(width)) {
        return Err(invalid);
    }
    let start = u32::try_from(rhs.lo.bits()).map_err(|_| invalid)?;
    let end = u32::try_from(rhs.hi.bits()).map_err(|_| invalid)?;
    let pad = 128 - width;
    let mask = u128::MAX >> pad;
    let at = |count: u32| {
        if !left {
            let shr = |x: IntVal| {
                if kind.is_signed() {
                    IntVal::from(x.signed_bits() >> count)
                } else {
                    IntVal::from(x.bits() >> count)
                }
            };
            return IntInterval { lo: shr(lhs.lo), hi: shr(lhs.hi) };
        }
        // Check the count only. Keep the low width bits, then sign-extend.
        let shl = |x: IntVal| {
            let bits = (x.bits() << count) & mask;
            if kind.is_signed() {
                IntVal::from(i128::from_le_bytes((bits << pad).to_le_bytes()) >> pad)
            } else {
                IntVal::from(bits)
            }
        };
        let (lo, hi) = (shl(lhs.lo), shl(lhs.hi));
        // The ordered input span fits u128 even across zero. The image rises
        // by 2^count until it wraps. A complete period or a reversed pair
        // includes both extreme multiples, regardless of the starting point.
        let span = lhs.hi.bits().wrapping_sub(lhs.lo.bits());
        if span > (mask >> count) || lo > hi {
            IntInterval {
                lo: kind.min_i128().into(),
                hi: ((kind.max_u128() >> count) << count).into(),
            }
        } else {
            IntInterval { lo, hi }
        }
    };
    // Right shift is monotone in count for each endpoint. Left shift may
    // attain an extremum at an interior count, so visit at most 128 images.
    if left {
        let mut range = at(start);
        let mut count = start;
        while count < end {
            count += 1;
            range = range.hull(at(count));
        }
        Ok(range)
    } else {
        Ok(at(start).hull(at(end)))
    }
}

#[blaze::pure]
pub fn prove_no_overflow(
    op: CheckedArithOp, kind: IntKind, lhs: IntInterval, rhs: IntInterval,
) -> Result<(ProvenNoOverflowToken, IntInterval), OverflowWitness> {
    prove_no_overflow_for_target(op, kind, None, lhs, rhs)
}

#[blaze::pure]
pub fn prove_no_overflow_for_target(
    op: CheckedArithOp, kind: IntKind, ptr_bits: Option<TargetPtrBits>, lhs: IntInterval, rhs: IntInterval,
) -> Result<(ProvenNoOverflowToken, IntInterval), OverflowWitness> {
    prove_no_overflow_for_expr(0, op, kind, ptr_bits, lhs, rhs)
}

#[blaze::pure]
pub fn prove_no_overflow_for_expr(
    expr_index: u32, op: CheckedArithOp, kind: IntKind, ptr_bits: Option<TargetPtrBits>,
    lhs: IntInterval, rhs: IntInterval,
) -> Result<(ProvenNoOverflowToken, IntInterval), OverflowWitness> {
    let witness = |reason| OverflowWitness { op, int_kind: kind, lhs, rhs, reason };
    if !kind.is_valid() {
        return Err(witness(OverflowReason::InvalidBitWidth));
    }
    let domain = kind.for_target(ptr_bits.unwrap_or(TargetPtrBits::Bits32));
    let bounds = IntInterval::full(domain);
    lhs.validate(bounds).map_err(witness)?;
    let mut output = evaluate_range(op, domain, lhs, rhs, bounds).map_err(witness)?;
    output.validate(bounds).map_err(witness)?;
    // Every arithmetic result that fits 32 bits is identical at 64 bits, except
    // left shifts, which discard high bits according to the target width.
    if ptr_bits.is_none() && op == CheckedArithOp::Shl && matches!(kind, IntKind::Isize | IntKind::Usize) {
        let wide = shift(kind.for_target(TargetPtrBits::Bits64), lhs, rhs, true).map_err(witness)?;
        output = output.hull(wide);
    }
    Ok((ProvenNoOverflowToken { expr_index, op, int_kind: kind, ptr_bits }, output))
}

fn evaluate_range(
    op: CheckedArithOp, kind: IntKind, lhs: IntInterval, rhs: IntInterval, bounds: IntInterval,
) -> Result<IntInterval, OverflowReason> {
    use CheckedArithOp::{Div, Rem, Shl, Shr};
    if matches!(op, Shl | Shr) {
        return shift(kind, lhs, rhs, op == Shl);
    }
    rhs.validate(bounds)?;
    if matches!(op, Div | Rem) {
        if rhs.contains(IntVal::ZERO) {
            return Err(OverflowReason::MayDivideByZero);
        }
        if kind.is_signed() && lhs.contains(bounds.lo) && rhs.contains(IntVal::from(-1_i128)) {
            return Err(OverflowReason::SignedMinDivNegOne);
        }
        if op == Rem {
            return remainder(kind, lhs, rhs);
        }
    }
    // Each operation is monotone along either axis with the other
    // operand fixed (the divisor interval is entirely on one side of zero).
    let mut result = IntInterval { lo: bounds.hi, hi: bounds.lo };
    for x in [lhs.lo, lhs.hi] {
        for y in [rhs.lo, rhs.hi] {
            let n = corner(op, kind, x, y)?;
            result = result.hull(IntInterval { lo: n, hi: n });
        }
    }
    Ok(result)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExplicitOverflowMode { Wrapping, Saturating, Checked }

impl ExplicitOverflowMode {
    pub const fn supports_op(self, op: CheckedArithOp) -> bool {
        use CheckedArithOp::{Add, Sub, Mul, Div, Rem, Shl, Shr};
        match self {
            Self::Wrapping | Self::Checked => true,
            Self::Saturating => match op {
                Add | Sub | Mul | Div => true,
                Rem | Shl | Shr => false,
            },
        }
    }
}

/// Overflowing and strict methods explicitly observe or enforce overflow.
/// Carry and borrow operations return the extra bit to the caller.
pub fn is_explicit_overflow_method(name: &str) -> Option<ExplicitOverflowMode> {
    let (family, suffix) = name.split_once('_')?;
    let basic = matches!(suffix, "add" | "sub" | "mul" | "div" | "neg" | "pow");
    let regular = basic || matches!(suffix, "div_euclid" | "rem" | "rem_euclid" | "shl" | "shr");
    let mixed = matches!(suffix, "add_signed" | "add_unsigned" | "sub_signed" | "sub_unsigned");
    if family == "wrapping" && (regular || mixed) {
        Some(ExplicitOverflowMode::Wrapping)
    } else if family == "saturating" && (basic || mixed) {
        Some(ExplicitOverflowMode::Saturating)
    } else if (matches!(family, "checked" | "overflowing" | "strict") && (regular || mixed))
        || matches!(name, "checked_ilog" | "checked_ilog2" | "checked_ilog10"
            | "carrying_add" | "carrying_mul" | "borrowing_sub")
    {
        Some(ExplicitOverflowMode::Checked)
    } else {
        None
    }
}

/// Strict methods trap on overflow. A zero divisor can also trap independently of overflow.
pub const TRAPPING_EXPLICIT_METHODS: &[&str] = &[
    "wrapping_div", "wrapping_div_euclid", "wrapping_rem", "wrapping_rem_euclid",
    "saturating_div",
    "overflowing_div", "overflowing_div_euclid", "overflowing_rem", "overflowing_rem_euclid",
    "strict_add", "strict_sub", "strict_mul",
    "strict_div", "strict_div_euclid", "strict_rem", "strict_rem_euclid",
    "strict_shl", "strict_shr", "strict_neg", "strict_pow",
    "strict_add_signed", "strict_add_unsigned", "strict_sub_signed", "strict_sub_unsigned",
];

pub fn is_trapping_explicit_method(name: &str) -> bool {
    TRAPPING_EXPLICIT_METHODS.contains(&name)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedArithEntry {
    expr_index: u32,
    op: CheckedArithOp,
    int_kind: IntKind,
    ptr_bits: Option<TargetPtrBits>,
    mode: ArithOverflowMode,
    traps: bool,
}

impl CheckedArithEntry {
    pub fn proven(token: ProvenNoOverflowToken) -> Self {
        let ProvenNoOverflowToken { expr_index, op, int_kind, ptr_bits } = token;
        Self { expr_index, op, int_kind, ptr_bits, mode: ArithOverflowMode::ProvenNoOverflow, traps: false }
    }

    pub fn checked_by_default(expr_index: u32, op: CheckedArithOp, int_kind: IntKind) -> Option<Self> {
        if !int_kind.is_valid() {
            return None;
        }
        Some(Self {
            expr_index, op, int_kind, ptr_bits: None, mode: ArithOverflowMode::CheckedByDefault, traps: true,
        })
    }

    pub fn explicit(
        expr_index: u32, op: CheckedArithOp, int_kind: IntKind, mode: ExplicitOverflowMode,
    ) -> Option<Self> {
        if !int_kind.is_valid() || !mode.supports_op(op) {
            return None;
        }
        let mode = match mode {
            ExplicitOverflowMode::Wrapping => ArithOverflowMode::ExplicitWrapping,
            ExplicitOverflowMode::Saturating => ArithOverflowMode::ExplicitSaturating,
            ExplicitOverflowMode::Checked => ArithOverflowMode::ExplicitChecked,
        };
        Some(Self { expr_index, op, int_kind, ptr_bits: None, mode, traps: mode.requires_panic_for_op(op) })
    }

    /// Strict, overflowing and checked methods share a mode but can differ in panic behavior.
    pub fn explicit_for_method(
        expr_index: u32, op: CheckedArithOp, int_kind: IntKind, method: &str,
    ) -> Option<Self> {
        use CheckedArithOp::{Add, Sub, Mul, Div, Rem, Shl, Shr};
        let mode = is_explicit_overflow_method(method)?;
        let (_, suffix) = method.split_once('_')?;
        let matches_op = match op {
            Add => matches!(suffix, "add" | "add_signed" | "add_unsigned"),
            Sub => matches!(suffix, "sub" | "sub_signed" | "sub_unsigned"),
            Mul => suffix == "mul",
            Div => matches!(suffix, "div" | "div_euclid"),
            Rem => matches!(suffix, "rem" | "rem_euclid"),
            Shl => suffix == "shl",
            Shr => suffix == "shr",
        };
        if !matches_op {
            return None;
        }
        let entry = Self::explicit(expr_index, op, int_kind, mode)?;
        Some(Self { traps: is_trapping_explicit_method(method), ..entry })
    }

    pub fn expr_index(&self) -> u32 { self.expr_index }
    pub fn op(&self) -> CheckedArithOp { self.op }
    pub fn int_kind(&self) -> IntKind { self.int_kind }
    pub fn ptr_bits(&self) -> Option<TargetPtrBits> { self.ptr_bits }
    pub fn mode(&self) -> ArithOverflowMode { self.mode }
    pub const fn traps_in_all_builds(&self) -> bool { self.traps }
    pub const fn requires_panic_effect(&self) -> bool { self.traps }
    pub fn proven_no_overflow(&self) -> bool { matches!(self.mode, ArithOverflowMode::ProvenNoOverflow) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckedArithInsertError {
    TargetMismatch,
    Alloc(AllocFailure),
}

/// Sparse, ordered by expression index. Insertion in AIR order only appends.
#[blaze::linear]
pub struct CheckedArithTable {
    target_ptr_bits: Option<TargetPtrBits>,
    entries: Vec<CheckedArithEntry>,
}

impl CheckedArithTable {
    pub const fn new() -> Self { Self::new_for_target(None) }

    pub const fn new_for_target(target_ptr_bits: Option<TargetPtrBits>) -> Self {
        Self { target_ptr_bits, entries: Vec::new() }
    }

    pub fn entries(&self) -> &[CheckedArithEntry] { self.entries.as_slice() }

    pub fn requires_panic_effect(&self) -> bool {
        self.entries().iter().any(CheckedArithEntry::requires_panic_effect)
    }

    fn position(&self, expr_index: u32) -> usize {
        self.entries.as_slice().partition_point(|row| row.expr_index < expr_index)
    }

    pub fn lookup(&self, expr_index: u32) -> Option<CheckedArithEntry> {
        self.entries.as_slice().get(self.position(expr_index))
            .filter(|row| row.expr_index == expr_index).copied()
    }

    /// Replace a previous analysis of the same expression.
    pub fn try_push(&mut self, entry: CheckedArithEntry) -> Result<(), CheckedArithInsertError>
    using alloc: Alloc<'_> {
        if entry.ptr_bits().is_some() && entry.ptr_bits() != self.target_ptr_bits {
            return Err(CheckedArithInsertError::TargetMismatch);
        }
        let index = self.position(entry.expr_index);
        if let Some(slot) = self.entries.as_mut_slice().get_mut(index)
            .filter(|row| row.expr_index == entry.expr_index)
        {
            *slot = entry;
            return Ok(());
        }
        self.entries.try_insert_shift(index, entry).map_err(|e| CheckedArithInsertError::Alloc(e.why))
    }
}

impl DropWith<Alloc<'_>> for CheckedArithTable {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.entries.drop_with(alloc);
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ArithOverflowMode, CheckedArithEntry, CheckedArithInsertError, CheckedArithOp,
        CheckedArithTable, ExplicitOverflowMode, IntInterval, IntKind, IntVal, OverflowReason,
        OverflowWitness, ProvenNoOverflowToken, TargetPtrBits, is_explicit_overflow_method,
        is_trapping_explicit_method, prove_no_overflow, prove_no_overflow_for_expr, prove_no_overflow_for_target,
    };
    use blaze_own::DropWith;
    use core::fmt;
    use ExplicitOverflowMode::{Checked, Saturating, Wrapping};
    use CheckedArithOp::{Add, Sub, Mul, Div, Rem, Shl, Shr};
    use IntKind::{I8, I32, I128, U8, U32, U128};
    use OverflowReason::{MayOverflowMax, MayUnderflowMin, SignedMinDivNegOne};
    use blaze_own::testing::heap;
    use core::fmt::Write;

    fn s(a: i128, b: i128) -> IntInterval { IntInterval::signed(a, b) }
    fn u(a: u128, b: u128) -> IntInterval { IntInterval::unsigned(a, b) }

    fn proof(
        op: CheckedArithOp, kind: IntKind, lhs: IntInterval, rhs: IntInterval,
    ) -> Result<IntInterval, OverflowReason> {
        prove_no_overflow(op, kind, lhs, rhs).map(|(_, output)| output).map_err(|w| w.reason)
    }

    #[test]
    fn propagate_across_all_widths() {
        for kind in [
            I8, IntKind::I16, I32, IntKind::I64, I128, IntKind::SignedBits(24),
            U8, IntKind::U16, U32, IntKind::U64, U128, IntKind::UnsignedBits(24),
        ] {
            let full = IntInterval::full(kind);
            assert_eq!(proof(Add, kind, full, s(0, 0)), Ok(full));
            assert_eq!(proof(Add, kind, full, s(1, 1)), Err(MayOverflowMax));
            assert_eq!(proof(Sub, kind, full, s(1, 1)), Err(MayUnderflowMin));
            let half = proof(Shr, kind, full, s(1, 1));
            let doubled = half.and_then(|range| proof(Mul, kind, range, s(2, 2)));
            assert_eq!(doubled, Ok(IntInterval {
                lo: full.lo,
                hi: IntVal::from(kind.max_u128() - 1),
            }));
        }
    }

    #[test]
    fn portable_pointer_proofs_cover_both_targets() {
        use IntKind::{Isize, Usize};
        use TargetPtrBits::{Bits32, Bits64};
        let max = u128::from(u32::MAX);
        let one = u(1, 1);
        assert_eq!(Usize.full_interval_for_target(None), IntInterval::full(IntKind::U64));
        assert_eq!(Isize.full_interval_for_target(None), IntInterval::full(IntKind::I64));
        assert_eq!(Usize.full_interval_for_target(Some(Bits32)), IntInterval::full(U32));
        assert_eq!(Isize.full_interval_for_target(Some(Bits32)), IntInterval::full(I32));
        for target in [None, Some(Bits32), Some(Bits64)] {
            let full = Usize.full_interval_for_target(target);
            assert!(prove_no_overflow_for_target(Add, Usize, target, full, one).is_err());
        }
        for (op, kind, lhs, rhs, result) in [
            (Add, Usize, u(max, max), one, u(max + 1, max + 1)),
            (Shl, Usize, one, u(32, 32), u(max + 1, max + 1)),
            (Div, Isize, s(-2147483648, -2147483648), s(-1, -1), s(2147483648, 2147483648)),
        ] {
            assert!(proof(op, kind, lhs, rhs).is_err());
            assert!(prove_no_overflow_for_target(op, kind, Some(Bits32), lhs, rhs).is_err());
            let wide = prove_no_overflow_for_target(op, kind, Some(Bits64), lhs, rhs);
            assert_eq!(wide.map(|(_, range)| range), Ok(result));
        }
        assert_eq!(proof(Shl, Usize, u(1 << 31, 1 << 31), one), Ok(u(0, 1 << 32)));
        assert_eq!(proof(Shl, Isize, one, u(31, 31)), Ok(s(-2147483648, 2147483648)));
    }

    #[test]
    fn arbitrary_width_domains() {
        use IntKind::{SignedBits, UnsignedBits};
        let kind = UnsignedBits(24);
        assert_eq!(proof(Add, kind, u(0, 100), u(1, 10)), Ok(u(1, 110)));
        assert_eq!(proof(Add, kind, u(0, 0xff_ffff), u(1, 1)), Err(MayOverflowMax));
        assert_eq!(IntInterval::full(SignedBits(1)), s(-1, 0));
        assert_eq!(IntInterval::full(UnsignedBits(1)), u(0, 1));
        assert_eq!(IntInterval::full(SignedBits(128)), IntInterval::full(I128));
        assert_eq!(IntInterval::full(UnsignedBits(128)), IntInterval::full(U128));
        for width in [0, 129, u16::MAX] {
            for invalid in [SignedBits(width), UnsignedBits(width)] {
                assert!(!invalid.is_valid());
                assert_eq!(CheckedArithEntry::checked_by_default(0, Add, invalid), None);
                for mode in [Wrapping, Saturating, Checked] {
                    assert_eq!(CheckedArithEntry::explicit(0, Add, invalid, mode), None);
                }
                let range = IntInterval::full(invalid);
                assert_eq!(proof(Shl, invalid, range, u(0, 0)), Err(OverflowReason::InvalidBitWidth));
                assert_eq!(proof(Add, invalid, u(0, 0), u(0, 0)), Err(OverflowReason::InvalidBitWidth));
            }
        }
    }

    #[test]
    fn corners_and_extreme_operands() {
        let one = s(1, 1);
        let max = u(u128::MAX, u128::MAX);
        let min = s(i128::MIN, i128::MIN);
        assert_eq!(proof(Add, I8, s(-4, 5), s(-3, 6)), Ok(s(-7, 11)));
        assert_eq!(proof(Sub, I8, s(-4, 5), s(-3, 6)), Ok(s(-10, 8)));
        assert_eq!(proof(Mul, I8, s(-4, 5), s(-3, 6)), Ok(s(-24, 30)));
        assert_eq!(proof(Add, I8, s(127, 127), one), Err(MayOverflowMax));
        assert_eq!(proof(Sub, I8, s(-128, -128), one), Err(MayUnderflowMin));
        assert_eq!(proof(Mul, I8, s(-128, 0), s(-1, 0)), Err(MayOverflowMax));
        assert_eq!(proof(Sub, I128, min, one), Err(MayUnderflowMin));
        assert_eq!(proof(Add, I128, min, min), Err(MayUnderflowMin));
        assert_eq!(proof(Mul, I128, min, s(-1, -1)), Err(MayOverflowMax));
        assert_eq!(proof(Mul, I128, min, s(2, 2)), Err(MayUnderflowMin));
        assert_eq!(proof(Mul, I128, min, one), Ok(min));
        assert_eq!(proof(Mul, U128, max, one), Ok(max));
        assert_eq!(proof(Mul, U128, max, max), Err(MayOverflowMax));
        assert_eq!(proof(Add, U128, max, one), Err(MayOverflowMax));
        assert_eq!(proof(Sub, U128, max, max), Ok(s(0, 0)));
        assert_eq!(proof(Sub, U128, one, max), Err(MayUnderflowMin));
        assert!(proof(Add, U8, s(-1, 0), one).is_err());
        assert!(proof(Add, I8, s(2, 1), one).is_err());
        assert!(proof(Sub, I128, max, max).is_err());
    }

    #[test]
    fn quotient_and_remainder() {
        for op in [Div, Rem] {
            assert_eq!(proof(op, I128, IntInterval::full(I128), s(-2, -1)), Err(SignedMinDivNegOne));
            assert_eq!(proof(op, I8, s(-3, 4), s(-2, 1)), Err(OverflowReason::MayDivideByZero));
        }
        assert_eq!(proof(Div, I8, s(-9, 7), s(-3, -2)), Ok(s(-3, 4)));
        assert_eq!(proof(Rem, I8, s(-9, 7), s(-3, -2)), Ok(s(-2, 2)));
        assert_eq!(proof(Rem, I8, s(-8, -7), s(3, 3)), Ok(s(-2, -1)));
        assert_eq!(proof(Rem, I8, s(1, 3), s(4, 6)), Ok(s(1, 3)));
        let min = s(i128::MIN, i128::MIN);
        let max = u(u128::MAX, u128::MAX);
        assert_eq!(proof(Rem, I128, min, min), Ok(s(0, 0)));
        assert_eq!(proof(Rem, U128, max, u(2, 2)), Ok(s(1, 1)));
        assert_eq!(proof(Div, U128, max, u(1, 1)), Ok(max));
    }

    #[test]
    fn shift_counts_and_wrapping_images() {
        for op in [Shl, Shr] {
            for counts in [s(-1, 1), s(0, 8), u(0, u128::MAX)] {
                assert_eq!(proof(op, U8, s(1, 2), counts),
                    Err(OverflowReason::ShiftCountOutOfRange { max_shift: 7 }));
            }
        }
        assert_eq!(proof(Shl, U8, s(127, 128), s(1, 1)), Ok(s(0, 254)));
        assert_eq!(proof(Shl, I8, s(63, 64), s(1, 1)), Ok(s(-128, 126)));
        assert_eq!(proof(Shl, I8, s(-2, 2), s(1, 3)), Ok(s(-16, 16)));
        assert_eq!(proof(Shl, U8, s(64, 64), s(0, 2)), Ok(s(0, 128)));
        assert_eq!(proof(Shr, I8, s(-9, -4), s(1, 2)), Ok(s(-5, -1)));
        assert_eq!(proof(Shr, U128, u(u128::MAX, u128::MAX), s(127, 127)), Ok(s(1, 1)));
        assert_eq!(proof(Shl, I128, s(1, 1), s(127, 127)), Ok(s(i128::MIN, i128::MIN)));
    }

    // Consume the expected text directly, without allocating a formatting buffer.
    struct Expected<'a>(&'a str);
    impl Write for Expected<'_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.0 = self.0.strip_prefix(text).ok_or(fmt::Error)?;
            Ok(())
        }
    }

    #[test]
    fn panic_effect_witness_includes_the_failed_bound() -> fmt::Result {
        let Err(witness) = prove_no_overflow(Add, U32, IntInterval::full(U32), u(1, 1)) else {
            panic!("expected an unproved addition");
        };
        let mut expected = Expected("lhs in 0..=u32::MAX, rhs in 1..=1 -> sum may overflow u32::MAX: unproved arithmetic adds / {panic}; prove bounds via IntPatTy, use .checked_* / .wrapping_* / .saturating_*, or declare / {panic}");
        write!(&mut expected, "{}", witness.panic_effect_witness())?;
        assert!(expected.0.is_empty());
        Ok(())
    }

    #[test]
    fn only_default_addition_checks_trap_and_require_panic() -> Result<(), OverflowWitness> {
        let (proof, _) = prove_no_overflow(Add, U32, u(0, 100), u(1, 10))?;
        for (entry, traps) in [
            (CheckedArithEntry::checked_by_default(0, Add, U32), true),
            (Some(CheckedArithEntry::proven(proof)), false),
            (CheckedArithEntry::explicit(0, Add, U32, Wrapping), false),
            (CheckedArithEntry::explicit(0, Add, U32, Saturating), false),
            (CheckedArithEntry::explicit(0, Add, U32, Checked), false),
        ] {
            let Some(entry) = entry else { panic!("expected a valid u32 addition") };
            assert_eq!(entry.mode().traps_for_op(Add), traps);
            assert_eq!(entry.mode().requires_panic_for_op(Add), traps);
            assert_eq!(entry.traps_in_all_builds(), traps);
            assert_eq!(entry.requires_panic_effect(), traps);
        }
        Ok(())
    }

    #[test]
    fn explicit_method_must_match_operation() {
        assert_eq!(CheckedArithEntry::explicit_for_method(0, Div, U32, "wrapping_add"), None);
        assert_eq!(CheckedArithEntry::explicit_for_method(0, Mul, U32, "checked_pow"), None);
    }

    #[test]
    fn explicit_method_panic_effects() -> Result<(), &'static str> {
        let alloc = heap().alloc();
        for (name, op, traps) in [
            ("strict_mul", Mul, true), ("strict_sub_signed", Sub, true),
            ("overflowing_div", Div, true), ("overflowing_div_euclid", Div, true),
            ("overflowing_rem", Rem, true), ("overflowing_rem_euclid", Rem, true),
            ("overflowing_mul", Mul, false), ("carrying_mul", Mul, false),
            ("carrying_add", Add, false), ("borrowing_sub", Sub, false),
            ("wrapping_add_signed", Add, false), ("checked_sub_unsigned", Sub, false),
            ("wrapping_div", Div, true), ("wrapping_div_euclid", Div, true),
            ("wrapping_rem", Rem, true), ("wrapping_rem_euclid", Rem, true),
            ("saturating_div", Div, true), ("checked_div", Div, false),
            ("wrapping_add", Add, false), ("saturating_add", Add, false),
            ("wrapping_shl", Shl, false), ("wrapping_shr", Shr, false),
        ] {
            let entry = CheckedArithEntry::explicit_for_method(0, op, U32, name).ok_or(name)?;
            assert_eq!(is_trapping_explicit_method(name), traps, "{name}");
            assert_eq!(entry.traps_in_all_builds(), traps, "{name}");
            assert_eq!(entry.requires_panic_effect(), traps, "{name}");
            with alloc = alloc {
                let mut table = CheckedArithTable::new();
                assert_eq!(table.try_push(entry), Ok(()));
                assert_eq!(table.requires_panic_effect(), traps, "{name}");
                table.drop_with(alloc);
            }
        }
        for name in ["strict_mul", "strict_rem_euclid", "overflowing_mul", "carrying_add", "borrowing_sub"] {
            assert_eq!(is_explicit_overflow_method(name), Some(Checked));
            assert_eq!(is_trapping_explicit_method(name), name.starts_with("strict_"), "{name}");
        }
        Ok(())
    }

    #[test]
    fn exact_witnesses() -> fmt::Result {
        for (op, kind, lhs, rhs, text) in [
            (Add, IntKind::UnsignedBits(24), u(0, 0xff_ffff), u(1, 1),
             "lhs in 0..=u24::MAX, rhs in 1..=1 -> sum may overflow u24::MAX"),
            (Sub, IntKind::SignedBits(24), s(-8388608, 0), s(1, 1),
             "lhs in i24::MIN..=0, rhs in 1..=1 -> difference may underflow i24::MIN"),
            (Add, U32, IntInterval::full(U32), s(1, 10),
             "lhs in 0..=u32::MAX, rhs in 1..=10 -> sum may overflow u32::MAX"),
            (Sub, I32, s(i128::from(i32::MIN), 0), s(1, 10),
             "lhs in i32::MIN..=0, rhs in 1..=10 -> difference may underflow i32::MIN"),
            (Div, U32, s(0, 100), s(0, 5),
             "lhs in 0..=100, rhs in 0..=5 -> quotient may divide by zero"),
            (Div, I32, IntInterval::full(I32), s(-1, -1),
             "lhs in i32::MIN..=i32::MAX, rhs in -1..=-1 -> quotient may overflow (i32::MIN / -1)"),
            (Shl, U32, IntInterval::full(U32), s(0, 64),
             "lhs in 0..=u32::MAX, rhs in 0..=64 -> left shift count may exceed 31"),
        ] {
            let Err(witness) = prove_no_overflow(op, kind, lhs, rhs) else {
                panic!("unexpected proof for {op:?}");
            };
            let mut expected = Expected(text);
            write!(&mut expected, "{witness}")?;
            assert!(expected.0.is_empty());
        }
        Ok(())
    }

    #[test]
    fn explicit_methods() {
        for name in ["wrapping_add", "wrapping_sub", "wrapping_mul", "wrapping_div",
                     "wrapping_rem", "wrapping_shl", "wrapping_shr", "wrapping_neg",
                     "wrapping_div_euclid", "wrapping_rem_euclid", "wrapping_pow",
                     "wrapping_add_signed", "wrapping_add_unsigned", "wrapping_sub_signed", "wrapping_sub_unsigned"] {
            assert_eq!(is_explicit_overflow_method(name), Some(Wrapping));
        }
        for name in ["saturating_add", "saturating_sub", "saturating_mul", "saturating_div", "saturating_neg",
                     "saturating_pow", "saturating_add_signed", "saturating_add_unsigned",
                     "saturating_sub_signed", "saturating_sub_unsigned"] {
            assert_eq!(is_explicit_overflow_method(name), Some(Saturating));
        }
        for name in ["checked_add", "checked_sub", "checked_mul", "checked_div", "checked_rem",
                     "checked_shl", "checked_shr", "checked_neg", "overflowing_sub", "strict_mul",
                     "checked_div_euclid", "checked_rem_euclid", "checked_pow", "checked_add_signed",
                     "checked_add_unsigned", "checked_sub_signed", "checked_sub_unsigned", "checked_ilog", "checked_ilog2",
                     "checked_ilog10", "overflowing_pow", "strict_rem_euclid", "overflowing_add_signed",
                     "overflowing_sub_signed", "strict_sub_signed", "strict_sub_unsigned",
                     "borrowing_sub", "carrying_add", "carrying_mul"] {
            assert_eq!(is_explicit_overflow_method(name), Some(Checked));
        }
        for name in ["add", "unchecked_add", "checked_cast", "saturating_rem", "strict_",
                     "strict_bogus", "overflowing_ilog", "strict_ilog2", "carrying_sub", "borrowing_mul",
                     "saturating_div_euclid", "checked_add_extra", "checked_ilog3"] {
            assert_eq!(is_explicit_overflow_method(name), None);
            assert!(!is_trapping_explicit_method(name), "{name}");
            assert_eq!(CheckedArithEntry::explicit_for_method(0, Add, U32, name), None);
        }
    }

    #[test]
    fn entry_carries_the_proved_operation() -> Result<(), OverflowWitness> {
        let (token, _) = prove_no_overflow_for_expr(9, Sub, I8, None, s(-3, 4), s(1, 1))?;
        let entry = CheckedArithEntry::proven(token);
        assert_eq!((entry.expr_index(), entry.op(), entry.int_kind()), (9, Sub, I8));
        assert_eq!(entry.ptr_bits(), None);
        assert_eq!(entry.mode(), ArithOverflowMode::ProvenNoOverflow);
        assert!(entry.proven_no_overflow());
        let default = CheckedArithEntry::checked_by_default(9, Sub, I8);
        assert_eq!(default.map(|row| row.mode()), Some(ArithOverflowMode::CheckedByDefault));
        assert_eq!(default.map(|row| row.proven_no_overflow()), Some(false));
        for (mode, expected) in [
            (Checked, ArithOverflowMode::ExplicitChecked),
            (Saturating, ArithOverflowMode::ExplicitSaturating),
            (Wrapping, ArithOverflowMode::ExplicitWrapping),
        ] {
            let explicit = CheckedArithEntry::explicit(9, Sub, I8, mode);
            assert_eq!(explicit.map(|row| row.mode()), Some(expected));
            assert_eq!(explicit.map(|row| row.proven_no_overflow()), Some(false));
        }
        Ok(())
    }

    #[test]
    fn explicit_modes_accept_only_supported_ops() {
        for op in [Add, Sub, Mul, Div, Rem, Shl, Shr] {
            for mode in [Wrapping, Saturating, Checked] {
                let valid = mode != Saturating || matches!(op, Add | Sub | Mul | Div);
                assert_eq!(mode.supports_op(op), valid);
                let entry = CheckedArithEntry::explicit(7, op, U32, mode);
                assert_eq!(entry.is_some(), valid);
                if let Some(entry) = entry {
                    let traps = mode != Checked && matches!(op, Div | Rem);
                    assert_eq!(entry.traps_in_all_builds(), traps);
                    assert_eq!(entry.requires_panic_effect(), traps);
                }
            }
        }
    }

    #[test]
    fn union_requires_identical_proof_subjects() -> Result<(), OverflowWitness> {
        use TargetPtrBits::{Bits32, Bits64};
        let target = Some(Bits64);
        let one = u(1, 1);
        let (a, _) = prove_no_overflow_for_expr(3, Add, U32, target, one, one)?;
        let (b, _) = prove_no_overflow_for_expr(3, Add, U32, target, u(5, 7), one)?;
        assert_eq!(ProvenNoOverflowToken::combine_union(&[]), None);
        assert_eq!(ProvenNoOverflowToken::combine_union(&[a, b]), Some(a));
        for (index, op, kind, bits) in [
            (4, Add, U32, target), (3, Sub, U32, target), (3, Add, I32, target),
            (3, Add, U32, Some(Bits32)), (3, Add, U32, None),
        ] {
            let (other, _) = prove_no_overflow_for_expr(index, op, kind, bits, one, one)?;
            assert_eq!(ProvenNoOverflowToken::combine_union(&[a, b, other]), None);
        }
        Ok(())
    }

    #[test]
    fn table_requires_compatible_proof_target() -> Result<(), OverflowWitness> {
        use TargetPtrBits::{Bits32, Bits64};
        let targets = [None, Some(Bits32), Some(Bits64)];
        let one = u(1, 1);
        let (portable, _) = prove_no_overflow(Add, IntKind::Usize, one, one)?;
        let baseline = CheckedArithEntry::proven(portable);
        assert_eq!(baseline.expr_index(), 0);
        let alloc = heap().alloc();
        for bits in targets {
            let (token, _) = prove_no_overflow_for_target(Sub, IntKind::Usize, bits, one, one)?;
            let entry = CheckedArithEntry::proven(token);
            assert_eq!(entry.ptr_bits(), bits);
            assert_eq!(entry.expr_index(), 0);
            for target in targets {
                with alloc = alloc {
                    let mut table = CheckedArithTable::new_for_target(target);
                    assert_eq!(table.try_push(baseline), Ok(()));
                    if bits.is_none() || bits == target {
                        assert_eq!(table.try_push(entry), Ok(()));
                        assert_eq!(table.lookup(0), Some(entry));
                    } else {
                        assert_eq!(table.try_push(entry), Err(CheckedArithInsertError::TargetMismatch));
                        assert_eq!(table.lookup(0), Some(baseline));
                    }
                    table.drop_with(alloc);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn sparse_table_reanalysis() -> Result<(), &'static str> {
        let row = CheckedArithEntry::explicit(7, Add, U32, Checked).ok_or("checked add")?;
        let other = CheckedArithEntry::checked_by_default(2, Add, U32).ok_or("default add")?;
        let revised = CheckedArithEntry::explicit(7, Sub, U32, Checked).ok_or("checked sub")?;
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut table = CheckedArithTable::new();
            assert!(!table.requires_panic_effect());
            for entry in [row, other, revised] {
                assert_eq!(table.try_push(entry), Ok(()));
            }
            assert_eq!(table.entries(), &[other, revised]);
            assert!(table.requires_panic_effect());
            assert_eq!(table.lookup(7), Some(revised));
            assert_eq!(table.lookup(2), Some(other));
            assert_eq!(table.lookup(4), None);
            table.drop_with(alloc);
        }
        Ok(())
    }
}
