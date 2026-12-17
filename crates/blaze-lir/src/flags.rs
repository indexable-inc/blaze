//! What fits in an instruction's flag byte, and what a consumer may do with each bit.
//!
//! An operation's [`FlagClass`] (from [`Op::info`]) says which bits it may carry and what
//! each means. Every bit is one of three kinds ([`FlagKind`]):
//!
//! - a **promise** is opt-in UB the builder proved from Rust's semantics, and a consumer may
//!   drop it, which refines the program (`nsw`, `exact`, `inbounds`, fast-math);
//! - a **meaning** must be honoured or strengthened, never dropped: `volatile`, an atomic
//!   ordering (which may only be raised, up to `seq_cst`), a fence's single-thread scope (which
//!   may only widen to the system), a weak `cmpxchg` (which may be made strong);
//! - a **hint** may be dropped (`cold`, `expect_true`, `unpredictable`, `nontemporal`).
//!
//! The bits are those rustc's LLVM backend sets for the pinned nightly, and no more
//! (docs/plan/design/lir.md, "Rust's facts, and where each goes").
//!
//! [`Op::info`]: crate::Op::info

use core::{fmt, ops::BitOr};

/// Proofs supplied separately from instruction flags. The byte layout matches
/// `blaze_verify::VerifiedLawSet` so lowering needs no translation table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct AlgebraicLaws(u8);

impl AlgebraicLaws {
    pub const NONE: Self = Self(0);
    pub const ASSOCIATIVE: Self = Self(1 << 0);
    pub const COMMUTATIVE: Self = Self(1 << 1);
    pub const LEFT_IDENTITY: Self = Self(1 << 2);
    pub const RIGHT_IDENTITY: Self = Self(1 << 3);
    pub const IDEMPOTENT: Self = Self(1 << 4);
    pub const DISTRIBUTIVE: Self = Self(1 << 5);
    pub const FUNCTOR_FUSION: Self = Self(1 << 6);
    pub const CANONICAL_EQ: Self = Self(1 << 7);
    pub const IDENTITY: Self = Self::LEFT_IDENTITY.union(Self::RIGHT_IDENTITY);

    /// Decode the verifier's bits. Applying them to a call also requires
    /// a witness via [`crate::CallAlgebraicSpec::verified`].
    pub const fn from_verified_bits(bits: u8) -> Self {
        Self(bits)
    }

    pub const fn bits(self) -> u8 {
        self.0
    }

    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    pub const fn is_assoc_comm(self) -> bool {
        self.contains(Self::ASSOCIATIVE.union(Self::COMMUTATIVE))
    }

    /// Both sides must hold to use an identity without knowing operand order.
    pub const fn has_identity(self) -> bool {
        self.contains(Self::IDENTITY)
    }
}

impl BitOr for AlgebraicLaws {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        self.union(other)
    }
}

#[cfg(test)]
#[test]
fn verified_law_byte_layout() {
    use crate::AlgebraicLaws as Laws;

    assert_eq!(core::mem::size_of::<Laws>(), 1);
    assert_eq!(Laws::default(), Laws::NONE);
    assert_eq!(Laws::NONE.bits(), 0);
    assert!(Laws::NONE.is_empty());
    assert_eq!([
        Laws::ASSOCIATIVE, Laws::COMMUTATIVE, Laws::LEFT_IDENTITY, Laws::RIGHT_IDENTITY,
        Laws::IDEMPOTENT, Laws::DISTRIBUTIVE, Laws::FUNCTOR_FUSION, Laws::CANONICAL_EQ,
    ].map(Laws::bits), [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80]);
    assert_eq!(Laws::IDENTITY.bits(), 0x0c);
    assert!(Laws::IDENTITY.has_identity());
    assert!(!Laws::IDENTITY.without(Laws::LEFT_IDENTITY).has_identity());
    assert!((Laws::ASSOCIATIVE | Laws::COMMUTATIVE).is_assoc_comm());
    assert!(!Laws::ASSOCIATIVE.is_assoc_comm());
    for bits in u8::MIN..=u8::MAX {
        assert_eq!(Laws::from_verified_bits(bits).bits(), bits);
    }
}

/// An instruction's flag byte. Which bits mean what depends on the operation's [`FlagClass`]:
/// the constants below are named for their meaning, and two of different classes may share a
/// bit.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct Flags(pub u8);

/// Proof that a bulk operation permits ordinary memory accesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonvolatileBulk(());

/// Whether a bulk operation requires volatile memory accesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BulkAccess {
    Plain(NonvolatileBulk),
    Volatile,
}

impl Flags {
    pub const NONE: Flags = Flags(0);

    // Integer promises (`Wrap`, `Neg`, `Div`, `Rem`, `Or`, `Shl`, `Shr`, `Count`, `Cvt`), and
    // the pointer's (`PtrAdd`, `Mem`).
    /// No signed overflow (`unchecked_add` on a signed type, the checked arm of `+`); on a
    /// signed division, not `MIN / -1`.
    pub const NSW: Flags = Flags(1 << 0);
    /// No unsigned overflow; on `ptr_add`, the offset as unsigned does not wrap the address.
    pub const NUW: Flags = Flags(1 << 1);
    /// No remainder (`exact_div`), no bits shifted out (`lshr exact`).
    pub const EXACT: Flags = Flags(1 << 2);
    /// A division's divisor is not 0 (checked before it), a `clz`'s or `ctz`'s operand is
    /// not 0 (`ctlz_nonzero`).
    pub const NONZERO: Flags = Flags(1 << 3);
    /// A shift amount below the width (`unchecked_shl`), a float in its integer's range
    /// (`to_int_unchecked`).
    pub const IN_RANGE: Flags = Flags(1 << 4);
    /// An `or` of operands with no bit set in both (`disjoint_bitor`).
    pub const DISJOINT: Flags = Flags(1 << 5);
    /// The address stays in the bounds of its pointer's allocation (field projections,
    /// `ptr::add`, `ptr::offset`); on a load or store, its address plus its offset does.
    pub const INBOUNDS: Flags = Flags(1 << 6);

    // Memory: `Mem`, `Bulk`, `Atomic`, `Cmpxchg`.
    /// A meaning: the access is `read_volatile`/`write_volatile`, never merged, moved or
    /// removed.
    pub const VOLATILE: Flags = Flags(1 << 7);
    /// A hint: a store the cache need not keep (`nontemporal_store`).
    pub const NONTEMPORAL: Flags = Flags(1 << 0);
    /// A meaning: a `cmpxchg` that may fail spuriously (`compare_exchange_weak`). Strong is a
    /// strengthening.
    pub const WEAK: Flags = Flags(1 << 6);
    /// A meaning: a fence for the thread alone (`compiler_fence`). The system's is a
    /// strengthening.
    pub const SINGLE_THREAD: Flags = Flags(1 << 3);

    // Floats: `Float`, LLVM's fast-math flags (`fadd_fast`, `*_algebraic`), each a promise.
    pub const NNAN: Flags = Flags(1 << 0);
    pub const NINF: Flags = Flags(1 << 1);
    pub const NSZ: Flags = Flags(1 << 2);
    pub const ARCP: Flags = Flags(1 << 3);
    pub const CONTRACT: Flags = Flags(1 << 4);
    pub const AFN: Flags = Flags(1 << 5);
    pub const REASSOC: Flags = Flags(1 << 6);
    /// Every fast-math flag: what `fadd_fast` and its kin give LLVM.
    pub const FAST: Flags = Flags(0x7f);

    // Control hints: `Br`, `Select`, `Call`.
    /// The condition is likely true (`likely`): rustc's `cond_br_with_expect(.., Some(true))`.
    pub const EXPECT_TRUE: Flags = Flags(1 << 0);
    /// The condition is likely false (`unlikely`).
    pub const EXPECT_FALSE: Flags = Flags(1 << 1);
    /// The condition is not predictable (`select_unpredictable`).
    pub const UNPREDICTABLE: Flags = Flags(1 << 2);
    /// The callee is `#[cold]`.
    pub const COLD: Flags = Flags(1 << 0);
    /// The callee carries a verified `#[blaze::pure]` witness (`FnAttrs::PURE`, Rule 74):
    /// `EffectSet::PURE` (no panic/trap, no diverge, no alloc, no block, no mutable statics,
    /// no memory writes), deterministic and safe for CSE, LICM, PRE, and DCE.
    pub const PURE: Flags = Flags(1 << 1);

    pub const fn bits(self) -> u8 {
        self.0
    }

    pub const fn contains(self, other: Flags) -> bool {
        self.0 & other.0 == other.0
    }

    pub const fn bulk_access(self) -> BulkAccess {
        if self.contains(Self::VOLATILE) {
            BulkAccess::Volatile
        } else {
            BulkAccess::Plain(NonvolatileBulk(()))
        }
    }

    pub const fn union(self, other: Flags) -> Flags {
        Flags(self.0 | other.0)
    }

    pub const fn without(self, other: Flags) -> Flags {
        Flags(self.0 & !other.0)
    }

    /// The ordering of an `Atomic` or `Fence` class's flags, or a `Cmpxchg`'s on success.
    pub const fn ordering(self) -> Option<Ordering> {
        Ordering::from_bits(self.0 & 0x7)
    }

    /// A `Cmpxchg` class's ordering on failure.
    pub const fn failure(self) -> Option<Ordering> {
        Ordering::from_bits((self.0 >> 3) & 0x7)
    }

    /// These flags with `ordering` in the ordering field.
    pub const fn with_ordering(self, ordering: Ordering) -> Flags {
        Flags((self.0 & !0x7) | ordering.to_byte())
    }

    /// These flags with `ordering` in a `Cmpxchg`'s failure field.
    pub const fn with_failure(self, ordering: Ordering) -> Flags {
        Flags((self.0 & !(0x7 << 3)) | ((ordering.to_byte()) << 3))
    }
}

impl BitOr for Flags {
    type Output = Flags;

    fn bitor(self, other: Flags) -> Flags {
        self.union(other)
    }
}

/// What a consumer may do with a flag bit.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FlagKind {
    /// Opt-in UB: may be dropped.
    Promise,
    /// Must be honoured or strengthened.
    Meaning,
    /// May be dropped.
    Hint,
}

/// An atomic ordering. `SeqCst` is 0: an atomic that names none is sequentially consistent.
/// A consumer may raise an ordering (`Relaxed` to `Acquire`, anything to `SeqCst`), never
/// lower it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Ordering {
    SeqCst = 0,
    Relaxed = 1,
    Acquire = 2,
    Release = 3,
    AcqRel = 4,
}

impl Ordering {
    pub(crate) const fn to_byte(self) -> u8 {
        match self {
            Self::SeqCst => 0,
            Self::Relaxed => 1,
            Self::Acquire => 2,
            Self::Release => 3,
            Self::AcqRel => 4,
        }
    }

    pub const ALL: [Ordering; 5] =
        [Ordering::SeqCst, Ordering::Relaxed, Ordering::Acquire, Ordering::Release, Ordering::AcqRel];

    pub const fn from_bits(bits: u8) -> Option<Ordering> {
        match bits {
            0 => Some(Ordering::SeqCst),
            1 => Some(Ordering::Relaxed),
            2 => Some(Ordering::Acquire),
            3 => Some(Ordering::Release),
            4 => Some(Ordering::AcqRel),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Ordering::SeqCst => "seq_cst",
            Ordering::Relaxed => "relaxed",
            Ordering::Acquire => "acquire",
            Ordering::Release => "release",
            Ordering::AcqRel => "acq_rel",
        }
    }

    pub fn from_name(name: &str) -> Option<Ordering> {
        Ordering::ALL.into_iter().find(|it| it.name() == name)
    }

    /// Whether `self` is at least as strong as `other`: whether a consumer may give `self`
    /// where LIR says `other`. `Acquire` and `Release` are unordered with each other.
    pub const fn at_least(self, other: Ordering) -> bool {
        const fn rank(it: Ordering) -> (u8, u8) {
            // (acquire side, release side)
            match it {
                Ordering::Relaxed => (0, 0),
                Ordering::Acquire => (1, 0),
                Ordering::Release => (0, 1),
                Ordering::AcqRel => (1, 1),
                Ordering::SeqCst => (2, 2),
            }
        }
        let (a, b) = (rank(self), rank(other));
        a.0 >= b.0 && a.1 >= b.1
    }
}

/// An integer comparison, as `icmp`'s first operand.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum IntCond {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl IntCond {
    pub const ALL: [IntCond; 10] = [
        IntCond::Eq,
        IntCond::Ne,
        IntCond::Ult,
        IntCond::Ule,
        IntCond::Ugt,
        IntCond::Uge,
        IntCond::Slt,
        IntCond::Sle,
        IntCond::Sgt,
        IntCond::Sge,
    ];

    /// Compact predicate code used by value numbering.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Eq => 0,
            Self::Ne => 1,
            Self::Ult => 2,
            Self::Ule => 3,
            Self::Ugt => 4,
            Self::Uge => 5,
            Self::Slt => 6,
            Self::Sle => 7,
            Self::Sgt => 8,
            Self::Sge => 9,
        }
    }

    /// First operand word of an integer comparison.
    pub const fn word(self) -> u32 {
        u32::from_le_bytes([self.byte(), 0, 0, 0])
    }

    /// The comparison that produces the opposite truth value.
    pub const fn invert(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Ult => Self::Uge,
            Self::Uge => Self::Ult,
            Self::Ule => Self::Ugt,
            Self::Ugt => Self::Ule,
            Self::Slt => Self::Sge,
            Self::Sge => Self::Slt,
            Self::Sle => Self::Sgt,
            Self::Sgt => Self::Sle,
        }
    }

    /// The equivalent comparison with operands exchanged.
    pub const fn swap(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Ult => Self::Ugt,
            Self::Ugt => Self::Ult,
            Self::Ule => Self::Uge,
            Self::Uge => Self::Ule,
            Self::Slt => Self::Sgt,
            Self::Sgt => Self::Slt,
            Self::Sle => Self::Sge,
            Self::Sge => Self::Sle,
        }
    }

    pub const fn from_word(word: u32) -> Option<IntCond> {
        match word {
            0 => Some(IntCond::Eq),
            1 => Some(IntCond::Ne),
            2 => Some(IntCond::Ult),
            3 => Some(IntCond::Ule),
            4 => Some(IntCond::Ugt),
            5 => Some(IntCond::Uge),
            6 => Some(IntCond::Slt),
            7 => Some(IntCond::Sle),
            8 => Some(IntCond::Sgt),
            9 => Some(IntCond::Sge),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            IntCond::Eq => "eq",
            IntCond::Ne => "ne",
            IntCond::Ult => "ult",
            IntCond::Ule => "ule",
            IntCond::Ugt => "ugt",
            IntCond::Uge => "uge",
            IntCond::Slt => "slt",
            IntCond::Sle => "sle",
            IntCond::Sgt => "sgt",
            IntCond::Sge => "sge",
        }
    }

    pub fn from_name(name: &str) -> Option<IntCond> {
        IntCond::ALL.into_iter().find(|it| it.name() == name)
    }
}

/// A float comparison, as `fcmp`'s first operand: LLVM's sixteen, ordered (`o*`, false on a
/// NaN) and unordered (`u*`, true on a NaN).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum FloatCond {
    False,
    Oeq,
    Ogt,
    Oge,
    Olt,
    Ole,
    One,
    Ord,
    Uno,
    Ueq,
    Ugt,
    Uge,
    Ult,
    Ule,
    Une,
    True,
}

impl FloatCond {
    pub(crate) const fn to_word(self) -> u32 {
        match self {
            Self::False => 0,
            Self::Oeq => 1,
            Self::Ogt => 2,
            Self::Oge => 3,
            Self::Olt => 4,
            Self::Ole => 5,
            Self::One => 6,
            Self::Ord => 7,
            Self::Uno => 8,
            Self::Ueq => 9,
            Self::Ugt => 10,
            Self::Uge => 11,
            Self::Ult => 12,
            Self::Ule => 13,
            Self::Une => 14,
            Self::True => 15,
        }
    }

    pub const ALL: [FloatCond; 16] = [
        FloatCond::False,
        FloatCond::Oeq,
        FloatCond::Ogt,
        FloatCond::Oge,
        FloatCond::Olt,
        FloatCond::Ole,
        FloatCond::One,
        FloatCond::Ord,
        FloatCond::Uno,
        FloatCond::Ueq,
        FloatCond::Ugt,
        FloatCond::Uge,
        FloatCond::Ult,
        FloatCond::Ule,
        FloatCond::Une,
        FloatCond::True,
    ];

    pub const fn from_word(word: u32) -> Option<FloatCond> {
        match word {
            0 => Some(FloatCond::False),
            1 => Some(FloatCond::Oeq),
            2 => Some(FloatCond::Ogt),
            3 => Some(FloatCond::Oge),
            4 => Some(FloatCond::Olt),
            5 => Some(FloatCond::Ole),
            6 => Some(FloatCond::One),
            7 => Some(FloatCond::Ord),
            8 => Some(FloatCond::Uno),
            9 => Some(FloatCond::Ueq),
            10 => Some(FloatCond::Ugt),
            11 => Some(FloatCond::Uge),
            12 => Some(FloatCond::Ult),
            13 => Some(FloatCond::Ule),
            14 => Some(FloatCond::Une),
            15 => Some(FloatCond::True),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            FloatCond::False => "false",
            FloatCond::Oeq => "oeq",
            FloatCond::Ogt => "ogt",
            FloatCond::Oge => "oge",
            FloatCond::Olt => "olt",
            FloatCond::Ole => "ole",
            FloatCond::One => "one",
            FloatCond::Ord => "ord",
            FloatCond::Uno => "uno",
            FloatCond::Ueq => "ueq",
            FloatCond::Ugt => "ugt",
            FloatCond::Uge => "uge",
            FloatCond::Ult => "ult",
            FloatCond::Ule => "ule",
            FloatCond::Une => "une",
            FloatCond::True => "true",
        }
    }

    pub fn from_name(name: &str) -> Option<FloatCond> {
        FloatCond::ALL.into_iter().find(|it| it.name() == name)
    }
}

/// What an `atomic_rmw` does, as its first operand: Rust's `atomic_xchg` and `atomic_xadd`
/// to `atomic_umin`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum AtomicRmw {
    Xchg,
    Add,
    Sub,
    And,
    Nand,
    Or,
    Xor,
    Max,
    Min,
    Umax,
    Umin,
}

impl AtomicRmw {
    pub(crate) const fn to_word(self) -> u32 {
        match self {
            Self::Xchg => 0,
            Self::Add => 1,
            Self::Sub => 2,
            Self::And => 3,
            Self::Nand => 4,
            Self::Or => 5,
            Self::Xor => 6,
            Self::Max => 7,
            Self::Min => 8,
            Self::Umax => 9,
            Self::Umin => 10,
        }
    }

    pub const ALL: [AtomicRmw; 11] = [
        AtomicRmw::Xchg,
        AtomicRmw::Add,
        AtomicRmw::Sub,
        AtomicRmw::And,
        AtomicRmw::Nand,
        AtomicRmw::Or,
        AtomicRmw::Xor,
        AtomicRmw::Max,
        AtomicRmw::Min,
        AtomicRmw::Umax,
        AtomicRmw::Umin,
    ];

    pub const fn from_word(word: u32) -> Option<AtomicRmw> {
        match word {
            0 => Some(AtomicRmw::Xchg),
            1 => Some(AtomicRmw::Add),
            2 => Some(AtomicRmw::Sub),
            3 => Some(AtomicRmw::And),
            4 => Some(AtomicRmw::Nand),
            5 => Some(AtomicRmw::Or),
            6 => Some(AtomicRmw::Xor),
            7 => Some(AtomicRmw::Max),
            8 => Some(AtomicRmw::Min),
            9 => Some(AtomicRmw::Umax),
            10 => Some(AtomicRmw::Umin),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            AtomicRmw::Xchg => "xchg",
            AtomicRmw::Add => "add",
            AtomicRmw::Sub => "sub",
            AtomicRmw::And => "and",
            AtomicRmw::Nand => "nand",
            AtomicRmw::Or => "or",
            AtomicRmw::Xor => "xor",
            AtomicRmw::Max => "max",
            AtomicRmw::Min => "min",
            AtomicRmw::Umax => "umax",
            AtomicRmw::Umin => "umin",
        }
    }

    pub fn from_name(name: &str) -> Option<AtomicRmw> {
        AtomicRmw::ALL.into_iter().find(|it| it.name() == name)
    }
}

/// Which bits an operation's flags may have, and what they mean.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FlagClass {
    /// No flags.
    None,
    /// `add`, `sub`, `mul`: `nsw`, `nuw`.
    Wrap,
    /// `neg`: `nsw`.
    Neg,
    /// `udiv`, `sdiv`: `exact`, `nonzero`, and `nsw` on `sdiv`.
    Div,
    /// `urem`, `srem`: `nonzero`, and `nsw` on `srem`.
    Rem,
    /// `or`: `disjoint`.
    Or,
    /// `shl`: `nsw`, `nuw`, `in_range`.
    Shl,
    /// `lshr`, `ashr`: `exact`, `in_range`.
    Shr,
    /// `clz`, `ctz`: `nonzero`.
    Count,
    /// `fptoui`, `fptosi`: `in_range`.
    Cvt,
    /// Float arithmetic: the fast-math flags.
    Float,
    /// `ptr_add`: `inbounds`, `nuw`.
    PtrAdd,
    /// `load`, `store`: `volatile`, `inbounds`, `nontemporal`.
    Mem,
    /// `memcpy`, `memmove`, `memset`: `volatile`.
    Bulk,
    /// `atomic_load`, `atomic_store`, `atomic_rmw`: an ordering, `volatile`.
    Atomic,
    /// `cmpxchg`: the orderings on success and failure, `weak`, `volatile`.
    Cmpxchg,
    /// `fence`: an ordering, `single_thread`.
    Fence,
    /// `br`: `expect_true`, `expect_false`, `unpredictable`.
    Br,
    /// `select`: `unpredictable`.
    Select,
    /// Calls: `cold`.
    Call,
}

/// A named flag bit of a class: its bit, its text name and its kind.
pub type Named = (Flags, &'static str, FlagKind);

const P: FlagKind = FlagKind::Promise;
const M: FlagKind = FlagKind::Meaning;
const H: FlagKind = FlagKind::Hint;

impl FlagClass {
    pub(crate) const fn schema_code(self) -> u64 {
        match self {
            Self::None => 0,
            Self::Wrap => 1,
            Self::Neg => 2,
            Self::Div => 3,
            Self::Rem => 4,
            Self::Or => 5,
            Self::Shl => 6,
            Self::Shr => 7,
            Self::Count => 8,
            Self::Cvt => 9,
            Self::Float => 10,
            Self::PtrAdd => 11,
            Self::Mem => 12,
            Self::Bulk => 13,
            Self::Atomic => 14,
            Self::Cmpxchg => 15,
            Self::Fence => 16,
            Self::Br => 17,
            Self::Select => 18,
            Self::Call => 19,
        }
    }

    /// The single bits of the class, in the order the text form writes them. The ordering
    /// fields of `Atomic`, `Cmpxchg` and `Fence` are not among them ([`FlagClass::orderings`]).
    pub const fn named(self) -> &'static [Named] {
        match self {
            FlagClass::None => &[],
            FlagClass::Wrap => &[(Flags::NSW, "nsw", P), (Flags::NUW, "nuw", P)],
            FlagClass::Neg => &[(Flags::NSW, "nsw", P)],
            FlagClass::Div => &[
                (Flags::NSW, "nsw", P),
                (Flags::EXACT, "exact", P),
                (Flags::NONZERO, "nonzero", P),
            ],
            FlagClass::Rem => &[(Flags::NSW, "nsw", P), (Flags::NONZERO, "nonzero", P)],
            FlagClass::Or => &[(Flags::DISJOINT, "disjoint", P)],
            FlagClass::Shl => &[
                (Flags::NSW, "nsw", P),
                (Flags::NUW, "nuw", P),
                (Flags::IN_RANGE, "in_range", P),
            ],
            FlagClass::Shr => &[(Flags::EXACT, "exact", P), (Flags::IN_RANGE, "in_range", P)],
            FlagClass::Count => &[(Flags::NONZERO, "nonzero", P)],
            FlagClass::Cvt => &[(Flags::IN_RANGE, "in_range", P)],
            FlagClass::Float => &[
                (Flags::NNAN, "nnan", P),
                (Flags::NINF, "ninf", P),
                (Flags::NSZ, "nsz", P),
                (Flags::ARCP, "arcp", P),
                (Flags::CONTRACT, "contract", P),
                (Flags::AFN, "afn", P),
                (Flags::REASSOC, "reassoc", P),
            ],
            FlagClass::PtrAdd => &[(Flags::INBOUNDS, "inbounds", P), (Flags::NUW, "nuw", P)],
            FlagClass::Mem => &[
                (Flags::VOLATILE, "volatile", M),
                (Flags::INBOUNDS, "inbounds", P),
                (Flags::NONTEMPORAL, "nontemporal", H),
            ],
            FlagClass::Bulk => &[(Flags::VOLATILE, "volatile", M)],
            FlagClass::Atomic => &[(Flags::VOLATILE, "volatile", M)],
            FlagClass::Cmpxchg => &[(Flags::WEAK, "weak", M), (Flags::VOLATILE, "volatile", M)],
            FlagClass::Fence => &[(Flags::SINGLE_THREAD, "single_thread", M)],
            FlagClass::Br => &[
                (Flags::EXPECT_TRUE, "expect_true", H),
                (Flags::EXPECT_FALSE, "expect_false", H),
                (Flags::UNPREDICTABLE, "unpredictable", H),
            ],
            FlagClass::Select => &[(Flags::UNPREDICTABLE, "unpredictable", H)],
            FlagClass::Call => &[(Flags::COLD, "cold", H), (Flags::PURE, "pure", P)],
        }
    }

    /// How many ordering fields lead the class's flags: 1 for `Atomic` and `Fence` (bits
    /// 0..3), 2 for `Cmpxchg` (success in 0..3, failure in 3..6).
    pub const fn orderings(self) -> u8 {
        match self {
            FlagClass::Atomic | FlagClass::Fence => 1,
            FlagClass::Cmpxchg => 2,
            FlagClass::None
            | FlagClass::Wrap
            | FlagClass::Neg
            | FlagClass::Div
            | FlagClass::Rem
            | FlagClass::Or
            | FlagClass::Shl
            | FlagClass::Shr
            | FlagClass::Count
            | FlagClass::Cvt
            | FlagClass::Float
            | FlagClass::PtrAdd
            | FlagClass::Mem
            | FlagClass::Bulk
            | FlagClass::Select
            | FlagClass::Br
            | FlagClass::Call => 0,
        }
    }

    /// The bits the ordering fields take.
    const fn ordering_mask(self) -> u8 {
        match self.orderings() {
            0 => 0,
            1 => 0x7,
            _ => 0x3f,
        }
    }

    /// Every bit the class allows.
    pub const fn allowed(self) -> Flags {
        Flags(self.mask_of(None) | self.ordering_mask())
    }

    /// The bits of one kind; the ordering fields are meanings.
    pub const fn of_kind(self, kind: FlagKind) -> Flags {
        let orderings = match kind {
            FlagKind::Meaning => self.ordering_mask(),
            FlagKind::Promise | FlagKind::Hint => 0,
        };
        Flags(self.mask_of(Some(kind)) | orderings)
    }

    const fn mask_of(self, kind: Option<FlagKind>) -> u8 {
        let mut named = self.named();
        let mut mask = 0;
        while let [(bit, _, flag_kind), rest @ ..] = named {
            let wanted = match kind {
                None => true,
                Some(FlagKind::Promise) => matches!(*flag_kind, FlagKind::Promise),
                Some(FlagKind::Meaning) => matches!(*flag_kind, FlagKind::Meaning),
                Some(FlagKind::Hint) => matches!(*flag_kind, FlagKind::Hint),
            };
            if wanted {
                mask |= bit.0;
            }
            named = rest;
        }
        mask
    }

    /// `flags` with every promise and hint dropped: what the baseline tier and stencils keep,
    /// and what a fact-masking bisect gives LLVM.
    pub const fn meanings_only(self, flags: Flags) -> Flags {
        Flags(flags.0 & self.of_kind(FlagKind::Meaning).0)
    }

    /// Why `flags` are not flags of this class, `None` when they are.
    pub const fn check(self, flags: Flags) -> Option<&'static str> {
        if flags.0 & !self.allowed().0 != 0 {
            return Some("a flag bit its operation's class does not have");
        }
        match self.orderings() {
            0 => {}
            1 => {
                if flags.ordering().is_none() {
                    return Some("an ordering that is none of the five");
                }
            }
            _ => {
                let (Some(_), Some(failure)) = (flags.ordering(), flags.failure()) else {
                    return Some("an ordering that is none of the five");
                };
                if matches!(failure, Ordering::Release | Ordering::AcqRel) {
                    return Some("a cmpxchg whose failure ordering releases");
                }
            }
        }
        let both = Flags(Flags::EXPECT_TRUE.0 | Flags::EXPECT_FALSE.0);
        if matches!(self, FlagClass::Br) && flags.contains(both) {
            return Some("a branch expected both ways");
        }
        None
    }
}

/// The flags of an operation of class `class`, as the text form writes them after its name:
/// `.acquire`, `.nsw.nuw`, `.seq_cst.relaxed.weak`.
pub struct Shown {
    pub class: FlagClass,
    pub flags: Flags,
}

impl fmt::Display for Shown {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Shown { class, flags } = *self;
        if class.orderings() >= 1 {
            let ordering = flags.ordering().map_or("?", Ordering::name);
            write!(f, ".{ordering}")?;
        }
        if class.orderings() >= 2 {
            let ordering = flags.failure().map_or("?", Ordering::name);
            write!(f, ".{ordering}")?;
        }
        for &(bit, name, _) in class.named() {
            if flags.contains(bit) {
                write!(f, ".{name}")?;
            }
        }
        Ok(())
    }
}

/// The flags of class `class` the text form's dot-separated `names` say (each after the
/// operation's name): `Err` with the first name the class has not, or a missing ordering.
pub fn parse<'a>(class: FlagClass, names: &[&'a str]) -> Result<Flags, &'a str> {
    let mut flags = Flags::NONE;
    let mut rest = names;
    for field in 0..class.orderings() {
        let Some((&name, tail)) = rest.split_first() else { return Err("") };
        let ordering = Ordering::from_name(name).ok_or(name)?;
        flags = match field {
            0 => flags.with_ordering(ordering),
            _ => flags.with_failure(ordering),
        };
        rest = tail;
    }
    for &name in rest {
        let &(bit, _, _) = class.named().iter().find(|it| it.1 == name).ok_or(name)?;
        flags = flags | bit;
    }
    Ok(flags)
}

#[cfg(test)]
mod tests {
    use super::{BulkAccess, FlagClass, FlagKind, Flags, Ordering};

    #[test]
    fn only_plain_bulk_access_provides_a_proof() {
        assert!(matches!(Flags::NONE.bulk_access(), BulkAccess::Plain(_)));
        assert_eq!(Flags::VOLATILE.bulk_access(), BulkAccess::Volatile);
    }

    #[test]
    fn kinds_split_every_allowed_bit() {
        let classes = [
            FlagClass::None,
            FlagClass::Wrap,
            FlagClass::Neg,
            FlagClass::Div,
            FlagClass::Rem,
            FlagClass::Or,
            FlagClass::Shl,
            FlagClass::Shr,
            FlagClass::Count,
            FlagClass::Cvt,
            FlagClass::Float,
            FlagClass::PtrAdd,
            FlagClass::Mem,
            FlagClass::Bulk,
            FlagClass::Atomic,
            FlagClass::Cmpxchg,
            FlagClass::Fence,
            FlagClass::Br,
            FlagClass::Select,
            FlagClass::Call,
        ];
        for class in classes {
            let [p, m, h] =
                [FlagKind::Promise, FlagKind::Meaning, FlagKind::Hint].map(|it| class.of_kind(it).0);
            assert_eq!(p & m, 0, "{class:?}");
            assert_eq!(p & h, 0, "{class:?}");
            assert_eq!(m & h, 0, "{class:?}");
            assert_eq!(p | m | h, class.allowed().0, "{class:?}");
        }
    }

    #[test]
    fn orderings_only_strengthen() {
        assert!(Ordering::SeqCst.at_least(Ordering::Relaxed));
        assert!(Ordering::AcqRel.at_least(Ordering::Acquire));
        assert!(!Ordering::Acquire.at_least(Ordering::Release));
        assert!(!Ordering::Relaxed.at_least(Ordering::Acquire));
        let flags = Flags::NONE.with_ordering(Ordering::Acquire).with_failure(Ordering::Relaxed);
        assert_eq!(flags.ordering(), Some(Ordering::Acquire));
        assert_eq!(flags.failure(), Some(Ordering::Relaxed));
        assert!(FlagClass::Cmpxchg.check(flags.with_failure(Ordering::Release)).is_some());
    }
}
