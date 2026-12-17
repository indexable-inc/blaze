//! The forms the lowering writes, as rows: every node of every column is one [`Node`], six
//! `u32`s and two `u16`s, and each typed form ([`Expr`], [`Pat`], [`TypeRef`], ...) is encoded
//! into one and decoded from one. A view decodes a row only when it is asked for it.
//!
//! Body indices, operators and syntactic primitive types live here, below type checking.

use blaze_surface::Range;

use crate::body::asm::AsmRule;
pub use crate::body::view::BodyRange;
use crate::body::view::Lens;

/// An identifier by the stable hash of its text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Name(pub u64);

impl Name {
    pub const fn of(text: &str) -> Name {
        Self::of_bytes(text.as_bytes())
    }

    /// A positional field's name, written as a decimal index.
    pub const fn of_index(mut index: u32) -> Name {
        let mut bytes = [0; 10];
        let mut slots: &mut [u8] = &mut bytes;
        while let Some((slot, rest)) = slots.split_last_mut() {
            let [digit, ..] = (index % 10).to_le_bytes();
            *slot = b'0' + digit;
            index /= 10;
            if index == 0 {
                break;
            }
            slots = rest;
        }
        // Padding is NUL, distinct from the ASCII digit zero.
        let mut digits: &[u8] = &bytes;
        while let Some((&0, rest)) = digits.split_first() {
            digits = rest;
        }
        Self::of_bytes(digits)
    }

    const fn of_bytes(bytes: &[u8]) -> Name {
        Name(blaze_hash::Fnv1a64::new().str("name").byte(0xff).bytes(bytes).get())
    }
}

/// Widen a column index in const contexts, where TryFrom is unavailable.
#[inline]
pub(super) const fn u32_to_usize(value: u32) -> usize {
    #[cfg(target_pointer_width = "64")]
    {
        let [a, b, c, d] = value.to_le_bytes();
        usize::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    }
    #[cfg(target_pointer_width = "32")]
    {
        usize::from_le_bytes(value.to_le_bytes())
    }
    #[cfg(target_pointer_width = "16")]
    {
        let [a, b, _, _] = value.to_le_bytes();
        usize::from_le_bytes([a, b])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(pub u32);

impl ExprId {
    pub const fn ix(self) -> usize {
        u32_to_usize(self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PatId(pub u32);

impl PatId {
    pub const fn ix(self) -> usize {
        u32_to_usize(self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StmtId(pub u32);

impl StmtId {
    pub const fn ix(self) -> usize {
        u32_to_usize(self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PathIdx(pub u32);

impl PathIdx {
    pub const fn ix(self) -> usize {
        u32_to_usize(self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScopeId(pub u32);

impl ScopeId {
    pub const fn ix(self) -> usize {
        u32_to_usize(self.0)
    }
}

/// A range of a side column: `start..start + len`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct List {
    pub start: u32,
    pub len: u32,
}

impl List {
    /// The empty list.
    pub const EMPTY: List = List { start: 0, len: 0 };

    /// The range as `usize`s.
    pub const fn range(self) -> core::ops::Range<usize> {
        let start = u32_to_usize(self.start);
        start..start.saturating_add(u32_to_usize(self.len))
    }
}

/// `mut` or not.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Mutbl {
    Not,
    Mut,
}

/// Signed integer types (`i8`..`i128`, `isize`, and arbitrary bit-widths `i1`..`i127`
/// excluding the standard widths `8, 16, 32, 64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntTy {
    Isize,
    I8,
    I16,
    I32,
    I64,
    I128,
    /// Arbitrary bit-width signed integer `i<N>` (`1..=127`, excluding `8, 16, 32, 64`).
    Bits(core::num::NonZeroU8),
}

impl IntTy {
    /// Whether `bits` is a valid non-standard arbitrary integer width (`1..=127`, not `8|16|32|64`).
    #[inline]
    pub const fn is_arbitrary_width(bits: u8) -> bool {
        bits >= 1 && bits <= 127 && !matches!(bits, 8 | 16 | 32 | 64)
    }

    /// Constructs an arbitrary-width signed integer `i<bits>`, or `None` for invalid/standard widths.
    #[inline]
    pub const fn bits(bits: u8) -> Option<Self> {
        if Self::is_arbitrary_width(bits) {
            match core::num::NonZeroU8::new(bits) {
                Some(w) => Some(Self::Bits(w)),
                None => None,
            }
        } else {
            None
        }
    }

    /// Constructs the canonical signed integer of exact width `bits` (`1..=128`).
    #[inline]
    pub const fn of_width(bits: u8) -> Option<Self> {
        match bits {
            8 => Some(Self::I8),
            16 => Some(Self::I16),
            32 => Some(Self::I32),
            64 => Some(Self::I64),
            128 => Some(Self::I128),
            _ => Self::bits(bits),
        }
    }

    /// Whether this is a non-standard arbitrary-width signed integer.
    #[inline]
    pub const fn is_arbitrary(self) -> bool {
        matches!(self, Self::Bits(_))
    }

    /// Exact logical bit width (`ptr_bits` for `isize`).
    #[inline]
    pub const fn bit_width(self, ptr_bits: u8) -> u8 {
        match self {
            Self::Isize => ptr_bits,
            Self::I8 => 8,
            Self::I16 => 16,
            Self::I32 => 32,
            Self::I64 => 64,
            Self::I128 => 128,
            Self::Bits(w) => w.get(),
        }
    }

    /// Smallest power-of-two machine container width in bits (`8, 16, 32, 64, 128`).
    #[inline]
    pub const fn storage_bits(self, ptr_bits: u8) -> u8 {
        match self.bit_width(ptr_bits) {
            1..=8 => 8,
            9..=16 => 16,
            17..=32 => 32,
            33..=64 => 64,
            _ => 128,
        }
    }

    /// Standalone ABI storage size in bytes (`1, 2, 4, 8, 16`).
    #[inline]
    pub const fn storage_bytes(self, ptr_bits: u8) -> u8 {
        self.storage_bits(ptr_bits) / 8
    }

    /// Canonical 1-byte code: `0..=5` for standard variants (`Isize..=I128`), `128 + bits` for `Bits`.
    #[inline]
    pub const fn code_u8(self) -> u8 {
        match self {
            Self::Isize => 0,
            Self::I8 => 1,
            Self::I16 => 2,
            Self::I32 => 3,
            Self::I64 => 4,
            Self::I128 => 5,
            // Use the reserved invalid code for noncanonical public Bits values.
            Self::Bits(w) => {
                if Self::is_arbitrary_width(w.get()) { 128 | w.get() } else { 128 }
            }
        }
    }

    /// Canonical `u32` code (matching [`Self::code_u8`]).
    #[inline]
    pub const fn code(self) -> u32 {
        u32::from_le_bytes([self.code_u8(), 0, 0, 0])
    }

    /// Decodes a code produced by [`Self::code`] or [`Self::code_u8`].
    #[inline]
    pub const fn of_code(code: u32) -> Option<Self> {
        match code {
            0 => Some(Self::Isize),
            1 => Some(Self::I8),
            2 => Some(Self::I16),
            3 => Some(Self::I32),
            4 => Some(Self::I64),
            5 => Some(Self::I128),
            129..=255 => {
                let [byte, ..] = code.to_le_bytes();
                Self::bits(byte & 0x7f)
            }
            _ => None,
        }
    }

    /// Maximum representable signed value (`2^(bits - 1) - 1`) as `u128`.
    #[inline]
    pub const fn max_value_u128(self, ptr_bits: u8) -> u128 {
        let w = self.bit_width(ptr_bits);
        if w == 0 {
            0
        } else if w >= 128 {
            u128::MAX >> 1
        } else {
            (1u128 << (w - 1)) - 1
        }
    }
}

/// Unsigned integer types (`u8`..`u128`, `usize`, and arbitrary bit-widths `u1`..`u127`
/// excluding the standard widths `8, 16, 32, 64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UintTy {
    Usize,
    U8,
    U16,
    U32,
    U64,
    U128,
    /// Arbitrary bit-width unsigned integer `u<N>` (`1..=127`, excluding `8, 16, 32, 64`).
    Bits(core::num::NonZeroU8),
}

impl UintTy {
    /// Whether `bits` is a valid non-standard arbitrary integer width (`1..=127`, not `8|16|32|64`).
    #[inline]
    pub const fn is_arbitrary_width(bits: u8) -> bool {
        IntTy::is_arbitrary_width(bits)
    }

    /// Constructs an arbitrary-width unsigned integer `u<bits>`, or `None` for invalid/standard widths.
    #[inline]
    pub const fn bits(bits: u8) -> Option<Self> {
        if Self::is_arbitrary_width(bits) {
            match core::num::NonZeroU8::new(bits) {
                Some(w) => Some(Self::Bits(w)),
                None => None,
            }
        } else {
            None
        }
    }

    /// Constructs the canonical unsigned integer of exact width `bits` (`1..=128`).
    #[inline]
    pub const fn of_width(bits: u8) -> Option<Self> {
        match bits {
            8 => Some(Self::U8),
            16 => Some(Self::U16),
            32 => Some(Self::U32),
            64 => Some(Self::U64),
            128 => Some(Self::U128),
            _ => Self::bits(bits),
        }
    }

    /// Whether this is a non-standard arbitrary-width unsigned integer.
    #[inline]
    pub const fn is_arbitrary(self) -> bool {
        matches!(self, Self::Bits(_))
    }

    /// Exact logical bit width (`ptr_bits` for `usize`).
    #[inline]
    pub const fn bit_width(self, ptr_bits: u8) -> u8 {
        match self {
            Self::Usize => ptr_bits,
            Self::U8 => 8,
            Self::U16 => 16,
            Self::U32 => 32,
            Self::U64 => 64,
            Self::U128 => 128,
            Self::Bits(w) => w.get(),
        }
    }

    /// Smallest power-of-two machine container width in bits (`8, 16, 32, 64, 128`).
    #[inline]
    pub const fn storage_bits(self, ptr_bits: u8) -> u8 {
        match self.bit_width(ptr_bits) {
            1..=8 => 8,
            9..=16 => 16,
            17..=32 => 32,
            33..=64 => 64,
            _ => 128,
        }
    }

    /// Standalone ABI storage size in bytes (`1, 2, 4, 8, 16`).
    #[inline]
    pub const fn storage_bytes(self, ptr_bits: u8) -> u8 {
        self.storage_bits(ptr_bits) / 8
    }

    /// Canonical 1-byte code: `0..=5` for standard variants (`Usize..=U128`), `128 + bits` for `Bits`.
    #[inline]
    pub const fn code_u8(self) -> u8 {
        match self {
            Self::Usize => 0,
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 3,
            Self::U64 => 4,
            Self::U128 => 5,
            Self::Bits(w) => IntTy::Bits(w).code_u8(),
        }
    }

    /// Canonical `u32` code (matching [`Self::code_u8`]).
    #[inline]
    pub const fn code(self) -> u32 {
        u32::from_le_bytes([self.code_u8(), 0, 0, 0])
    }

    /// Decodes a code produced by [`Self::code`] or [`Self::code_u8`].
    #[inline]
    pub const fn of_code(code: u32) -> Option<Self> {
        match code {
            0 => Some(Self::Usize),
            1 => Some(Self::U8),
            2 => Some(Self::U16),
            3 => Some(Self::U32),
            4 => Some(Self::U64),
            5 => Some(Self::U128),
            129..=255 => {
                let [byte, ..] = code.to_le_bytes();
                Self::bits(byte & 0x7f)
            }
            _ => None,
        }
    }

    /// Maximum representable unsigned value (`2^bits - 1`) as `u128`.
    #[inline]
    pub const fn max_value_u128(self, ptr_bits: u8) -> u128 {
        let w = self.bit_width(ptr_bits);
        if w >= 128 {
            u128::MAX
        } else {
            (1u128 << w) - 1
        }
    }
}

/// Float types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatTy {
    F16,
    F32,
    F64,
    F128,
}

/// An integer literal's suffix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntSuffix {
    Int(IntTy),
    Uint(UintTy),
}

/// A binary operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

/// A unary operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    Deref,
}

/// A binding's annotation as written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BindAnn {
    /// `ref` or `ref mut`.
    pub by_ref: Option<Mutbl>,
    /// `mut`.
    pub mutable: bool,
}

/// Cost mark on a loop expression (`#[blaze::cost(..)]`), controlling how the loop compounds
/// enclosing time and space loop depths (rules/cost.rs).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum LoopCost {
    /// Unmarked loop: compounds both time and space depth (`time + 1`, `space + 1`).
    Normal = 0,
    /// `#[blaze::cost(bounded)]` (or `bounded = ".."`): constant trip count (`+0` time, `+0` space).
    Bounded = 1,
    /// `#[blaze::cost(amortized)]` (or `amortized = ".."`): amortized across enclosing loop (`max(1)` time and space).
    Amortized = 2,
    /// `#[blaze::cost(reset)]` (or `reset = ".."`): scratch/frame reset per iteration (`time + 1`, `space + 0`).
    Reset = 3,
    /// Malformed or duplicate `#[blaze::cost(..)]` on a loop (Rule 3: never silently ignored).
    Invalid = 4,
}

/// No row: an absent optional child.
pub const NONE: u32 = u32::MAX;

/// One row of a column: a tag naming the form, sixteen bits of flags, six `u32` fields.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Node {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
    pub e: u32,
    pub f: u32,
    pub tag: u16,
    pub flags: u16,
}

impl Node {
    /// A row of `tag` with every field [`NONE`] and no flags.
    pub const fn of(tag: u16) -> Node {
        Node { a: NONE, b: NONE, c: NONE, d: NONE, e: NONE, f: NONE, tag, flags: 0 }
    }

    const fn with(mut self, flags: u16) -> Node {
        self.flags = flags;
        self
    }
}

/// A type written in the source, an index into the `types` column.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId(pub u32);

/// A name written in the source, an index into the `names` column (its hash) and
/// `name_ranges` (where it is written).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NameIdx(pub u32);

/// An anonymous constant (an array length, a const argument, a discriminant, a field's or a
/// const parameter's default), an index into the `consts` column of item-relative ranges: each
/// is its own body, lowered by [`crate::body::lower_anon_const`] from its range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConstIdx(pub u32);

/// A row of the `rows` column: arms, fields, arguments, bounds, parameters and the other list
/// elements, by the list that holds them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RowIdx(pub u32);

/// Why a row is no form of the column it is in: a record of another lowering, or bytes that
/// were never one. Named by the column and the row's tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadRow {
    pub column: &'static str,
    pub tag: u16,
}

pub(crate) const fn opt(v: Option<u32>) -> u32 {
    match v {
        Some(v) => v,
        None => NONE,
    }
}

pub(crate) const fn unopt(v: u32) -> Option<u32> {
    match v {
        NONE => None,
        v => Some(v),
    }
}

fn bad(column: &'static str, tag: u16) -> BadRow {
    BadRow { column, tag }
}

fn list(start: u32, len: u32) -> List {
    List { start, len }
}

fn opt_expr(v: u32) -> Option<ExprId> {
    unopt(v).map(ExprId)
}

fn mutbl(bit: bool) -> Mutbl {
    if bit { Mutbl::Mut } else { Mutbl::Not }
}

fn mut_bit(m: Mutbl) -> u16 {
    match m {
        Mutbl::Not => 0,
        Mutbl::Mut => 1,
    }
}

// ---------------------------------------------------------------------------------------------
// Literals

/// A literal: blaze-typeck's literal form and the two it lacks, `b'x'` and `c"..."`.
/// The value itself is the literal's text, at the node's range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lit {
    Bool(bool),
    Char,
    /// `b'x'`: a `u8`.
    Byte,
    Str,
    /// A byte string of `len` bytes, escapes counted as the bytes they make.
    ByteStr(u64),
    /// `c"..."`: a `&'static CStr`.
    CStr,
    Int(Option<IntSuffix>),
    Float(Option<FloatTy>),
}

fn int_code(s: Option<IntSuffix>) -> u32 {
    match s {
        None => 0,
        Some(IntSuffix::Int(t)) => {
            if t.is_arbitrary() { t.code() } else { 1 + t.code() }
        }
        Some(IntSuffix::Uint(t)) => {
            if t.is_arbitrary() { 128 + t.code() } else { 7 + t.code() }
        }
    }
}

fn int_of(code: u32) -> Option<Option<IntSuffix>> {
    match code {
        0 => Some(None),
        1..=6 => Some(Some(IntSuffix::Int(IntTy::of_code(code - 1)?))),
        7..=12 => Some(Some(IntSuffix::Uint(UintTy::of_code(code - 7)?))),
        129..=255 => Some(Some(IntSuffix::Int(IntTy::of_code(code)?))),
        257..=383 => Some(Some(IntSuffix::Uint(UintTy::of_code(code - 128)?))),
        _ => None,
    }
}

fn float_code(s: Option<FloatTy>) -> u32 {
    match s {
        None => 0,
        Some(FloatTy::F16) => 1,
        Some(FloatTy::F32) => 2,
        Some(FloatTy::F64) => 3,
        Some(FloatTy::F128) => 4,
    }
}

fn float_of(code: u32) -> Option<Option<FloatTy>> {
    match code {
        0 => Some(None),
        1 => Some(Some(FloatTy::F16)),
        2 => Some(Some(FloatTy::F32)),
        3 => Some(Some(FloatTy::F64)),
        4 => Some(Some(FloatTy::F128)),
        _ => None,
    }
}

/// Store both halves of a wide value in adjacent node fields.
fn words(value: u64) -> (u32, u32) {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    (u32::from_le_bytes([a, b, c, d]), u32::from_le_bytes([e, f, g, h]))
}

impl Lit {
    /// The literal in `flags`' low byte and two fields.
    pub(crate) fn encode(self) -> (u16, u32, u32) {
        match self {
            Lit::Bool(b) => (0, u32::from(b), 0),
            Lit::Char => (1, 0, 0),
            Lit::Byte => (2, 0, 0),
            Lit::Str => (3, 0, 0),
            Lit::ByteStr(len) => {
                let (lo, hi) = words(len);
                (4, lo, hi)
            }
            Lit::CStr => (5, 0, 0),
            Lit::Int(s) => (6, int_code(s), 0),
            Lit::Float(s) => (7, float_code(s), 0),
        }
    }

    pub(crate) fn decode(kind: u16, a: u32, b: u32) -> Option<Lit> {
        Some(match kind & 0xff {
            0 => Lit::Bool(a != 0),
            1 => Lit::Char,
            2 => Lit::Byte,
            3 => Lit::Str,
            4 => Lit::ByteStr(u64::from(a) | (u64::from(b) << 32)),
            5 => Lit::CStr,
            6 => Lit::Int(int_of(a)?),
            7 => Lit::Float(float_of(a)?),
            _ => return None,
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Lang items

/// A lang item a desugaring names, by the text of its `#[lang = ".."]` in `core`
/// ([`LangItem::name`]): what blaze-surface's `LangItems` record files it under. The body
/// record holds the set its paths name ([`LangItem::bit`]); the resolution step reads each.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum LangItem {
    /// `IntoIterator::into_iter`, by `for`.
    IntoIterIntoIter = 1,
    /// `Iterator::next`, by `for`.
    IteratorNext,
    /// `Option::Some`, by `for`.
    OptionSome,
    /// `Option::None`, by `for`.
    OptionNone,
    /// `Try::branch`, by `?`.
    TryTraitBranch,
    /// `FromResidual::from_residual`, by `?`.
    TryTraitFromResidual,
    /// `ControlFlow::Continue`, by `?`.
    ControlFlowContinue,
    /// `ControlFlow::Break`, by `?`.
    ControlFlowBreak,
    /// `Range`, by `a..b`.
    Range,
    /// `RangeFrom`, by `a..`.
    RangeFrom,
    /// `RangeTo`, by `..b`.
    RangeTo,
    /// `RangeFull`, by `..`.
    RangeFull,
    /// `RangeInclusive::new`, by `a..=b`.
    RangeInclusiveNew,
    /// `RangeToInclusive`, by `..=b`.
    RangeToInclusive,
    /// `Try::from_output`, by a `try` block's tail. Last, so the earlier codes stay.
    TryTraitFromOutput,
}

impl LangItem {
    pub const ALL: [LangItem; 15] = [
        LangItem::IntoIterIntoIter,
        LangItem::IteratorNext,
        LangItem::OptionSome,
        LangItem::OptionNone,
        LangItem::TryTraitBranch,
        LangItem::TryTraitFromResidual,
        LangItem::ControlFlowContinue,
        LangItem::ControlFlowBreak,
        LangItem::Range,
        LangItem::RangeFrom,
        LangItem::RangeTo,
        LangItem::RangeFull,
        LangItem::RangeInclusiveNew,
        LangItem::RangeToInclusive,
        LangItem::TryTraitFromOutput,
    ];

    /// The text of its `#[lang = ".."]` in `core`, rustc's `rustc_hir::LangItem` symbol.
    pub const fn name(self) -> &'static str {
        match self {
            LangItem::IntoIterIntoIter => "into_iter",
            LangItem::IteratorNext => "next",
            LangItem::OptionSome => "Some",
            LangItem::OptionNone => "None",
            LangItem::TryTraitBranch => "branch",
            LangItem::TryTraitFromResidual => "from_residual",
            LangItem::ControlFlowContinue => "Continue",
            LangItem::ControlFlowBreak => "Break",
            LangItem::Range => "Range",
            LangItem::RangeFrom => "RangeFrom",
            LangItem::RangeTo => "RangeTo",
            LangItem::RangeFull => "RangeFull",
            LangItem::RangeInclusiveNew => "range_inclusive_new",
            LangItem::RangeToInclusive => "RangeToInclusive",
            LangItem::TryTraitFromOutput => "from_output",
        }
    }

    const fn code(self) -> u16 {
        match self {
            Self::IntoIterIntoIter => 1,
            Self::IteratorNext => 2,
            Self::OptionSome => 3,
            Self::OptionNone => 4,
            Self::TryTraitBranch => 5,
            Self::TryTraitFromResidual => 6,
            Self::ControlFlowContinue => 7,
            Self::ControlFlowBreak => 8,
            Self::Range => 9,
            Self::RangeFrom => 10,
            Self::RangeTo => 11,
            Self::RangeFull => 12,
            Self::RangeInclusiveNew => 13,
            Self::RangeToInclusive => 14,
            Self::TryTraitFromOutput => 15,
        }
    }

    /// Its bit in a body's set of lang items read.
    pub const fn bit(self) -> u64 {
        1 << self.code()
    }

    pub(crate) fn of(code: u16) -> Option<LangItem> {
        LangItem::ALL.iter().copied().find(|l| l.code() == code)
    }
}

// ---------------------------------------------------------------------------------------------
// Paths

/// How a segment starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SegKind {
    Ident,
    /// `self`
    SelfMod,
    Super,
    Crate,
    /// `Self`
    SelfTy,
    /// `$crate`
    DollarCrate,
    /// `<T as Trait>`: no name; the type and the trait in the segment's fields.
    Anchor,
}

const SEG_KINDS: [SegKind; 7] = [
    SegKind::Ident,
    SegKind::SelfMod,
    SegKind::Super,
    SegKind::Crate,
    SegKind::SelfTy,
    SegKind::DollarCrate,
    SegKind::Anchor,
];

/// One segment of a path, a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    pub kind: SegKind,
    /// `None` for an anchor.
    pub name: Option<NameIdx>,
    /// Its generic arguments, rows of [`GenericArg`]; for `Fn(A, B) -> C` the inputs.
    pub args: List,
    /// `::<..>` or `<..>` written (an empty list then still means "explicitly none").
    pub has_args: bool,
    /// `Fn(A, B) -> C` sugar.
    pub parenthesized: bool,
    /// `Trait(..)` return type notation.
    pub return_notation: bool,
    /// The anchor's type, or the parenthesized form's output.
    pub ty: Option<TypeId>,
    /// The anchor's trait, a path type.
    pub trait_: Option<TypeId>,
}

// Table order defines the wire tags independently of enum declaration order.
// Reserve u16::MAX for missing entries so decode rejects an incomplete table.
fn wire_tag<T: PartialEq>(table: &[T], value: T) -> u16 {
    match table.iter().position(|entry| *entry == value) {
        Some(index) => u16::try_from(index).unwrap_or(u16::MAX),
        None => u16::MAX,
    }
}

impl Segment {
    pub(crate) fn encode(self) -> Node {
        let kind = wire_tag(&SEG_KINDS, self.kind);
        let flags = kind
            | u16::from(self.has_args) << 4
            | u16::from(self.parenthesized) << 5
            | u16::from(self.return_notation) << 6;
        Node {
            a: opt(self.name.map(|n| n.0)),
            b: self.args.start,
            c: self.args.len,
            d: opt(self.ty.map(|t| t.0)),
            e: opt(self.trait_.map(|t| t.0)),
            f: NONE,
            tag: ROW_SEGMENT,
            flags,
        }
    }

    pub fn decode(n: Node) -> Result<Segment, BadRow> {
        if n.tag != ROW_SEGMENT || n.flags & !0x7f != 0 {
            return Err(bad("segments", n.tag));
        }
        let kind = *SEG_KINDS.get(usize::from(n.flags & 0xf)).ok_or(bad("segments", n.tag))?;
        let segment = Segment {
            kind,
            name: unopt(n.a).map(NameIdx),
            args: list(n.b, n.c),
            has_args: n.flags & (1 << 4) != 0,
            parenthesized: n.flags & (1 << 5) != 0,
            return_notation: n.flags & (1 << 6) != 0,
            ty: unopt(n.d).map(TypeId),
            trait_: unopt(n.e).map(TypeId),
        };
        // Only a parenthesized argument list can carry a callable effect row in f.
        if n.f != NONE && (!segment.has_args || !segment.parenthesized
            || segment.return_notation || kind == SegKind::Anchor || segment.name.is_none())
        {
            return Err(bad("segments", n.tag));
        }
        Ok(segment)
    }
}

/// A path: its segments, or the lang item a desugaring names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathRef {
    /// Rows of [`Segment`]; empty for a lang item's path.
    pub segments: List,
    /// `::a::b`.
    pub absolute: bool,
    /// The block scope of the body it is written in; `None` in a signature.
    pub scope: Option<ScopeId>,
    pub lang: Option<LangItem>,
}

impl PathRef {
    pub(crate) fn encode(self) -> Node {
        let lang = self.lang.map_or(0, LangItem::code);
        Node {
            a: self.segments.start,
            b: self.segments.len,
            c: opt(self.scope.map(|s| s.0)),
            d: NONE,
            e: NONE,
            f: NONE,
            tag: 0,
            flags: lang | u16::from(self.absolute) << 8,
        }
    }

    pub(crate) fn decode(n: Node) -> Result<PathRef, BadRow> {
        let code = n.flags & 0xff;
        let lang = match code {
            0 => None,
            c => Some(LangItem::of(c).ok_or(bad("paths", n.tag))?),
        };
        Ok(PathRef {
            segments: list(n.a, n.b),
            absolute: n.flags & (1 << 8) != 0,
            scope: unopt(n.c).map(ScopeId),
            lang,
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Generic arguments, bounds, generic parameters, where-clauses

/// One generic argument, a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenericArg {
    Type(TypeId),
    Lifetime(NameIdx),
    Const(ConstIdx),
    /// `Item = T`, `Item<'a> = T`.
    AssocType {
        name: NameIdx,
        args: List,
        ty: TypeId,
    },
    /// `N = 3`.
    AssocConst {
        name: NameIdx,
        args: List,
        value: ConstIdx,
    },
    /// `Item: Bound`; `bounds` rows of [`Bound`].
    AssocBound {
        name: NameIdx,
        args: List,
        bounds: List,
    },
}

impl GenericArg {
    pub(crate) fn encode(self) -> Node {
        let mut n = Node::of(ROW_ARG);
        match self {
            GenericArg::Type(t) => n.a = t.0,
            GenericArg::Lifetime(l) => {
                n.flags = 1;
                n.a = l.0;
            }
            GenericArg::Const(c) => {
                n.flags = 2;
                n.a = c.0;
            }
            GenericArg::AssocType { name, args, ty } => {
                n = Node { a: name.0, b: args.start, c: args.len, d: ty.0, ..n.with(3) };
            }
            GenericArg::AssocConst { name, args, value } => {
                n = Node { a: name.0, b: args.start, c: args.len, d: value.0, ..n.with(4) };
            }
            GenericArg::AssocBound { name, args, bounds } => {
                n = Node {
                    a: name.0,
                    b: args.start,
                    c: args.len,
                    d: bounds.start,
                    e: bounds.len,
                    ..n.with(5)
                };
            }
        }
        n
    }

    pub fn decode(n: Node) -> Result<GenericArg, BadRow> {
        if n.tag != ROW_ARG {
            return Err(bad("generic args", n.tag));
        }
        Ok(match n.flags {
            0 => GenericArg::Type(TypeId(n.a)),
            1 => GenericArg::Lifetime(NameIdx(n.a)),
            2 => GenericArg::Const(ConstIdx(n.a)),
            3 => {
                GenericArg::AssocType { name: NameIdx(n.a), args: list(n.b, n.c), ty: TypeId(n.d) }
            }
            4 => GenericArg::AssocConst {
                name: NameIdx(n.a),
                args: list(n.b, n.c),
                value: ConstIdx(n.d),
            },
            5 => GenericArg::AssocBound {
                name: NameIdx(n.a),
                args: list(n.b, n.c),
                bounds: list(n.d, n.e),
            },
            _ => return Err(bad("generic args", n.tag)),
        })
    }
}

/// A trait bound's modifiers, as written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct BoundMods {
    /// `?Sized`
    pub maybe: bool,
    /// `!Trait`
    pub negative: bool,
    /// `const Trait`
    pub konst: bool,
    /// `[const] Trait` / `~const Trait`
    pub maybe_const: bool,
    /// `async Trait`
    pub asyncness: bool,
}

impl BoundMods {
    fn bits(self) -> u16 {
        u16::from(self.maybe)
            | u16::from(self.negative) << 1
            | u16::from(self.konst) << 2
            | u16::from(self.maybe_const) << 3
            | u16::from(self.asyncness) << 4
    }

    fn of(bits: u16) -> BoundMods {
        BoundMods {
            maybe: bits & 1 != 0,
            negative: bits & 2 != 0,
            konst: bits & 4 != 0,
            maybe_const: bits & 8 != 0,
            asyncness: bits & 16 != 0,
        }
    }
}

/// One bound, a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    /// A trait: a path type; `binder` the `for<'a>` lifetimes, rows of [`GenericParam`].
    Trait {
        ty: TypeId,
        binder: List,
        mods: BoundMods,
    },
    Lifetime(NameIdx),
    /// `use<'a, T>`: names in the `ids` column.
    Use(List),
}

impl Bound {
    pub(crate) fn encode(self) -> Node {
        let mut n = Node::of(ROW_BOUND);
        match self {
            Bound::Trait { ty, binder, mods } => {
                n = Node { a: ty.0, b: binder.start, c: binder.len, ..n.with(mods.bits() << 2) };
            }
            Bound::Lifetime(l) => n = Node { a: l.0, ..n.with(1) },
            Bound::Use(l) => n = Node { a: l.start, b: l.len, ..n.with(2) },
        }
        n
    }

    pub fn decode(n: Node) -> Result<Bound, BadRow> {
        if n.tag != ROW_BOUND {
            return Err(bad("bounds", n.tag));
        }
        Ok(match n.flags & 3 {
            0 => Bound::Trait {
                ty: TypeId(n.a),
                binder: list(n.b, n.c),
                mods: BoundMods::of(n.flags >> 2),
            },
            1 => Bound::Lifetime(NameIdx(n.a)),
            2 => Bound::Use(list(n.a, n.b)),
            _ => return Err(bad("bounds", n.tag)),
        })
    }
}

/// Written variance on a type parameter. Bits 8 and 9 extend only the type tag (1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeParamVariance {
    Inferred,
    Covariant,
    Contravariant,
    Invariant,
}

impl TypeParamVariance {
    fn type_tag(self) -> u16 {
        match self {
            Self::Inferred => 1,
            Self::Covariant => 0x101,
            Self::Contravariant => 0x201,
            Self::Invariant => 0x301,
        }
    }

    pub(super) fn from_type_tag(flags: u16) -> Option<Self> {
        [Self::Inferred, Self::Covariant, Self::Contravariant, Self::Invariant]
            .into_iter().find(|variance| variance.type_tag() == flags)
    }
}

/// One generic parameter, a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenericParam {
    /// `'a: 'b + 'c`; `bounds` rows of [`Bound`].
    Lifetime { name: NameIdx, bounds: List },
    /// `#[attr] T: Bound = Default`; `attrs` rows of [`Attr`].
    Type { name: NameIdx, bounds: List, default: Option<TypeId>, attrs: List },
    /// `const N: usize = 3`.
    Const { name: NameIdx, ty: TypeId, default: Option<ConstIdx> },
}

impl GenericParam {
    pub(crate) fn encode(self, variance: TypeParamVariance) -> Node {
        let n = Node::of(ROW_GENERIC_PARAM);
        match self {
            GenericParam::Lifetime { name, bounds } => {
                Node { a: name.0, b: bounds.start, c: bounds.len, ..n }
            }
            GenericParam::Type { name, bounds, default, attrs } => Node {
                a: name.0,
                b: bounds.start,
                c: bounds.len,
                d: opt(default.map(|t| t.0)),
                e: attrs.start,
                f: attrs.len,
                ..n.with(variance.type_tag())
            },
            GenericParam::Const { name, ty, default } => {
                Node { a: name.0, b: ty.0, d: opt(default.map(|c| c.0)), ..n.with(2) }
            }
        }
    }

    pub fn decode(n: Node) -> Result<GenericParam, BadRow> {
        if n.tag != ROW_GENERIC_PARAM || n.a == NONE || n.b == NONE {
            return Err(bad("generic params", n.tag));
        }
        Ok(match n.flags {
            0 if n.c != NONE && n.b.checked_add(n.c).is_some()
                && n.d == NONE && n.e == NONE && n.f == NONE =>
            {
                GenericParam::Lifetime { name: NameIdx(n.a), bounds: list(n.b, n.c) }
            }
            flags if TypeParamVariance::from_type_tag(flags).is_some()
                && n.c != NONE && n.b.checked_add(n.c).is_some()
                && n.e != NONE && n.f != NONE && n.e.checked_add(n.f).is_some() => GenericParam::Type {
                name: NameIdx(n.a),
                bounds: list(n.b, n.c),
                default: unopt(n.d).map(TypeId),
                attrs: list(n.e, n.f),
            },
            2 if n.c == NONE && n.e == NONE && n.f == NONE => GenericParam::Const {
                name: NameIdx(n.a),
                ty: TypeId(n.b),
                default: unopt(n.d).map(ConstIdx),
            },
            _ => return Err(bad("generic params", n.tag)),
        })
    }
}

/// One where-clause predicate, a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WherePred {
    /// `for<'a> T: Bound`.
    Type { binder: List, ty: TypeId, bounds: List },
    /// `'a: 'b`.
    Lifetime { name: NameIdx, bounds: List },
    /// `where const { COND }` (blaze's `#![feature(blaze_comptime)]`, ownership.md): the
    /// condition, an anonymous constant of type `bool` over the item's generics (its range
    /// covers the `const` block); the item applies only where it evaluates to `true`.
    Const { cond: ConstIdx },
    /// `where for<F in fields(T)> F: Bound`: field-quantified bound asserting `bounds` on
    /// `subject` for every field type `param` of `container`.
    ForFields { param: NameIdx, container: TypeId, subject: TypeId, bounds: List },
}

impl WherePred {
    pub(crate) fn encode(self) -> Node {
        let n = Node::of(ROW_WHERE);
        match self {
            WherePred::Type { binder, ty, bounds } => Node {
                a: binder.start,
                b: binder.len,
                c: ty.0,
                d: bounds.start,
                e: bounds.len,
                ..n
            },
            WherePred::Lifetime { name, bounds } => {
                Node { a: name.0, d: bounds.start, e: bounds.len, ..n.with(1) }
            }
            WherePred::Const { cond } => Node { a: cond.0, ..n.with(2) },
            WherePred::ForFields { param, container, subject, bounds } => Node {
                a: param.0,
                b: container.0,
                c: subject.0,
                d: bounds.start,
                e: bounds.len,
                ..n.with(3)
            },
        }
    }

    pub fn decode(n: Node) -> Result<WherePred, BadRow> {
        if n.tag != ROW_WHERE {
            return Err(bad("where predicates", n.tag));
        }
        Ok(match n.flags {
            0 => {
                WherePred::Type { binder: list(n.a, n.b), ty: TypeId(n.c), bounds: list(n.d, n.e) }
            }
            1 => WherePred::Lifetime { name: NameIdx(n.a), bounds: list(n.d, n.e) },
            2 => WherePred::Const { cond: ConstIdx(n.a) },
            3 => WherePred::ForFields {
                param: NameIdx(n.a),
                container: TypeId(n.b),
                subject: TypeId(n.c),
                bounds: list(n.d, n.e),
            },
            _ => return Err(bad("where predicates", n.tag)),
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Types

/// Capture mode written on a callable type. An outer reference (`&fn`) is
/// represented by its own [`TypeRef::Ref`] and leaves the capture mode unset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallableCapture {
    None,
    Ref,
    RefMut,
    Move,
}

impl CallableCapture {
    pub(super) fn bits(self) -> u16 {
        let code: u16 = match self {
            Self::None => 0,
            Self::Ref => 1,
            Self::RefMut => 2,
            Self::Move => 3,
        };
        code << 12
    }

    pub(super) fn decode(flags: u16) -> Option<Self> {
        match flags >> 12 {
            0 => Some(Self::None),
            1 => Some(Self::Ref),
            2 => Some(Self::RefMut),
            3 => Some(Self::Move),
            4.. => None,
        }
    }
}

/// A type as written: syntactic, its paths unresolved (the resolution step answers them).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeRef {
    Path(PathIdx),
    Ref {
        mutbl: Mutbl,
        lifetime: Option<NameIdx>,
        inner: TypeId,
        view: Option<RowIdx>,
    },
    /// Write-only definite-initialization output reference: `&out T`, `&'a out T`, `&out [T]`.
    OutRef {
        lifetime: Option<NameIdx>,
        inner: TypeId,
    },
    Ptr {
        mutbl: Mutbl,
        inner: TypeId,
    },
    /// Elements in the `ids` column; `()` is the empty tuple.
    Tuple(List),
    /// The length is an anonymous constant, kept by its range.
    Array {
        elem: TypeId,
        len: ConstIdx,
    },
    Slice(TypeId),
    /// `params` rows of [`Param`]; `abi` the ABI string's range, `None` with no `extern`
    /// or with `extern` alone (then `extern_` is set and the ABI is `"C"`).
    /// `pure` is set for `pure fn(...)`. The optional `effects` row records `/` or `!` syntax.
    FnPtr {
        params: List,
        ret: Option<TypeId>,
        abi: Option<BodyRange>,
        unsafety: bool,
        extern_: bool,
        variadic: bool,
        pure: bool,
        effects: Option<RowIdx>,
    },
    /// `dyn A + B`; rows of [`Bound`].
    Dyn(List),
    /// `impl A + B`; rows of [`Bound`].
    Impl(List),
    Never,
    Infer,
    /// A macro call in type position, a row of the `rows` column.
    Macro(RowIdx),
    /// `for<'a> fn(&'a u8)`; `binder` rows of [`GenericParam`].
    For {
        binder: List,
        inner: TypeId,
    },
    /// A pattern type, `builtin # pattern_type(base is pat)`: what core's built-in
    /// `pattern_type!` expands to in every type position (library/core/src/pat.rs: "Creates a
    /// pattern type. `type Positive = std::pat::pattern_type!(i32 is 1..);`").
    Pat {
        base: TypeId,
        pat: TyPat,
    },
    /// A structural record type (`#![blaze::records]`): `{ name: &str, depth: u32 = 0 }`.
    /// Each element of `fields` is a [`ROW_FIELD`] row carrying name, type, and optional default.
    Record(List),
    /// A structural type set / error union (`#![blaze::error_unions]`): `A | B | C`.
    /// Each element of the list is a member [`TypeId`]. Literal singletons are
    /// separate, with their written positions in [`crate::body::ZirBodyView::union_literal_members`].
    Union(List),
    /// A region-qualified type (`T in r`, e.g. `Vec<u32> in tmp`, `Ast in out`).
    /// Carries zero runtime overhead: layout/ABI equals `ty`, while `region` tags the
    /// lexical region or capability binding owning the value.
    InRegion {
        ty: TypeId,
        region: NameIdx,
    },
    /// An inline refinement type (`T where <expr>`, `T is where <expr>`): `base` is the
    /// underlying type and `pred` points to a [`RefinementPred`] (`ROW_REFINEMENT_PRED`) row.
    Refined {
        base: TypeId,
        pred: RowIdx,
    },
    /// What the lowering cannot make (counted in `unhandled`).
    Error,
}

/// The pattern of a [`TypeRef::Pat`]: `!null` (core's `NonNull` pointer), `in CONST_EXPR`
/// (a finite const value-set pattern type, e.g. `SemVer is in VERSIONS`), or a pattern node
/// (a [`Pat::Range`] with optional ends, a [`Pat::Lit`] or [`Pat::NegLit`] standing for
/// itself, or a [`Pat::Or`] of those): the set the pinned library writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TyPat {
    NotNull,
    Of(PatId),
    In(ConstIdx),
}

impl TypeRef {
    pub(crate) fn encode(self) -> Node {
        let n = Node::of(0);
        match self {
            TypeRef::Path(p) => Node { a: p.0, ..n.with(0) },
            TypeRef::Ref { mutbl, lifetime, inner, view } => Node {
                a: inner.0,
                b: opt(lifetime.map(|l| l.0)),
                c: opt(view.map(|v| v.0)),
                ..n.with(1 | mut_bit(mutbl) << 8)
            },
            TypeRef::Ptr { mutbl, inner } => Node { a: inner.0, ..n.with(2 | mut_bit(mutbl) << 8) },
            TypeRef::Tuple(l) => Node { a: l.start, b: l.len, ..n.with(3) },
            TypeRef::Array { elem, len } => Node { a: elem.0, b: len.0, ..n.with(4) },
            TypeRef::Slice(t) => Node { a: t.0, ..n.with(5) },
            TypeRef::FnPtr { params, ret, abi, unsafety, extern_, variadic, pure, effects } => {
                Node {
                    a: params.start,
                    b: params.len,
                    c: opt(ret.map(|t| t.0)),
                    d: abi.map_or(NONE, |r| r.raw().start),
                    e: abi.map_or(NONE, |r| r.raw().end),
                    f: opt(effects.map(|e| e.0)),
                    ..n.with(
                        6 | (u16::from(unsafety) << 8)
                            | (u16::from(extern_) << 9)
                            | (u16::from(variadic) << 10)
                            | (u16::from(pure) << 11),
                    )
                }
            }
            TypeRef::Dyn(l) => Node { a: l.start, b: l.len, ..n.with(7) },
            TypeRef::Impl(l) => Node { a: l.start, b: l.len, ..n.with(8) },
            TypeRef::Never => n.with(9),
            TypeRef::Infer => n.with(10),
            TypeRef::Macro(r) => Node { a: r.0, ..n.with(11) },
            TypeRef::For { binder, inner } => {
                Node { a: binder.start, b: binder.len, c: inner.0, ..n.with(12) }
            }
            TypeRef::Error => n.with(13),
            TypeRef::Pat { base, pat: TyPat::NotNull } => Node { a: base.0, ..n.with(14 | 1 << 8) },
            TypeRef::Pat { base, pat: TyPat::In(c) } => {
                Node { a: base.0, b: c.0, ..n.with(14 | 2 << 8) }
            }
            TypeRef::Pat { base, pat: TyPat::Of(p) } => Node { a: base.0, b: p.0, ..n.with(14) },
            TypeRef::Record(l) => Node { a: l.start, b: l.len, ..n.with(15) },
            TypeRef::Union(l) => Node { a: l.start, b: l.len, c: 0, d: 0, ..n.with(16) },
            TypeRef::OutRef { lifetime, inner } => {
                Node { a: inner.0, b: opt(lifetime.map(|l| l.0)), ..n.with(17) }
            }
            TypeRef::InRegion { ty, region } => Node { a: ty.0, b: region.0, ..n.with(18) },
            TypeRef::Refined { base, pred } => Node { a: base.0, b: pred.0, ..n.with(19) },
        }
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Result<TypeRef, BadRow> {
        if n.tag != 0 || (n.flags & 0xff != 6 && n.flags >> 12 != 0) {
            return Err(bad("types", n.tag));
        }
        let m = mutbl(n.flags & (1 << 8) != 0);
        Ok(match n.flags & 0xff {
            0 => TypeRef::Path(PathIdx(n.a)),
            1 => TypeRef::Ref {
                mutbl: m,
                lifetime: unopt(n.b).map(NameIdx),
                inner: TypeId(n.a),
                view: unopt(n.c).map(RowIdx),
            },
            2 => TypeRef::Ptr { mutbl: m, inner: TypeId(n.a) },
            3 => TypeRef::Tuple(list(n.a, n.b)),
            4 => TypeRef::Array { elem: TypeId(n.a), len: ConstIdx(n.b) },
            5 => TypeRef::Slice(TypeId(n.a)),
            6 if CallableCapture::decode(n.flags).is_none()
                || (n.d == NONE) != (n.e == NONE)
                || (n.d != NONE && (n.d > n.e || n.flags & (1 << 9) == 0)) =>
            {
                return Err(bad("function pointer types", n.tag));
            }
            6 => TypeRef::FnPtr {
                params: list(n.a, n.b),
                ret: unopt(n.c).map(TypeId),
                abi: match n.d {
                    NONE => None,
                    start => Some(BodyRange::new(Range::new(start, n.e), lens)),
                },
                unsafety: n.flags & (1 << 8) != 0,
                extern_: n.flags & (1 << 9) != 0,
                variadic: n.flags & (1 << 10) != 0,
                pure: n.flags & (1 << 11) != 0,
                effects: unopt(n.f).map(RowIdx),
            },
            7 => TypeRef::Dyn(list(n.a, n.b)),
            8 => TypeRef::Impl(list(n.a, n.b)),
            9 => TypeRef::Never,
            10 => TypeRef::Infer,
            11 => TypeRef::Macro(RowIdx(n.a)),
            12 => TypeRef::For { binder: list(n.a, n.b), inner: TypeId(n.c) },
            13 => TypeRef::Error,
            14 if n.flags & (2 << 8) != 0 => {
                TypeRef::Pat { base: TypeId(n.a), pat: TyPat::In(ConstIdx(n.b)) }
            }
            14 if n.flags & (1 << 8) != 0 => {
                TypeRef::Pat { base: TypeId(n.a), pat: TyPat::NotNull }
            }
            14 => TypeRef::Pat { base: TypeId(n.a), pat: TyPat::Of(PatId(n.b)) },
            15 => TypeRef::Record(list(n.a, n.b)),
            16 => TypeRef::Union(list(n.a, n.b)),
            17 => TypeRef::OutRef { lifetime: unopt(n.b).map(NameIdx), inner: TypeId(n.a) },
            18 => TypeRef::InRegion { ty: TypeId(n.a), region: NameIdx(n.b) },
            19 => TypeRef::Refined { base: TypeId(n.a), pred: RowIdx(n.b) },
            _ => return Err(bad("types", n.tag)),
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Bodies: expressions

/// Runtime or verification-only function. The discriminants are the signature wire codes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum FnMode {
    #[default]
    Exec = 0,
    Proof = 1,
    Spec = 2,
}

/// Unsafe provenance. An invalid declaration cannot grant any hazards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnsafeHazards {
    Unscoped,
    Scoped(parser::UnsafeHazardSet),
    Invalid,
}

impl UnsafeHazards {
    // Legacy blocks leave e absent; function flags reserve zero for that same case.
    pub(crate) fn code(self) -> u32 {
        match self {
            Self::Unscoped => 0,
            Self::Scoped(set) => 0x100 | u32::from(set.bits()),
            Self::Invalid => 0x200,
        }
    }

    pub(crate) fn decode(code: u32) -> Option<Self> {
        match code {
            0 => Some(Self::Unscoped),
            0x101..=0x1ff => {
                let Ok(bits) = u8::try_from(code & 0xff) else { return None };
                Some(Self::Scoped(parser::UnsafeHazardSet::from_bits_exact(bits)))
            }
            0x200 => Some(Self::Invalid),
            1..=0x100 | 0x201.. => None,
        }
    }

    pub(crate) fn block_payload(e: u32) -> Option<Self> {
        match e {
            NONE => Some(Self::Unscoped),
            0 => None,
            code => Self::decode(code),
        }
    }
}

/// The kind of a block that is not a coroutine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockKind {
    Plain,
    /// `unsafe { }`, written or made by `.await`'s desugaring.
    Unsafe,
    /// `const { }`: an inline constant, which sees no local of the body.
    Const,
    /// `try { }`: `?` inside breaks to it.
    Try,
    /// `ghost { }`, checked as a specification.
    Ghost,
    /// `proof { }`, checked as a proof.
    Proof,
}

/// What a `match` was written as: rustc's `hir::MatchSource`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchSource {
    Normal,
    ForLoop,
    Try,
    /// Synthetic two-arm value selection. The IS_PATTERN bit distinguishes boolean tests.
    Elvis,
}

/// What a `loop` was written as: rustc's `hir::LoopSource`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopSource {
    Loop,
    While,
    ForLoop,
    /// `for pat in col_root.indices() { body }`: preserves `(pat, col_root)` directly for
    /// `blaze-typeck`'s `SoaLenEnv` without rank-2 closures.
    ForIndices {
        pat: PatId,
        col_root: PatId,
    },
}

/// A struct expression's base.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StructBase {
    None,
    /// `..base` (single base, stored inline with zero extra list words).
    Expr(ExprId),
    /// `..` alone: the fields' defaults.
    Defaults,
    /// `.{ ..a, ..b, c: 3 }`: two or more spread base `ExprId`s in `ids`, in left-to-right order.
    Spreads(List),
}

/// An expression: blaze-typeck's expression form and what it lacks (the crate's docs).
/// Children by index, before their parent in the column (post-order); lists in the `ids`
/// column, list elements of a kind of their own (arms, field initializers) in `rows`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expr {
    Missing,
    Lit(Lit),
    /// A local, resolved here to its binding pattern; `path` is the path as written, which the
    /// resolution step reads when the binding turns out to be a constant's pattern.
    Local {
        pat: PatId,
        path: PathIdx,
    },
    Path(PathIdx),
    Paren(ExprId),
    /// `stmts` in `ids`.
    Block {
        stmts: List,
        tail: Option<ExprId>,
        scope: ScopeId,
        kind: BlockKind,
    },
    If {
        cond: ExprId,
        then: ExprId,
        else_: Option<ExprId>,
    },
    /// `let pat = init` in a condition.
    Let {
        pat: PatId,
        init: ExprId,
    },
    /// `arms` rows of [`Arm`].
    Match {
        scrutinee: ExprId,
        arms: List,
        source: MatchSource,
    },
    Loop {
        body: ExprId,
        source: LoopSource,
        cost: LoopCost,
    },
    /// `target` the loop or labelled block it leaves; `None` where there is none (a
    /// diagnostic says so).
    Break {
        value: Option<ExprId>,
        target: Option<ExprId>,
    },
    Continue {
        target: Option<ExprId>,
    },
    Return {
        value: Option<ExprId>,
    },
    Become {
        value: ExprId,
    },
    Yield {
        value: Option<ExprId>,
    },
    /// `args` in `ids`.
    Call {
        callee: ExprId,
        args: List,
    },
    /// The call is a row of [`MethodCall`].
    MethodCall {
        row: RowIdx,
        scope: ScopeId,
    },
    Field {
        base: ExprId,
        name: NameIdx,
    },
    TupleField {
        base: ExprId,
        index: u32,
    },
    Unary {
        op: UnOp,
        operand: ExprId,
    },
    Binary {
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Assign {
        lhs: ExprId,
        rhs: ExprId,
    },
    AssignOp {
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Ref {
        mutbl: Mutbl,
        raw: bool,
        operand: ExprId,
    },
    /// `&out place`: write-only definite-initialization output reference borrow.
    OutRef {
        operand: ExprId,
    },
    Cast {
        operand: ExprId,
        ty: TypeId,
    },
    /// `elems` in `ids`.
    Tuple {
        elems: List,
    },
    Array {
        elems: List,
    },
    /// `len` is an anonymous constant lowered in place, which sees no local of the body.
    Repeat {
        elem: ExprId,
        len: ExprId,
    },
    /// `fields` rows of [`FieldInit`].
    Struct {
        path: PathIdx,
        fields: List,
        base: StructBase,
    },
    Index {
        base: ExprId,
        index: ExprId,
    },
    /// Comptime reflected field projection (`x.[f]`): rewritten to direct field access
    /// `x.<field>` during `for const` / `inline for` expansion.
    ReflectedField {
        base: ExprId,
        field: ExprId,
    },
    /// A closure or a coroutine (an `async` block, an `async` closure), a row of [`Closure`].
    Closure {
        row: RowIdx,
    },
    /// `format_args!`'s builtin form, one node, its template parsed: a row of [`FormatArgs`].
    FormatArgs {
        row: RowIdx,
    },
    /// A macro call not expanded here: a row of [`MacroCall`].
    MacroCall {
        row: RowIdx,
    },
    /// `asm!`'s builtin form, its templates parsed and its operands placed: a row of
    /// [`crate::body::asm::AsmForm`].
    Asm {
        row: RowIdx,
    },
    /// Byte offset of a field path such as `a.b` in `ty`, with field names in `ids`.
    OffsetOf {
        ty: TypeId,
        fields: List,
    },
    /// `_` on the left of an assignment.
    Underscore,
    /// `operand.await`, in an async body.
    Await(ExprId),
    /// `operand.do`, one-shot lexical algebraic effect suspension.
    Do(ExprId),
    /// `defer { body }`, lexical scope-exit cleanup block.
    Defer(ExprId),
    /// An anonymous structural record literal (`#![blaze::records]`): `{ name: "x", depth: 2, .. }`.
    Record {
        fields: List,
        base: StructBase,
    },
    /// Comptime field unrolling (`inline for pat in iter { body }`): preserved intact rather than
    /// desugared to `IntoIterator` so `front2` can unroll it over each field's concrete type.
    InlineFor {
        pat: PatId,
        iter: ExprId,
        body: ExprId,
    },
    /// An inferred enum variant literal (`edition = "blaze-2026.11"` / `#![blaze::enum_literals]`):
    /// - Unit variant or tuple-variant callee `.Variant`: `fields: None, base: StructBase::None`
    /// - Struct variant `.Variant { fields.., ..base }`: `fields: Some(list), base`
    InferredVariant {
        name: NameIdx,
        fields: Option<List>,
        base: StructBase,
    },
}

const BIN_OPS: [BinOp; 18] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::Div,
    BinOp::Rem,
    BinOp::BitAnd,
    BinOp::BitOr,
    BinOp::BitXor,
    BinOp::Shl,
    BinOp::Shr,
    BinOp::Eq,
    BinOp::Ne,
    BinOp::Lt,
    BinOp::Le,
    BinOp::Gt,
    BinOp::Ge,
    BinOp::And,
    BinOp::Or,
];
const UN_OPS: [UnOp; 3] = [UnOp::Neg, UnOp::Not, UnOp::Deref];

fn bin_code(op: BinOp) -> u16 {
    wire_tag(&BIN_OPS, op)
}

fn bin_of(code: u16) -> Option<BinOp> {
    BIN_OPS.get(usize::from(code)).copied()
}

const fn block_code(k: BlockKind) -> u16 {
    match k {
        BlockKind::Plain => 0,
        BlockKind::Unsafe => 1,
        BlockKind::Const => 2,
        BlockKind::Try => 3,
        BlockKind::Ghost => 4,
        BlockKind::Proof => 5,
    }
}

const fn match_code(s: MatchSource) -> u16 {
    match s {
        MatchSource::Normal => 0,
        MatchSource::ForLoop => 1,
        MatchSource::Try => 2,
        MatchSource::Elvis => 3,
    }
}

const fn loop_code(s: LoopSource) -> u16 {
    match s {
        LoopSource::Loop => 0,
        LoopSource::While => 1,
        LoopSource::ForLoop => 2,
        LoopSource::ForIndices { .. } => 3,
    }
}

/// The bottom two bits of a match encode its source. Bit two marks
/// `is` on a condition let or a synthetic two-arm match.
pub(super) const IS_PATTERN: u16 = 1 << 2;
const IS_PATTERN_MATCH: u16 = IS_PATTERN | match_code(MatchSource::Elvis);

impl Expr {
    pub(crate) fn encode(self) -> Node {
        use Expr as E;
        let n = |tag: u16| Node::of(tag);
        match self {
            E::Missing => n(0),
            E::Lit(l) => {
                let (k, a, b) = l.encode();
                Node { a, b, ..n(1).with(k) }
            }
            E::Local { pat, path } => Node { a: pat.0, b: path.0, ..n(2) },
            E::Path(p) => Node { a: p.0, ..n(3) },
            E::Paren(e) => Node { a: e.0, ..n(4) },
            E::Block { stmts, tail, scope, kind } => Node {
                a: stmts.start,
                b: stmts.len,
                c: opt(tail.map(|e| e.0)),
                d: scope.0,
                ..n(5).with(block_code(kind))
            },
            E::If { cond, then, else_ } => {
                Node { a: cond.0, b: then.0, c: opt(else_.map(|e| e.0)), ..n(6) }
            }
            E::Let { pat, init } => Node { a: pat.0, b: init.0, ..n(7) },
            E::Match { scrutinee, arms, source } => {
                Node { a: scrutinee.0, b: arms.start, c: arms.len, ..n(8).with(match_code(source)) }
            }
            E::Loop { body, source, cost } => {
                let (b, c) = match source {
                    LoopSource::ForIndices { pat, col_root } => (pat.0, col_root.0),
                    LoopSource::Loop | LoopSource::While | LoopSource::ForLoop => (0, 0),
                };
                let cost: u16 = match cost {
                    LoopCost::Normal => 0,
                    LoopCost::Bounded => 1,
                    LoopCost::Amortized => 2,
                    LoopCost::Reset => 3,
                    LoopCost::Invalid => 4,
                };
                Node { a: body.0, b, c, ..n(9).with(loop_code(source) | (cost << 2)) }
            }
            E::Break { value, target } => {
                Node { a: opt(value.map(|e| e.0)), b: opt(target.map(|e| e.0)), ..n(10) }
            }
            E::Continue { target } => Node { b: opt(target.map(|e| e.0)), ..n(11) },
            E::Return { value } => Node { a: opt(value.map(|e| e.0)), ..n(12) },
            E::Become { value } => Node { a: value.0, ..n(13) },
            E::Yield { value } => Node { a: opt(value.map(|e| e.0)), ..n(14) },
            E::Call { callee, args } => Node { a: callee.0, b: args.start, c: args.len, ..n(15) },
            E::MethodCall { row, scope } => Node { a: row.0, b: scope.0, ..n(16) },
            E::Field { base, name } => Node { a: base.0, b: name.0, ..n(17) },
            E::TupleField { base, index } => Node { a: base.0, b: index, ..n(18) },
            E::Unary { op, operand } => {
                let code = wire_tag(&UN_OPS, op);
                Node { a: operand.0, ..n(19).with(code) }
            }
            E::Binary { op, lhs, rhs } => Node { a: lhs.0, b: rhs.0, ..n(20).with(bin_code(op)) },
            E::Assign { lhs, rhs } => Node { a: lhs.0, b: rhs.0, ..n(21) },
            E::AssignOp { op, lhs, rhs } => Node { a: lhs.0, b: rhs.0, ..n(22).with(bin_code(op)) },
            E::Ref { mutbl, raw, operand } => {
                Node { a: operand.0, ..n(23).with(mut_bit(mutbl) | u16::from(raw) << 1) }
            }
            E::Cast { operand, ty } => Node { a: operand.0, b: ty.0, ..n(24) },
            E::Tuple { elems } => Node { a: elems.start, b: elems.len, ..n(25) },
            E::Array { elems } => Node { a: elems.start, b: elems.len, ..n(26) },
            E::Repeat { elem, len } => Node { a: elem.0, b: len.0, ..n(27) },
            E::Struct { path, fields, base } => {
                let (flags, c, e) = match base {
                    StructBase::None => (0, NONE, 0),
                    StructBase::Expr(ex) => (1, ex.0, 0),
                    StructBase::Defaults => (2, NONE, 0),
                    StructBase::Spreads(s) => (3, s.start, s.len),
                };
                Node { a: path.0, b: fields.start, c, d: fields.len, e, ..n(28).with(flags) }
            }
            E::Index { base, index } => Node { a: base.0, b: index.0, ..n(29) },
            E::Closure { row } => Node { a: row.0, ..n(30) },
            E::FormatArgs { row } => Node { a: row.0, ..n(31) },
            E::MacroCall { row } => Node { a: row.0, ..n(32) },
            E::Asm { row } => Node { a: row.0, ..n(33) },
            E::OffsetOf { ty, fields } => Node { a: ty.0, b: fields.start, c: fields.len, ..n(34) },
            E::Underscore => n(35),
            E::Await(e) => Node { a: e.0, ..n(36) },
            E::Record { fields, base } => {
                let (k, c, d) = match base {
                    StructBase::None => (0, NONE, 0),
                    StructBase::Expr(e) => (1, e.0, 0),
                    StructBase::Defaults => (2, NONE, 0),
                    StructBase::Spreads(s) => (3, s.start, s.len),
                };
                Node { a: fields.start, b: fields.len, c, d, ..n(37).with(k) }
            }
            E::InlineFor { pat, iter, body } => Node { a: pat.0, b: iter.0, c: body.0, ..n(38) },
            E::Do(e) => Node { a: e.0, ..n(39) },
            E::Defer(e) => Node { a: e.0, ..n(40) },
            E::ReflectedField { base, field } => Node { a: base.0, b: field.0, ..n(41) },
            E::OutRef { operand } => Node { a: operand.0, ..n(42) },
            E::InferredVariant { name, fields, base } => {
                let (base_flags, c, e) = match base {
                    StructBase::None => (0u16, NONE, 0),
                    StructBase::Expr(ex) => (1u16, ex.0, 0),
                    StructBase::Defaults => (2u16, NONE, 0),
                    StructBase::Spreads(s) => (3u16, s.start, s.len),
                };
                let (has_fields, b, d) = match fields {
                    Some(l) => (4u16, l.start, l.len),
                    None => (0u16, 0, 0),
                };
                Node { a: name.0, b, c, d, e, ..n(43).with(base_flags | has_fields) }
            }
        }
    }

    pub(crate) fn decode(n: Node) -> Result<Expr, BadRow> {
        use Expr as E;
        let err = bad("exprs", n.tag);
        Ok(match n.tag {
            0 => E::Missing,
            1 => E::Lit(Lit::decode(n.flags, n.a, n.b).ok_or(err)?),
            2 => E::Local { pat: PatId(n.a), path: PathIdx(n.b) },
            3 => E::Path(PathIdx(n.a)),
            4 => E::Paren(ExprId(n.a)),
            5 => {
                if n.flags & !0x1ff != 0 || (n.e != NONE
                    && (n.flags != block_code(BlockKind::Unsafe) || UnsafeHazards::block_payload(n.e).is_none()))
                {
                    return Err(err);
                }
                E::Block {
                    stmts: list(n.a, n.b),
                    tail: opt_expr(n.c),
                    scope: ScopeId(n.d),
                    kind: match n.flags & 0xff {
                        0 => BlockKind::Plain,
                        1 => BlockKind::Unsafe,
                        2 => BlockKind::Const,
                        3 => BlockKind::Try,
                        4 => BlockKind::Ghost,
                        5 => BlockKind::Proof,
                        _ => return Err(err),
                    },
                }
            }
            6 => E::If { cond: ExprId(n.a), then: ExprId(n.b), else_: opt_expr(n.c) },
            7 if n.a != NONE && n.b != NONE && matches!(n.flags, 0 | IS_PATTERN) => {
                E::Let { pat: PatId(n.a), init: ExprId(n.b) }
            }
            // An empty match has a real scrutinee and a zero-length arm list.
            // Absent fields must not decode as IDs or a huge range of rows.
            8 if n.a != NONE && n.b != NONE && n.c != NONE && n.b.checked_add(n.c).is_some() => E::Match {
                scrutinee: ExprId(n.a),
                arms: list(n.b, n.c),
                source: match n.flags {
                    0 => MatchSource::Normal,
                    IS_PATTERN_MATCH if n.c == 2 => MatchSource::Elvis,
                    1 => MatchSource::ForLoop,
                    2 => MatchSource::Try,
                    3 => MatchSource::Elvis,
                    _ => return Err(err),
                },
            },
            9 => {
                if n.flags & !0x1f != 0 {
                    return Err(err);
                }
                E::Loop {
                    body: ExprId(n.a),
                    source: match n.flags & 3 {
                        0 => LoopSource::Loop,
                        1 => LoopSource::While,
                        2 => LoopSource::ForLoop,
                        3 => LoopSource::ForIndices { pat: PatId(n.b), col_root: PatId(n.c) },
                        _ => return Err(err),
                    },
                    cost: match (n.flags >> 2) & 7 {
                        0 => LoopCost::Normal,
                        1 => LoopCost::Bounded,
                        2 => LoopCost::Amortized,
                        3 => LoopCost::Reset,
                        4 => LoopCost::Invalid,
                        _ => return Err(err),
                    },
                }
            }
            10 => E::Break { value: opt_expr(n.a), target: opt_expr(n.b) },
            11 => E::Continue { target: opt_expr(n.b) },
            12 => E::Return { value: opt_expr(n.a) },
            13 => E::Become { value: ExprId(n.a) },
            14 => E::Yield { value: opt_expr(n.a) },
            15 => E::Call { callee: ExprId(n.a), args: list(n.b, n.c) },
            16 => E::MethodCall { row: RowIdx(n.a), scope: ScopeId(n.b) },
            17 => E::Field { base: ExprId(n.a), name: NameIdx(n.b) },
            18 => E::TupleField { base: ExprId(n.a), index: n.b },
            19 => E::Unary { op: *UN_OPS.get(usize::from(n.flags)).ok_or(err)?, operand: ExprId(n.a) },
            20 => E::Binary { op: bin_of(n.flags).ok_or(err)?, lhs: ExprId(n.a), rhs: ExprId(n.b) },
            21 => E::Assign { lhs: ExprId(n.a), rhs: ExprId(n.b) },
            22 => {
                E::AssignOp { op: bin_of(n.flags).ok_or(err)?, lhs: ExprId(n.a), rhs: ExprId(n.b) }
            }
            23 => E::Ref {
                mutbl: mutbl(n.flags & 1 != 0),
                raw: n.flags & 2 != 0,
                operand: ExprId(n.a),
            },
            24 => E::Cast { operand: ExprId(n.a), ty: TypeId(n.b) },
            25 => E::Tuple { elems: list(n.a, n.b) },
            26 => E::Array { elems: list(n.a, n.b) },
            27 => E::Repeat { elem: ExprId(n.a), len: ExprId(n.b) },
            28 => E::Struct {
                path: PathIdx(n.a),
                fields: list(n.b, n.d),
                base: match n.flags {
                    0 => StructBase::None,
                    1 => StructBase::Expr(ExprId(n.c)),
                    2 => StructBase::Defaults,
                    3 => StructBase::Spreads(list(n.c, n.e)),
                    _ => return Err(err),
                },
            },
            29 => E::Index { base: ExprId(n.a), index: ExprId(n.b) },
            30 => E::Closure { row: RowIdx(n.a) },
            31 => E::FormatArgs { row: RowIdx(n.a) },
            32 => E::MacroCall { row: RowIdx(n.a) },
            33 => E::Asm { row: RowIdx(n.a) },
            34 => E::OffsetOf { ty: TypeId(n.a), fields: list(n.b, n.c) },
            35 => E::Underscore,
            36 => E::Await(ExprId(n.a)),
            37 => E::Record {
                fields: list(n.a, n.b),
                base: match n.flags {
                    0 => StructBase::None,
                    1 => StructBase::Expr(ExprId(n.c)),
                    2 => StructBase::Defaults,
                    3 => StructBase::Spreads(list(n.c, n.d)),
                    _ => return Err(err),
                },
            },
            38 => E::InlineFor { pat: PatId(n.a), iter: ExprId(n.b), body: ExprId(n.c) },
            39 => E::Do(ExprId(n.a)),
            40 => E::Defer(ExprId(n.a)),
            41 => E::ReflectedField { base: ExprId(n.a), field: ExprId(n.b) },
            42 => E::OutRef { operand: ExprId(n.a) },
            43 => {
                if n.flags & !7 != 0 {
                    return Err(err);
                }
                let fields = if n.flags & 4 != 0 { Some(list(n.b, n.d)) } else { None };
                let base = match n.flags & 3 {
                    0 => StructBase::None,
                    1 => StructBase::Expr(ExprId(n.c)),
                    2 => StructBase::Defaults,
                    3 => StructBase::Spreads(list(n.c, n.e)),
                    _ => return Err(err),
                };
                E::InferredVariant { name: NameIdx(n.a), fields, base }
            }
            _ => return Err(err),
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Bodies: patterns

/// A pattern: blaze-typeck's pattern form and what it lacks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pat {
    Missing,
    Wild,
    /// `shadows` is the binding of the same name this one hides where it comes into scope. A
    /// bare name that is a constant, a unit struct or a unit variant is never one: the
    /// lowering writes it as a [`Pat::Path`] (machine.rs `settle_patterns`).
    Bind {
        ann: BindAnn,
        name: NameIdx,
        sub: Option<PatId>,
        shadows: Option<PatId>,
        ty: Option<TypeId>,
    },
    /// `rest` the position of `..`, if any; `elems` in `ids`.
    Tuple {
        elems: List,
        rest: Option<u32>,
    },
    Ref {
        mutbl: Mutbl,
        inner: PatId,
    },
    Box(PatId),
    Lit(Lit),
    /// `-lit`
    NegLit(Lit),
    Path(PathIdx),
    TupleStruct {
        path: PathIdx,
        elems: List,
        rest: Option<u32>,
    },
    /// `fields` rows of [`FieldPat`].
    Struct {
        path: PathIdx,
        fields: List,
        rest: bool,
    },
    Or {
        alts: List,
    },
    /// `elems` in `ids`, the `..` (or `x @ ..`) among them at `rest`.
    Slice {
        elems: List,
        rest: Option<u32>,
    },
    /// `lo..hi`, `lo..=hi`, `lo..`, `..=hi`: each end a [`Pat::Lit`], [`Pat::NegLit`] or
    /// [`Pat::Path`].
    Range {
        lo: Option<PatId>,
        hi: Option<PatId>,
        inclusive: bool,
    },
    /// `..` inside a slice pattern.
    Rest,
    /// A macro call in pattern position: a row of [`MacroCall`].
    MacroCall {
        row: RowIdx,
    },
    /// An anonymous structural record pattern (`#![blaze::records]`): `{ name, depth: d, .. }`.
    Record {
        fields: List,
        rest: bool,
    },
    /// An inferred enum variant pattern (`edition = "blaze-2026.11"` / `#![blaze::enum_literals]`):
    /// `.Variant`, `.Variant(a, b, ..)`, or `.Variant { x, .. }`.
    InferredVariant {
        name: NameIdx,
        kind: InferredVariantPat,
    },
    /// A raw-by-default regular expression pattern (`re"..."` / `re#"..."#`, Blaze edition):
    /// `pattern` indexes the unquoted pattern bytes in the body's name table
    /// (`ZirBodyView::name_text(pattern)`), and `hashes` records the `#` delimiter count.
    Regex {
        pattern: NameIdx,
        hashes: u8,
    },
}

/// The payload shape of a [`Pat::InferredVariant`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InferredVariantPat {
    Unit,
    Tuple { elems: List, rest: Option<u32> },
    Struct { fields: List, rest: bool },
}

fn ann_bits(ann: BindAnn) -> u16 {
    let by_ref = match ann.by_ref {
        None => 0,
        Some(Mutbl::Not) => 1,
        Some(Mutbl::Mut) => 2,
    };
    by_ref | u16::from(ann.mutable) << 2
}

fn ann_of(bits: u16) -> BindAnn {
    BindAnn {
        by_ref: match bits & 3 {
            1 => Some(Mutbl::Not),
            2 => Some(Mutbl::Mut),
            _ => None,
        },
        mutable: bits & 4 != 0,
    }
}

impl Pat {
    pub(crate) fn encode(self) -> Node {
        use Pat as P;
        let n = |tag: u16| Node::of(tag);
        match self {
            P::Missing => n(0),
            P::Wild => n(1),
            P::Bind { ann, name, sub, shadows, ty } => Node {
                a: name.0,
                b: opt(sub.map(|p| p.0)),
                c: opt(shadows.map(|p| p.0)),
                d: opt(ty.map(|t| t.0)),
                ..n(2).with(ann_bits(ann))
            },
            P::Tuple { elems, rest } => Node { a: elems.start, b: elems.len, c: opt(rest), ..n(3) },
            P::Ref { mutbl, inner } => Node { a: inner.0, ..n(4).with(mut_bit(mutbl)) },
            P::Box(p) => Node { a: p.0, ..n(5) },
            P::Lit(l) => {
                let (k, a, b) = l.encode();
                Node { a, b, ..n(6).with(k) }
            }
            P::NegLit(l) => {
                let (k, a, b) = l.encode();
                Node { a, b, ..n(7).with(k) }
            }
            P::Path(p) => Node { a: p.0, ..n(8) },
            P::TupleStruct { path, elems, rest } => {
                Node { a: path.0, b: elems.start, c: elems.len, d: opt(rest), ..n(9) }
            }
            P::Struct { path, fields, rest } => {
                Node { a: path.0, b: fields.start, c: fields.len, ..n(10).with(u16::from(rest)) }
            }
            P::Or { alts } => Node { a: alts.start, b: alts.len, ..n(11) },
            P::Slice { elems, rest } => {
                Node { a: elems.start, b: elems.len, c: opt(rest), ..n(12) }
            }
            P::Range { lo, hi, inclusive } => Node {
                a: opt(lo.map(|p| p.0)),
                b: opt(hi.map(|p| p.0)),
                ..n(13).with(u16::from(inclusive))
            },
            P::Rest => n(14),
            P::MacroCall { row } => Node { a: row.0, ..n(15) },
            P::Record { fields, rest } => {
                Node { a: fields.start, b: fields.len, ..n(16).with(u16::from(rest)) }
            }
            P::InferredVariant { name, kind } => match kind {
                InferredVariantPat::Unit => Node { a: name.0, ..n(17).with(0) },
                InferredVariantPat::Tuple { elems, rest } => {
                    Node { a: name.0, b: elems.start, c: elems.len, d: opt(rest), ..n(17).with(1) }
                }
                InferredVariantPat::Struct { fields, rest } => {
                    Node { a: name.0, b: fields.start, c: fields.len, ..n(17).with(if rest { 3 } else { 2 }) }
                }
            },
            P::Regex { pattern, hashes } => {
                Node { a: pattern.0, ..n(18).with(u16::from(hashes)) }
            }
        }
    }

    pub(crate) fn decode(n: Node) -> Result<Pat, BadRow> {
        use Pat as P;
        let err = bad("pats", n.tag);
        Ok(match n.tag {
            0 => P::Missing,
            1 => P::Wild,
            2 => P::Bind {
                ann: ann_of(n.flags),
                name: NameIdx(n.a),
                sub: unopt(n.b).map(PatId),
                shadows: unopt(n.c).map(PatId),
                ty: unopt(n.d).map(TypeId),
            },
            3 => P::Tuple { elems: list(n.a, n.b), rest: unopt(n.c) },
            4 => P::Ref { mutbl: mutbl(n.flags & 1 != 0), inner: PatId(n.a) },
            5 => P::Box(PatId(n.a)),
            6 => P::Lit(Lit::decode(n.flags, n.a, n.b).ok_or(err)?),
            7 => P::NegLit(Lit::decode(n.flags, n.a, n.b).ok_or(err)?),
            8 => P::Path(PathIdx(n.a)),
            9 => P::TupleStruct { path: PathIdx(n.a), elems: list(n.b, n.c), rest: unopt(n.d) },
            10 => P::Struct { path: PathIdx(n.a), fields: list(n.b, n.c), rest: n.flags & 1 != 0 },
            11 => P::Or { alts: list(n.a, n.b) },
            12 => P::Slice { elems: list(n.a, n.b), rest: unopt(n.c) },
            13 => P::Range {
                lo: unopt(n.a).map(PatId),
                hi: unopt(n.b).map(PatId),
                inclusive: n.flags & 1 != 0,
            },
            14 => P::Rest,
            15 => P::MacroCall { row: RowIdx(n.a) },
            16 => P::Record { fields: list(n.a, n.b), rest: n.flags & 1 != 0 },
            17 => {
                let kind = match n.flags {
                    0 => InferredVariantPat::Unit,
                    1 => InferredVariantPat::Tuple { elems: list(n.b, n.c), rest: unopt(n.d) },
                    2 => InferredVariantPat::Struct { fields: list(n.b, n.c), rest: false },
                    3 => InferredVariantPat::Struct { fields: list(n.b, n.c), rest: true },
                    _ => return Err(err),
                };
                P::InferredVariant { name: NameIdx(n.a), kind }
            }
            18 => {
                let Ok(hashes) = u8::try_from(n.flags) else { return Err(err) };
                P::Regex { pattern: NameIdx(n.a), hashes }
            }
            _ => return Err(err),
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Bodies: statements and list elements

/// A statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stmt {
    Let {
        pat: PatId,
        ty: Option<TypeId>,
        init: Option<ExprId>,
        else_: Option<ExprId>,
    },
    Expr {
        expr: ExprId,
        semi: bool,
    },
    /// An item declared in the block: a row of [`LocalItem`], lowered as its own item.
    Item {
        row: RowIdx,
    },
}

impl Stmt {
    pub(crate) fn encode(self) -> Node {
        match self {
            Stmt::Let { pat, ty, init, else_ } => Node {
                a: pat.0,
                b: opt(ty.map(|t| t.0)),
                c: opt(init.map(|e| e.0)),
                d: opt(else_.map(|e| e.0)),
                ..Node::of(0)
            },
            Stmt::Expr { expr, semi } => Node { a: expr.0, ..Node::of(1).with(u16::from(semi)) },
            Stmt::Item { row } => Node { a: row.0, ..Node::of(2) },
        }
    }

    pub(crate) fn decode(n: Node) -> Result<Stmt, BadRow> {
        Ok(match n.tag {
            0 => Stmt::Let {
                pat: PatId(n.a),
                ty: unopt(n.b).map(TypeId),
                init: opt_expr(n.c),
                else_: opt_expr(n.d),
            },
            1 => Stmt::Expr { expr: ExprId(n.a), semi: n.flags & 1 != 0 },
            2 => Stmt::Item { row: RowIdx(n.a) },
            _ => return Err(bad("stmts", n.tag)),
        })
    }
}

pub(crate) const ROW_ARM: u16 = 1;
pub(crate) const ROW_FIELD_INIT: u16 = 2;
pub(crate) const ROW_FIELD_PAT: u16 = 3;
pub(crate) const ROW_METHOD: u16 = 4;
pub(crate) const ROW_CLOSURE: u16 = 5;
pub(crate) const ROW_PARAM: u16 = 6;
pub(crate) const ROW_FORMAT: u16 = 7;
pub(crate) const ROW_FMT_PIECE: u16 = 8;
pub(crate) const ROW_FMT_ARG: u16 = 9;
pub(crate) const ROW_MACRO: u16 = 10;
pub(crate) const ROW_LOCAL_ITEM: u16 = 11;
pub(crate) const ROW_SEGMENT: u16 = 12;
pub(crate) const ROW_ARG: u16 = 13;
pub(crate) const ROW_BOUND: u16 = 14;
pub(crate) const ROW_GENERIC_PARAM: u16 = 15;
pub(crate) const ROW_WHERE: u16 = 16;
pub(crate) const ROW_ATTR: u16 = 17;
pub(crate) const ROW_FIELD: u16 = 18;
pub(crate) const ROW_VARIANT: u16 = 19;
pub(crate) const ROW_ASSOC: u16 = 20;
pub(crate) const ROW_ASM: u16 = 21;
pub(crate) const ROW_ASM_PIECE: u16 = 22;
pub(crate) const ROW_ASM_OPERAND: u16 = 23;
/// Only on the machine's value stack, never placed: an `asm!`'s `options(..)` and one
/// `clobber_abi` string (`asm.rs`).
pub(crate) const ROW_ASM_OPTIONS: u16 = 24;
pub(crate) const ROW_ASM_CLOBBER: u16 = 25;
pub(crate) const ROW_VIEW: u16 = 26;
pub(crate) const ROW_VIEW_FIELD: u16 = 27;
pub(crate) const ROW_EFFECT_ROW: u16 = 28;
pub(crate) const ROW_EFFECT_ENTRY: u16 = 29;
pub(crate) const ROW_REFINEMENT_PRED: u16 = 30;
pub(crate) const ROW_MACHINE_ITEM: u16 = 31;
pub(crate) const ROW_MACHINE_STATE: u16 = 32;
pub(crate) const ROW_MACHINE_TRANSITION: u16 = 33;
pub(crate) const ROW_CALL_ARG_LABEL: u16 = 34;
pub(crate) const ROW_UNION_LITERAL: u16 = 35;

/// A singleton in a union, including the sign in the source range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnionLiteral {
    /// Zero-based position among all members, including ordinary types.
    pub position: u32,
    pub lit: Lit,
    pub negative: bool,
    pub range: BodyRange,
}

impl UnionLiteral {
    pub(crate) fn encode(self) -> Node {
        let (kind, a, b) = self.lit.encode();
        Node {
            a, b, c: self.position,
            ..Node::of(ROW_UNION_LITERAL).with(kind | u16::from(self.negative) << 8)
        }
    }

    pub(crate) fn decode(node: Node, range: BodyRange) -> Result<Self, BadRow> {
        let invalid = bad("union literals", node.tag);
        let lit = Lit::decode(node.flags, node.a, node.b).ok_or(invalid)?;
        let negative = node.flags & (1 << 8) != 0;
        let member = Self { position: node.c, lit, negative, range };
        if node != member.encode() || (negative && !matches!(lit, Lit::Int(_) | Lit::Float(_))) {
            return Err(invalid);
        }
        Ok(member)
    }
}

#[inline]
fn check_tag(n: Node, tag: u16, column: &'static str) -> Result<(), BadRow> {
    if n.tag != tag {
        return Err(bad(column, n.tag));
    }
    Ok(())
}

/// A match arm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
}

impl Arm {
    pub(crate) fn encode(self) -> Node {
        Node { a: self.pat.0, b: opt(self.guard.map(|e| e.0)), c: self.body.0, ..Node::of(ROW_ARM) }
    }

    pub fn decode(n: Node) -> Result<Arm, BadRow> {
        check_tag(n, ROW_ARM, "arms")?;
        if n.a == NONE || n.c == NONE {
            return Err(bad("arms", n.tag));
        }
        Ok(Arm { pat: PatId(n.a), guard: opt_expr(n.b), body: ExprId(n.c) })
    }
}

#[cfg(test)]
mod match_rows {
    use super::{Arm, Expr, ExprId, IS_PATTERN, List, MatchSource, NONE, Node, PatId};

    #[test]
    fn is_flag_requires_a_complete_let_or_two_arm_synthetic_match() {
        let let_expr = Expr::Let { pat: PatId(0), init: ExprId(1) };
        let binding = Node { flags: IS_PATTERN, ..let_expr.encode() };
        assert_eq!(Expr::decode(binding), Ok(let_expr));
        assert!(Expr::decode(Node { flags: 1, ..binding }).is_err());
        assert!(Expr::decode(Node { a: NONE, ..binding }).is_err());
        assert!(Expr::decode(Node { b: NONE, ..binding }).is_err());
        let boolean = Expr::Match {
            scrutinee: ExprId(0),
            arms: List { start: 0, len: 2 },
            source: MatchSource::Elvis,
        };
        let row = Node { flags: super::IS_PATTERN_MATCH, ..boolean.encode() };
        assert!(Expr::decode(Node { flags: IS_PATTERN, ..row }).is_err());
        assert_eq!(Expr::decode(row), Ok(boolean));
        assert!(Expr::decode(Node { flags: IS_PATTERN | 1, ..row }).is_err());
        assert!(Expr::decode(Node { c: 1, ..row }).is_err());
        assert!(Expr::decode(Node { c: 3, ..row }).is_err());
    }

    #[test]
    fn empty_match_requires_scrutinee_and_valid_arm_range() {
        let expr = Expr::Match { scrutinee: ExprId(0), arms: List::EMPTY, source: MatchSource::Normal };
        let row = expr.encode();
        assert_eq!(Expr::decode(row), Ok(expr));
        assert!(Expr::decode(Node { a: NONE, ..row }).is_err());
        assert!(Expr::decode(Node { b: NONE, ..row }).is_err());
        assert!(Expr::decode(Node { c: NONE, ..row }).is_err());
        assert!(Expr::decode(Node { b: u32::MAX - 1, c: 2, ..row }).is_err());
    }

    #[test]
    fn only_the_guard_is_optional_in_an_arm() {
        let arm = Arm { pat: PatId(0), guard: None, body: ExprId(1) };
        let row = arm.encode();
        assert_eq!(Arm::decode(row), Ok(arm));
        assert!(Arm::decode(Node { a: NONE, ..row }).is_err());
        assert!(Arm::decode(Node { c: NONE, ..row }).is_err());
    }
}

/// `name: expr` in a struct expression; `shorthand` for `S { x }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldInit {
    pub name: NameIdx,
    pub expr: ExprId,
    pub shorthand: bool,
}

impl FieldInit {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: self.name.0,
            b: self.expr.0,
            ..Node::of(ROW_FIELD_INIT).with(u16::from(self.shorthand))
        }
    }

    pub fn decode(n: Node) -> Result<FieldInit, BadRow> {
        check_tag(n, ROW_FIELD_INIT, "field inits")?;
        Ok(FieldInit { name: NameIdx(n.a), expr: ExprId(n.b), shorthand: n.flags & 1 != 0 })
    }
}

/// `name: pat` in a struct pattern; `shorthand` for `S { x }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldPat {
    pub name: NameIdx,
    pub pat: PatId,
    pub shorthand: bool,
}

impl FieldPat {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: self.name.0,
            b: self.pat.0,
            ..Node::of(ROW_FIELD_PAT).with(u16::from(self.shorthand))
        }
    }

    pub fn decode(n: Node) -> Result<FieldPat, BadRow> {
        check_tag(n, ROW_FIELD_PAT, "field pats")?;
        Ok(FieldPat { name: NameIdx(n.a), pat: PatId(n.b), shorthand: n.flags & 1 != 0 })
    }
}

/// A named argument's zero-based position among all arguments, excluding the receiver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallArgLabel {
    pub arg_index: u32,
    pub name: NameIdx,
}

impl CallArgLabel {
    pub(crate) fn encode(self) -> Node {
        Node { a: self.arg_index, b: self.name.0, ..Node::of(ROW_CALL_ARG_LABEL) }
    }

    pub fn decode(n: Node) -> Result<CallArgLabel, BadRow> {
        check_tag(n, ROW_CALL_ARG_LABEL, "call argument labels")?;
        Ok(CallArgLabel { arg_index: n.a, name: NameIdx(n.b) })
    }
}

/// `receiver.name::<generic_args>(args)`; `generic_args` rows of [`GenericArg`], `args` in
/// `ids`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MethodCall {
    pub receiver: ExprId,
    pub name: NameIdx,
    pub generic_args: List,
    pub has_args: bool,
    pub args: List,
}

impl MethodCall {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: self.receiver.0,
            b: self.name.0,
            c: self.generic_args.start,
            d: self.generic_args.len,
            e: self.args.start,
            f: self.args.len,
            ..Node::of(ROW_METHOD).with(u16::from(self.has_args))
        }
    }

    pub fn decode(n: Node) -> Result<MethodCall, BadRow> {
        check_tag(n, ROW_METHOD, "method calls")?;
        Ok(MethodCall {
            receiver: ExprId(n.a),
            name: NameIdx(n.b),
            generic_args: list(n.c, n.d),
            has_args: n.flags & 1 != 0,
            args: list(n.e, n.f),
        })
    }
}

/// Whether a closure is a coroutine, and of what kind (rustc's `hir::CoroutineKind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoroutineKind {
    /// A plain closure.
    None,
    Async,
    Gen,
    AsyncGen,
}

/// What a coroutine was written as (rustc's `hir::CoroutineSource`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoroutineSource {
    /// `async { }`
    Block,
    /// `async |x| ..`
    Closure,
}

/// A closure or a coroutine. `params` rows of [`Param`]. An `async fn`'s body is none: its
/// head says async ([`crate::body::machine::sig::ASYNC`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Closure {
    pub params: List,
    pub ret: Option<TypeId>,
    pub body: ExprId,
    pub kind: CoroutineKind,
    pub source: CoroutineSource,
    pub capture_by_value: bool,
    /// `const |x| ..`
    pub konst: bool,
    /// `static || ..` (an immovable coroutine)
    pub immovable: bool,
    /// Explicit [`EffectRowRef`] on the closure.
    pub effects: Option<RowIdx>,
}

impl Closure {
    pub(crate) fn encode(self) -> Node {
        let kind = match self.kind {
            CoroutineKind::None => 0,
            CoroutineKind::Async => 1,
            CoroutineKind::Gen => 2,
            CoroutineKind::AsyncGen => 3,
        };
        let source = match self.source {
            CoroutineSource::Block => 0,
            CoroutineSource::Closure => 1,
        };
        let flags = kind
            | source << 2
            | u16::from(self.capture_by_value) << 4
            | u16::from(self.konst) << 5
            | u16::from(self.immovable) << 6;
        Node {
            a: self.params.start,
            b: self.params.len,
            c: opt(self.ret.map(|t| t.0)),
            d: self.body.0,
            e: opt(self.effects.map(|r| r.0)),
            ..Node::of(ROW_CLOSURE).with(flags)
        }
    }

    pub fn decode(n: Node) -> Result<Closure, BadRow> {
        check_tag(n, ROW_CLOSURE, "closures")?;
        Ok(Closure {
            params: list(n.a, n.b),
            ret: unopt(n.c).map(TypeId),
            body: ExprId(n.d),
            kind: match n.flags & 3 {
                0 => CoroutineKind::None,
                1 => CoroutineKind::Async,
                2 => CoroutineKind::Gen,
                _ => CoroutineKind::AsyncGen,
            },
            source: match (n.flags >> 2) & 3 {
                0 => CoroutineSource::Block,
                1 => CoroutineSource::Closure,
                _ => return Err(bad("closures", n.tag)),
            },
            capture_by_value: n.flags & (1 << 4) != 0,
            konst: n.flags & (1 << 5) != 0,
            immovable: n.flags & (1 << 6) != 0,
            effects: unopt(n.e).map(RowIdx),
        })
    }
}

/// How a parameter takes `self`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelfKind {
    /// Not a `self` parameter.
    No,
    /// `self`, `mut self`
    Value,
    /// `&self`, `&'a mut self`
    Ref(Mutbl),
    /// `self: Type`
    Typed,
}

/// Bitflags on a lowered [`Param`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ParamFlags(pub u8);

impl ParamFlags {
    pub const NONE: ParamFlags = ParamFlags(0);
    /// `comptime` parameter qualifier (`fn serialize(comptime T: Type, val: &T)`).
    pub const COMPTIME: ParamFlags = ParamFlags(1 << 0);
    /// Slot `c` indexes the default's source span in the [`ConstIdx`] column.
    pub const HAS_DEFAULT: ParamFlags = ParamFlags(1 << 1);

    #[inline]
    pub const fn contains(self, other: ParamFlags) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn is_comptime(self) -> bool {
        self.contains(Self::COMPTIME)
    }
}

/// A parameter of a fn, a fn pointer or a closure: its pattern (none in a fn pointer's
/// unnamed parameter or a 2015 trait method's), its type (none in a closure's untyped one).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Param {
    pub pat: Option<PatId>,
    pub ty: Option<TypeId>,
    pub self_kind: SelfKind,
    /// `&'a self`'s lifetime.
    pub lifetime: Option<NameIdx>,
    /// `...` in an extern fn.
    pub variadic: bool,
    /// Its attributes, rows of [`Attr`].
    pub attrs: List,
    /// True when this parameter was declared in a `using` capability clause.
    pub is_using: bool,
    /// Name written on a `using` parameter (`alloc` in `using alloc: &Alloc`).
    pub using_name: Option<NameIdx>,
    /// Whether `mut` was written on a `using` parameter (`using mut alloc: Alloc`).
    pub using_mut: bool,
    /// Optional `#![blaze::views]` clause on `&self.{...}` / `&mut {pos} self` / `&{vel} x: &T`,
    /// a row of [`ViewClause`].
    pub view: Option<RowIdx>,
    /// Qualifiers and default-expression presence.
    pub flags: ParamFlags,
}

impl Param {
    pub(crate) fn encode(self, default: Option<ConstIdx>) -> Node {
        let kind = match self.self_kind {
            SelfKind::No => 0,
            SelfKind::Value => 1,
            SelfKind::Ref(Mutbl::Not) => 2,
            SelfKind::Ref(Mutbl::Mut) => 3,
            SelfKind::Typed => 4,
        };
        // In recovered syntax both may be present. The using flag determines
        // how decode interprets field f, so it also determines what we write.
        let extra = if self.is_using {
            opt(self.using_name.map(|n| n.0))
        } else {
            opt(self.view.map(|v| v.0))
        };
        let (flags, payload) = match default {
            Some(span) => (self.flags.0 | ParamFlags::HAS_DEFAULT.0, span.0),
            None => (self.flags.0 & !ParamFlags::HAS_DEFAULT.0, opt(self.lifetime.map(|l| l.0))),
        };
        Node {
            a: opt(self.pat.map(|p| p.0)),
            b: opt(self.ty.map(|t| t.0)),
            c: payload,
            d: self.attrs.start,
            e: self.attrs.len,
            f: extra,
            ..Node::of(ROW_PARAM).with(
                kind | (u16::from(self.variadic) << 4)
                    | (u16::from(self.is_using) << 5)
                    | (u16::from(self.using_mut) << 6)
                    | (u16::from(flags) << 7),
            )
        }
    }

    pub fn decode(n: Node) -> Result<Param, BadRow> {
        check_tag(n, ROW_PARAM, "params")?;
        let is_using = n.flags & (1 << 5) != 0;
        let Ok(flags) = u8::try_from(n.flags >> 7) else { return Err(bad("params", n.tag)) };
        let flags = ParamFlags(flags);
        let has_default = flags.contains(ParamFlags::HAS_DEFAULT);
        let variadic = n.flags & (1 << 4) != 0;
        let using_mut = n.flags & (1 << 6) != 0;
        // Body lowering skips parameter types, so b can be NONE even for a default.
        if flags.0 & !(ParamFlags::COMPTIME.0 | ParamFlags::HAS_DEFAULT.0) != 0
            || using_mut && !is_using
            || has_default && (n.flags & 0xf != 0 || variadic || is_using || n.c == NONE || n.a == NONE)
            || !has_default && n.c != NONE && !matches!(n.flags & 0xf, 2 | 3)
        {
            return Err(bad("params", n.tag));
        }
        Ok(Param {
            pat: unopt(n.a).map(PatId),
            ty: unopt(n.b).map(TypeId),
            self_kind: match n.flags & 0xf {
                0 => SelfKind::No,
                1 => SelfKind::Value,
                2 => SelfKind::Ref(Mutbl::Not),
                3 => SelfKind::Ref(Mutbl::Mut),
                4 => SelfKind::Typed,
                _ => return Err(bad("params", n.tag)),
            },
            lifetime: if has_default { None } else { unopt(n.c).map(NameIdx) },
            variadic,
            attrs: list(n.d, n.e),
            is_using,
            using_name: if is_using { unopt(n.f).map(NameIdx) } else { None },
            using_mut,
            view: if is_using { None } else { unopt(n.f).map(RowIdx) },
            flags,
        })
    }
}

/// How one field entry is written inside a view clause `.{...}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewFieldKind {
    /// Bare field name (`a`): inherits outer reference mutability (`Shared` for `&`, `Mut` for `&mut`).
    Default,
    /// Explicitly mutable field (`mut b` or `uniq b`): grants exclusive access even inside `&self.{a, mut b}`.
    Mut,
    /// Excluded field (`- b` inside `.. - b`): omitted from a complement view.
    Exclude,
}

/// One field entry inside a [`ViewClause`] (`ROW_VIEW_FIELD`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewField {
    pub name: NameIdx,
    pub kind: ViewFieldKind,
}

impl ViewField {
    pub(crate) fn encode(self) -> Node {
        let k = match self.kind {
            ViewFieldKind::Default => 0,
            ViewFieldKind::Mut => 1,
            ViewFieldKind::Exclude => 2,
        };
        Node { a: self.name.0, ..Node::of(ROW_VIEW_FIELD).with(k) }
    }

    pub fn decode(n: Node) -> Result<ViewField, BadRow> {
        check_tag(n, ROW_VIEW_FIELD, "view fields")?;
        let kind = match n.flags {
            0 => ViewFieldKind::Default,
            1 => ViewFieldKind::Mut,
            2 => ViewFieldKind::Exclude,
            _ => return Err(bad("view fields", n.tag)),
        };
        Ok(ViewField { name: NameIdx(n.a), kind })
    }
}

/// A parsed field-view clause `.{a, mut b}` / `.{.. - b}` / `.{}` (`ROW_VIEW`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewClause {
    /// Rows of [`ViewField`] in source order.
    pub fields: List,
    /// Whether `..` (complement view over all fields of the struct) was written.
    pub exclude: bool,
}

impl ViewClause {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: self.fields.start,
            b: self.fields.len,
            ..Node::of(ROW_VIEW).with(u16::from(self.exclude))
        }
    }

    pub fn decode(n: Node) -> Result<ViewClause, BadRow> {
        check_tag(n, ROW_VIEW, "view clauses")?;
        if n.flags > 1 {
            return Err(bad("view clauses", n.tag));
        }
        Ok(ViewClause { fields: list(n.a, n.b), exclude: n.flags & 1 != 0 })
    }
}

/// Kind of one entry inside a lowered [`EffectRowRef`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EffectEntryKind {
    /// Named concrete effect in `! {Alloc, Fs, Net, Panic}`.
    Concrete,
    /// Polymorphic effect row variable in `! E` or `! {Alloc | E}` / `! {Alloc, ..E}`.
    RowVar,
}

/// One entry inside a lowered [`EffectRowRef`] (`ROW_EFFECT_ENTRY`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectEntry {
    pub name: NameIdx,
    pub kind: EffectEntryKind,
}

impl EffectEntry {
    pub(crate) fn encode(self) -> Node {
        let k = match self.kind {
            EffectEntryKind::Concrete => 0,
            EffectEntryKind::RowVar => 1,
        };
        Node { a: self.name.0, ..Node::of(ROW_EFFECT_ENTRY).with(k) }
    }

    pub fn decode(n: Node) -> Result<EffectEntry, BadRow> {
        check_tag(n, ROW_EFFECT_ENTRY, "effect entries")?;
        let kind = match n.flags {
            0 => EffectEntryKind::Concrete,
            1 => EffectEntryKind::RowVar,
            _ => return Err(bad("effect entries", n.tag)),
        };
        Ok(EffectEntry { name: NameIdx(n.a), kind })
    }
}

/// A lowered effect row such as `/ {panic, ..e}`, `/ {}`, `/ e`, or `! {Alloc, Fs}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectRowRef {
    /// Rows of [`EffectEntry`] in source order.
    pub entries: List,
    /// True for a bare row variable such as `/ e`.
    pub is_var: bool,
    /// True for `/`, false for legacy `!`.
    pub is_slash: bool,
}

impl EffectRowRef {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: self.entries.start,
            b: self.entries.len,
            ..Node::of(ROW_EFFECT_ROW).with(u16::from(self.is_var) | u16::from(self.is_slash) << 1)
        }
    }

    pub fn decode(n: Node) -> Result<EffectRowRef, BadRow> {
        check_tag(n, ROW_EFFECT_ROW, "effect rows")?;
        if n.flags & !3 != 0 || (n.flags & 1 != 0 && n.b != 1) {
            return Err(bad("effect rows", n.tag));
        }
        Ok(EffectRowRef {
            entries: list(n.a, n.b),
            is_var: n.flags & 1 != 0,
            is_slash: n.flags & 2 != 0,
        })
    }
}

/// Inline refinement predicate expression of a [`TypeRef::Refined`] (`ROW_REFINEMENT_PRED`).
/// Holds the exact item-relative source range of `<expr>` in `T where <expr>` / `T is where <expr>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefinementPred {
    pub pred: BodyRange,
}

impl RefinementPred {
    pub(crate) fn encode(self) -> Node {
        let raw = self.pred.raw();
        Node { a: raw.start, b: raw.end, ..Node::of(ROW_REFINEMENT_PRED) }
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Result<RefinementPred, BadRow> {
        check_tag(n, ROW_REFINEMENT_PRED, "refinement predicates")?;
        Ok(RefinementPred { pred: BodyRange::new(Range::new(n.a, n.b), lens) })
    }
}

/// One state transition inside a [`MachineState`] (`ROW_MACHINE_TRANSITION`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MachineTransition {
    /// Event/label name (`Connect`, `Send`, `Close`, `Cancel`, ...).
    pub event: NameIdx,
    /// Target state name (`Open`, `Closed`, `Done`, `Fail`, `Abandon`, ...).
    pub target: NameIdx,
    /// Transition attributes (`#[cancel]`, `#[open(0)]`, `#[close(0)]`, ...), rows of [`Attr`].
    pub attrs: List,
    /// Whether an `if <guard>` condition was written.
    pub has_guard: bool,
    /// Whether an action block `{ ... }` was written.
    pub has_body: bool,
}

impl MachineTransition {
    pub(crate) fn encode(self) -> Node {
        let flags = u16::from(self.has_guard) | (u16::from(self.has_body) << 1);
        Node {
            a: self.event.0,
            b: self.target.0,
            c: self.attrs.start,
            d: self.attrs.len,
            ..Node::of(ROW_MACHINE_TRANSITION).with(flags)
        }
    }

    pub fn decode(n: Node) -> Result<MachineTransition, BadRow> {
        check_tag(n, ROW_MACHINE_TRANSITION, "machine transitions")?;
        if n.flags & !3 != 0 || n.a == NONE || n.b == NONE {
            return Err(bad("machine transitions", n.tag));
        }
        Ok(MachineTransition {
            event: NameIdx(n.a),
            target: NameIdx(n.b),
            attrs: list(n.c, n.d),
            has_guard: n.flags & 1 != 0,
            has_body: n.flags & (1 << 1) != 0,
        })
    }
}

/// One declared state inside a [`MachineItem`] (`ROW_MACHINE_STATE`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MachineState {
    /// State name (`Idle`, `Open`, `Closed`, ...).
    pub name: NameIdx,
    /// Outgoing transitions from this state (rows of [`MachineTransition`]).
    pub transitions: List,
    /// State attributes (`#[entry]`, `#[loop]`, `#[accept]`, `#[terminal]`, ...), rows of [`Attr`].
    pub attrs: List,
    /// True when the state is declared with `;` or has no outgoing transitions.
    pub is_terminal: bool,
}

impl MachineState {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: self.name.0,
            b: self.transitions.start,
            c: self.transitions.len,
            d: self.attrs.start,
            e: self.attrs.len,
            ..Node::of(ROW_MACHINE_STATE).with(u16::from(self.is_terminal))
        }
    }

    pub fn decode(n: Node) -> Result<MachineState, BadRow> {
        check_tag(n, ROW_MACHINE_STATE, "machine states")?;
        if n.flags & !1 != 0 || n.a == NONE {
            return Err(bad("machine states", n.tag));
        }
        Ok(MachineState {
            name: NameIdx(n.a),
            transitions: list(n.b, n.c),
            attrs: list(n.d, n.e),
            is_terminal: n.flags & 1 != 0,
        })
    }
}

/// ZirBody HIR summary of a `machine Name { ... }` item (`ROW_MACHINE_ITEM`),
/// ready for `MachineGraph` -> `myhill_nerode` + `buchi` verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MachineItem {
    /// Machine item name.
    pub name: Option<NameIdx>,
    /// Declared states in source order (rows of [`MachineState`]).
    pub states: List,
    /// Helper items declared inside the machine body (rows of [`LocalItem`]).
    pub items: List,
}

impl MachineItem {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: opt(self.name.map(|n| n.0)),
            b: self.states.start,
            c: self.states.len,
            d: self.items.start,
            e: self.items.len,
            ..Node::of(ROW_MACHINE_ITEM)
        }
    }

    pub fn decode(n: Node) -> Result<MachineItem, BadRow> {
        check_tag(n, ROW_MACHINE_ITEM, "machine items")?;
        if n.flags != 0 {
            return Err(bad("machine items", n.tag));
        }
        Ok(MachineItem {
            name: unopt(n.a).map(NameIdx),
            states: list(n.b, n.c),
            items: list(n.d, n.e),
        })
    }
}

/// `format_args!`'s builtin form: the template's range, its pieces (rows of [`FmtPiece`]) and
/// its arguments (rows of [`FmtArg`]: the written ones, then the ones the template captures).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FormatArgs {
    /// The string literal's contents (no quotes).
    pub template: BodyRange,
    pub pieces: List,
    pub args: List,
    /// `format_args_nl!`: a `\n` follows the last piece.
    pub newline: bool,
}

impl FormatArgs {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: self.template.raw().start,
            b: self.template.raw().end,
            c: self.pieces.start,
            d: self.pieces.len,
            e: self.args.start,
            f: self.args.len,
            ..Node::of(ROW_FORMAT).with(u16::from(self.newline))
        }
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Result<FormatArgs, BadRow> {
        check_tag(n, ROW_FORMAT, "format args")?;
        Ok(FormatArgs {
            template: BodyRange::new(Range::new(n.a, n.b), lens),
            pieces: list(n.c, n.d),
            args: list(n.e, n.f),
            newline: n.flags & 1 != 0,
        })
    }
}

/// One piece of a format template.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FmtPiece {
    /// Text, by its range in the template (`{{` and `}}` each one brace of output).
    Text(BodyRange),
    /// `{arg:spec}`: the argument's position among the [`FormatArgs`]' args, the spec's range
    /// (empty with none).
    Arg { arg: u32, spec: BodyRange },
}

impl FmtPiece {
    pub(crate) fn encode(self) -> Node {
        match self {
            FmtPiece::Text(r) => {
                Node { a: r.raw().start, b: r.raw().end, ..Node::of(ROW_FMT_PIECE) }
            }
            FmtPiece::Arg { arg, spec } => Node {
                a: spec.raw().start,
                b: spec.raw().end,
                c: arg,
                ..Node::of(ROW_FMT_PIECE).with(1)
            },
        }
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Result<FmtPiece, BadRow> {
        check_tag(n, ROW_FMT_PIECE, "format pieces")?;
        let r = BodyRange::new(Range::new(n.a, n.b), lens);
        Ok(match n.flags {
            0 => FmtPiece::Text(r),
            1 => FmtPiece::Arg { arg: n.c, spec: r },
            _ => return Err(bad("format pieces", n.tag)),
        })
    }
}

/// One argument of a format template: written (`name = expr` or `expr`), or captured by the
/// template (`{x}`, `{:w$}`), which rustc's lowering adds as a path expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FmtArg {
    pub name: Option<NameIdx>,
    pub expr: ExprId,
    pub captured: bool,
}

impl FmtArg {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: opt(self.name.map(|n| n.0)),
            b: self.expr.0,
            ..Node::of(ROW_FMT_ARG).with(u16::from(self.captured))
        }
    }

    pub fn decode(n: Node) -> Result<FmtArg, BadRow> {
        check_tag(n, ROW_FMT_ARG, "format arguments")?;
        Ok(FmtArg { name: unopt(n.a).map(NameIdx), expr: ExprId(n.b), captured: n.flags & 1 != 0 })
    }
}

/// Where a macro call is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MacroPlace {
    Expr,
    Pat,
    Type,
    Stmt,
    Item,
}

/// A macro call not expanded by the lowering: its path and its input's range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacroCall {
    pub path: PathIdx,
    pub input: BodyRange,
    pub place: MacroPlace,
}

impl MacroCall {
    pub(crate) fn encode(self) -> Node {
        let place = match self.place {
            MacroPlace::Expr => 0,
            MacroPlace::Pat => 1,
            MacroPlace::Type => 2,
            MacroPlace::Stmt => 3,
            MacroPlace::Item => 4,
        };
        let input = self.input.raw();
        Node { a: self.path.0, b: input.start, c: input.end, ..Node::of(ROW_MACRO).with(place) }
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Result<MacroCall, BadRow> {
        check_tag(n, ROW_MACRO, "macro calls")?;
        Ok(MacroCall {
            path: PathIdx(n.a),
            input: BodyRange::new(Range::new(n.b, n.c), lens),
            place: match n.flags {
                0 => MacroPlace::Expr,
                1 => MacroPlace::Pat,
                2 => MacroPlace::Type,
                3 => MacroPlace::Stmt,
                4 => MacroPlace::Item,
                _ => return Err(bad("macro calls", n.tag)),
            },
        })
    }
}

/// An item declared inside a body (or listed in a trait's or impl's body): its syntax kind,
/// its name and where it is, item-relative; the driver lowers it as an item of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalItem {
    /// The parser's kind of the item node, as its number.
    pub syntax: u16,
    pub name: Option<NameIdx>,
    /// Where it is, item-relative; empty for an associated item's entry, whose range is only
    /// in the `row_ranges` side column (an edit of its body leaves the signature's rows equal).
    pub range: BodyRange,
    /// The block it is declared in; `None` in a trait or impl.
    pub scope: Option<ScopeId>,
}

impl LocalItem {
    pub(crate) fn encode(self, tag: u16) -> Node {
        Node {
            a: opt(self.name.map(|n| n.0)),
            b: self.range.raw().start,
            c: self.range.raw().end,
            d: opt(self.scope.map(|s| s.0)),
            e: u32::from(self.syntax),
            ..Node::of(tag)
        }
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Result<LocalItem, BadRow> {
        if n.tag != ROW_LOCAL_ITEM && n.tag != ROW_ASSOC {
            return Err(bad("local items", n.tag));
        }
        let Ok(syntax) = u16::try_from(n.e) else { return Err(bad("local items", n.tag)) };
        Ok(LocalItem {
            syntax,
            name: unopt(n.a).map(NameIdx),
            range: BodyRange::new(Range::new(n.b, n.c), lens),
            scope: unopt(n.d).map(ScopeId),
        })
    }
}

/// What an attribute's meta is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttrMeta {
    /// `#[path]`
    Path,
    /// `#[path = expr]`
    KeyValue,
    /// `#[path(tokens)]`
    Tokens,
    /// `#[unsafe(..)]`
    Unsafe,
}

/// An attribute kept as written: its path's range and its arguments' range (the token tree,
/// or the value after `=`; empty for a bare path). `cfg` and `cfg_attr` are evaluated, not
/// kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attr {
    pub path: BodyRange,
    pub args: BodyRange,
    pub meta: AttrMeta,
    pub inner: bool,
}

impl Attr {
    pub(crate) fn encode(self) -> Node {
        let meta = match self.meta {
            AttrMeta::Path => 0,
            AttrMeta::KeyValue => 1,
            AttrMeta::Tokens => 2,
            AttrMeta::Unsafe => 3,
        };
        Node {
            a: self.path.raw().start,
            b: self.path.raw().end,
            c: self.args.raw().start,
            d: self.args.raw().end,
            ..Node::of(ROW_ATTR).with(meta | u16::from(self.inner) << 2)
        }
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Result<Attr, BadRow> {
        check_tag(n, ROW_ATTR, "attrs")?;
        if n.flags & !7 != 0 {
            return Err(bad("attrs", n.tag));
        }
        Ok(Attr {
            path: BodyRange::new(Range::new(n.a, n.b), lens),
            args: BodyRange::new(Range::new(n.c, n.d), lens),
            meta: match n.flags & 3 {
                0 => AttrMeta::Path,
                1 => AttrMeta::KeyValue,
                2 => AttrMeta::Tokens,
                _ => AttrMeta::Unsafe,
            },
            inner: n.flags & 4 != 0,
        })
    }
}

/// A visibility as written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vis {
    Private,
    Pub,
    /// `pub(crate)` or `pub(pkg)`. The package bit is available on the body view.
    Crate,
    /// `pub(self)`
    SelfMod,
    /// `pub(super)`
    Super,
    /// `pub(in path)`
    In(PathIdx),
}

impl Vis {
    // Bits 0..=2 retain the visibility tag. Field rows use bit 3 for omission.
    const PACKAGE: u16 = 2 | (1 << 4);

    pub(crate) fn encode(self, package: bool) -> (u16, u32) {
        match self {
            Vis::Private => (0, NONE),
            Vis::Pub => (1, NONE),
            Vis::Crate if package => (Self::PACKAGE, NONE),
            Vis::Crate => (2, NONE),
            Vis::SelfMod => (3, NONE),
            Vis::Super => (4, NONE),
            Vis::In(p) => (5, p.0),
        }
    }

    pub(crate) fn decode(code: u16, path: u32) -> Option<(Vis, bool)> {
        if (code == 5) != (path != NONE) {
            return None;
        }
        let vis = match code {
            0 => Vis::Private,
            1 => Vis::Pub,
            2 | Self::PACKAGE => Vis::Crate,
            3 => Vis::SelfMod,
            4 => Vis::Super,
            5 => Vis::In(PathIdx(path)),
            6.. => return None,
        };
        Some((vis, code == Self::PACKAGE))
    }
}

/// A field of a struct, union, variant, or structural record type: named, positional, spread,
/// or omitted (`-field` inside `{ ..A, -b }`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    /// `None` for a tuple field or record type spread (`..Base`).
    pub name: Option<NameIdx>,
    pub vis: Vis,
    pub ty: TypeId,
    /// Rows of [`Attr`].
    pub attrs: List,
    /// `x: u8 = 3`'s default, an anonymous constant.
    pub default: Option<ConstIdx>,
    /// `true` for a record-type field omission (`-b` in `{ ..A, -b }`).
    pub omitted: bool,
}

impl Field {
    pub(crate) fn encode(self, package: bool) -> Node {
        let (vis, path) = self.vis.encode(package);
        let flags = vis | (u16::from(self.omitted) << 3);
        Node {
            a: opt(self.name.map(|n| n.0)),
            b: self.ty.0,
            c: self.attrs.start,
            d: self.attrs.len,
            e: path,
            f: opt(self.default.map(|c| c.0)),
            ..Node::of(ROW_FIELD).with(flags)
        }
    }

    pub(crate) fn visibility(n: Node) -> Result<(Vis, bool), BadRow> {
        check_tag(n, ROW_FIELD, "fields")?;
        Vis::decode(n.flags & !(1 << 3), n.e).ok_or_else(|| bad("fields", n.tag))
    }

    pub fn decode(n: Node) -> Result<Field, BadRow> {
        let (vis, _) = Self::visibility(n)?;
        Ok(Field {
            name: unopt(n.a).map(NameIdx),
            vis,
            ty: TypeId(n.b),
            attrs: list(n.c, n.d),
            default: unopt(n.f).map(ConstIdx),
            omitted: n.flags & (1 << 3) != 0,
        })
    }
}

/// How a struct or a variant holds its fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    Record,
    Tuple,
    Unit,
}

const fn shape_code(s: Shape) -> u16 {
    match s {
        Shape::Record => 0,
        Shape::Tuple => 1,
        Shape::Unit => 2,
    }
}

pub(crate) const fn shape_of(code: u16) -> Shape {
    match code & 3 {
        0 => Shape::Record,
        1 => Shape::Tuple,
        _ => Shape::Unit,
    }
}

pub(crate) const fn shape_bits(s: Shape) -> u16 {
    shape_code(s)
}

/// A variant of an enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Variant {
    pub name: NameIdx,
    pub shape: Shape,
    /// Rows of [`Field`].
    pub fields: List,
    pub discriminant: Option<ConstIdx>,
    /// Rows of [`Attr`].
    pub attrs: List,
}

impl Variant {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: self.name.0,
            b: self.fields.start,
            c: self.fields.len,
            d: opt(self.discriminant.map(|c| c.0)),
            e: self.attrs.start,
            f: self.attrs.len,
            ..Node::of(ROW_VARIANT).with(shape_code(self.shape))
        }
    }

    pub fn decode(n: Node) -> Result<Variant, BadRow> {
        check_tag(n, ROW_VARIANT, "variants")?;
        if n.flags > shape_code(Shape::Unit) {
            return Err(bad("variants", n.tag));
        }
        Ok(Variant {
            name: NameIdx(n.a),
            shape: shape_of(n.flags),
            fields: list(n.b, n.c),
            discriminant: unopt(n.d).map(ConstIdx),
            attrs: list(n.e, n.f),
        })
    }
}

/// A block scope of a body: its parent, and the items declared in it (rows of
/// [`LocalItem`]), which a path in it sees before the module's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scope {
    pub parent: Option<ScopeId>,
    pub items: List,
}

impl Scope {
    pub(crate) fn encode(self) -> Node {
        Node {
            a: opt(self.parent.map(|s| s.0)),
            b: self.items.start,
            c: self.items.len,
            ..Node::of(0)
        }
    }

    pub(crate) fn decode(n: Node) -> Result<Scope, BadRow> {
        Ok(Scope { parent: unopt(n.a).map(ScopeId), items: list(n.b, n.c) })
    }
}

/// A form the lowering met and does not lower yet, by the parser's kind of its node (its
/// number), at its range. What stood there is an error node of its column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unhandled {
    pub syntax: u16,
    pub range: BodyRange,
    /// Why, when the kind alone does not say (a macro not expanded, a field default).
    pub why: Why,
}

/// Why a form is not lowered, beyond its kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    Kind,
    NonStringTemplate,
    /// A macro call the expander has no way to expand: no definition found (its path's
    /// resolution had no answer), or a macro not built (a
    /// proc macro with no runner).
    NotExpanded,
    /// A macro call that expanded to an error, which the expander reports.
    ExpansionFailed,
    /// A macro call past [`crate::body::EXPANSION_DEPTH`] expansions deep.
    TooDeep,
    /// `global_asm!`: no lowering yet (INTRINSICS.md P12); `asm!` and `naked_asm!` lower
    /// (`asm.rs`).
    Asm,
    /// An `asm!` template whose string escape makes a brace (`\u{7b}`, `\x7d`) or stands inside
    /// a placeholder: its pieces are kept by range in the literal's text, which such an escape
    /// would misread (rustc parses the template's value).
    AsmTemplateEscape,
    /// A macro call after its body had made [`crate::body::EXPANSION_BUDGET`] expansions. The
    /// call's row names its path and range.
    TooMany,
}

impl Unhandled {
    pub(crate) fn encode(self) -> Node {
        let why = match self.why {
            Why::Kind => 0,
            Why::NonStringTemplate => 2,
            Why::NotExpanded => 3,
            Why::ExpansionFailed => 4,
            Why::TooDeep => 5,
            Why::Asm => 6,
            Why::TooMany => 7,
            Why::AsmTemplateEscape => 8,
        };
        Node {
            a: self.range.raw().start,
            b: self.range.raw().end,
            ..Node::of(self.syntax).with(why)
        }
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Unhandled {
        Unhandled {
            syntax: n.tag,
            range: BodyRange::new(Range::new(n.a, n.b), lens),
            why: match n.flags {
                2 => Why::NonStringTemplate,
                3 => Why::NotExpanded,
                4 => Why::ExpansionFailed,
                5 => Why::TooDeep,
                6 => Why::Asm,
                7 => Why::TooMany,
                8 => Why::AsmTemplateEscape,
                _ => Why::Kind,
            },
        }
    }
}

/// A diagnostic of the lowering itself: what rustc's AST lowering and resolver report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagKind {
    /// A parser error inside the lowered text.
    Syntax,
    /// `break` or `continue` outside a loop (E0268).
    BreakOutsideLoop,
    /// A label no enclosing loop or block has (E0426).
    UndeclaredLabel,
    /// `continue` naming a labelled block (E0696).
    ContinueToBlock,
    /// `.await` outside an `async` body (E0728).
    AwaitOutsideAsync,
    /// `yield` outside a coroutine.
    YieldOutsideCoroutine,
    /// `a..=` with no end (E0586).
    InclusiveRangeNoEnd,
    /// A format string's `{}` or `{n}` names a positional argument that is not written (the
    /// Reference's `format_args!`; rustc: "invalid reference to positional argument").
    FormatArgMissing,
    /// `S { a, ..base } = e`: a destructuring assignment's struct takes `..` alone (the
    /// Reference, "Destructuring assignments"; rustc: "functional record updates are not
    /// allowed in destructuring assignments"), at the base.
    FruInDestructuringAssignment,
    /// An identifier pattern that may not bind its name (E0530), at the name: a bare name of a
    /// static, a tuple struct or a tuple variant, or a `ref`, `mut` or `@` binding of any of
    /// those or of a constant, a unit struct or a unit variant (the Reference, "Identifier
    /// patterns"; rustc: "match bindings cannot shadow statics").
    PatternShadows,
    /// An `asm!` breaking a rule of the Reference's inline-assembly chapter, named by
    /// [`AsmRule`] (`asm.rs`). Encoded with tag 10 and the rule's code in `c`.
    Asm(AsmRule),
    /// `#[cfg(version("..."))]` used without `#![feature(cfg_version)]` (E0658, RFC 2523).
    /// Encoded at tag 11 so existing tags keep their persisted meaning.
    UnstableCfgVersion,
    /// A runtime capability (`alloc`, `fs`, or `net`) in an intrinsic `/` effect row.
    CapabilityInEffectRow,
}

/// A diagnostic, at a range of the record (its position: [`crate::body::ZirBodyView::site`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Diag {
    pub kind: DiagKind,
    pub range: BodyRange,
}

impl Diag {
    pub(crate) fn encode(self) -> Node {
        let (code, rule) = match self.kind {
            DiagKind::Syntax => (0, NONE),
            DiagKind::BreakOutsideLoop => (1, NONE),
            DiagKind::UndeclaredLabel => (2, NONE),
            DiagKind::ContinueToBlock => (3, NONE),
            DiagKind::AwaitOutsideAsync => (4, NONE),
            DiagKind::YieldOutsideCoroutine => (5, NONE),
            DiagKind::InclusiveRangeNoEnd => (6, NONE),
            DiagKind::FormatArgMissing => (7, NONE),
            DiagKind::FruInDestructuringAssignment => (8, NONE),
            DiagKind::PatternShadows => (9, NONE),
            DiagKind::Asm(rule) => (10, rule.code()),
            DiagKind::UnstableCfgVersion => (11, NONE),
            DiagKind::CapabilityInEffectRow => (12, NONE),
        };
        Node { a: self.range.raw().start, b: self.range.raw().end, c: rule, ..Node::of(code) }
    }

    pub(crate) fn decode(n: Node, lens: Lens) -> Result<Diag, BadRow> {
        let kind = match n.tag {
            0 => DiagKind::Syntax,
            1 => DiagKind::BreakOutsideLoop,
            2 => DiagKind::UndeclaredLabel,
            3 => DiagKind::ContinueToBlock,
            4 => DiagKind::AwaitOutsideAsync,
            5 => DiagKind::YieldOutsideCoroutine,
            6 => DiagKind::InclusiveRangeNoEnd,
            7 => DiagKind::FormatArgMissing,
            8 => DiagKind::FruInDestructuringAssignment,
            9 => DiagKind::PatternShadows,
            10 => DiagKind::Asm(AsmRule::of_code(n.c).ok_or(bad("diags", n.tag))?),
            11 => DiagKind::UnstableCfgVersion,
            12 => DiagKind::CapabilityInEffectRow,
            _ => return Err(bad("diags", n.tag)),
        };
        Ok(Diag { kind, range: BodyRange::new(Range::new(n.a, n.b), lens) })
    }
}

/// One `cfg` atom the lowering asked about, and the answer: the name's and the value's hashes
/// (the value's 0 with none), a read of the record's read list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CfgRead {
    pub name: u64,
    pub value: u64,
    pub answer: bool,
}

impl CfgRead {
    pub(crate) fn encode(self) -> Node {
        let (a, b) = words(self.name);
        let (c, d) = words(self.value);
        Node { a, b, c, d, ..Node::of(0).with(u16::from(self.answer)) }
    }

    pub(crate) fn decode(n: Node) -> CfgRead {
        CfgRead {
            name: u64::from(n.a) | u64::from(n.b) << 32,
            value: u64::from(n.c) | u64::from(n.d) << 32,
            answer: n.flags & 1 != 0,
        }
    }
}
