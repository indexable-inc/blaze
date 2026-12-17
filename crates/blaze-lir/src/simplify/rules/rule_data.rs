//! Declarative, zero-TCB verified E-Graph rewrite rules as data (`rules.blzrules`).
//!
//! All shipped rules in [`SHIPPED_RULES`] are parsed and validated **at compile time** from
//! `crates/blaze-lir/src/simplify/rules/rules.blzrules` via a zero-dependency, zero-allocation `const fn` parser.
//! Any syntax error, unbound RHS variable, trapping op, or rule lacking zero-TCB
//! certification (`LeanVerified` or `ExhaustiveWidth(1..=8)`) fails compilation immediately.
#![blaze::sans_io]

use core::fmt;

use crate::{Flags, Op, Ty, Value, View};

use super::{FixupSite, FuncWriter, NONE_U32, width_mask};

const MAX_RULES: usize = 128;
const MAX_PAT_NODES: usize = 24;
const MAX_SIDE_CONDS: usize = 4;
const MAX_VARS: usize = 8;
const MAX_CONSTS: usize = 8;
const MAX_NAME_LEN: usize = 48;
const MAX_THEOREM_LEN: usize = 80;
const MAX_EXHAUSTIVE_WIDTH: u8 = 8;

// From<u8> is not const on the bootstrap compiler.
pub(super) const fn byte_to_usize(value: u8) -> usize {
    let mut bytes = 0usize.to_le_bytes();
    let [low, ..] = &mut bytes;
    *low = value;
    usize::from_le_bytes(bytes)
}

const fn digit_value(value: u8) -> u64 {
    u64::from_le_bytes([value, 0, 0, 0, 0, 0, 0, 0])
}

// Slice::get_mut is not const on the bootstrap compiler.
const fn parser_slot<T>(items: &mut [T], index: usize) -> Option<&mut T> {
    if index >= items.len() {
        return None;
    }
    let [entry, ..] = items.split_at_mut(index).1 else { return None };
    Some(entry)
}

/// Fixed-capacity UTF-8 string valid in `const` and `#![no_std]` with zero heap allocation.
#[derive(Clone, Copy, PartialEq, Eq)]
struct SmallStr<const N: usize> {
    buf: [u8; N],
    len: u8,
}

impl<const N: usize> SmallStr<N> {
    const fn empty() -> Self {
        Self { buf: [0u8; N], len: 0 }
    }

    const fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() > N || bytes.len() > byte_to_usize(u8::MAX) {
            return None;
        }
        match core::str::from_utf8(bytes) {
            Ok(_) => {}
            Err(_) => return None,
        }
        let mut buf = [0u8; N];
        let mut len = 0u8;
        let mut rest = bytes;
        while let [byte, tail @ ..] = rest {
            let Some(dest) = parser_slot(&mut buf, byte_to_usize(len)) else { return None };
            *dest = *byte;
            len += 1;
            rest = tail;
        }
        Some(Self { buf, len })
    }

    const fn as_bytes(&self) -> &[u8] {
        self.buf.split_at(byte_to_usize(self.len)).0
    }

    fn as_str(&self) -> Result<&str, fmt::Error> {
        let Ok(text) = core::str::from_utf8(self.as_bytes()) else { return Err(fmt::Error) };
        Ok(text)
    }

    const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl<const N: usize> fmt::Display for SmallStr<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str()?)
    }
}

impl<const N: usize> fmt::Debug for SmallStr<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str()?, f)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Arity {
    Unary = 1,
    Binary = 2,
    Ternary = 3,
}

impl Arity {
    const fn count(self) -> usize {
        match self {
            Self::Unary => 1,
            Self::Binary => 2,
            Self::Ternary => 3,
        }
    }
}

/// Pure scalar integer/bitwise/select operations supported in declarative E-Graph rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum AirOpKind {
    Add,
    Sub,
    Mul,
    Udiv,
    Sdiv,
    Urem,
    Srem,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
    Rotl,
    Rotr,
    Umin,
    Umax,
    Smin,
    Smax,
    Neg,
    Not,
    Clz,
    Ctz,
    Popcnt,
    Bswap,
    Bitrev,
    Select,
}

impl AirOpKind {
    const fn from_lir_op(op: Op) -> Option<Self> {
        match op {
            Op::Add => Some(Self::Add),
            Op::Sub => Some(Self::Sub),
            Op::Mul => Some(Self::Mul),
            Op::Udiv => Some(Self::Udiv),
            Op::Sdiv => Some(Self::Sdiv),
            Op::Urem => Some(Self::Urem),
            Op::Srem => Some(Self::Srem),
            Op::And => Some(Self::And),
            Op::Or => Some(Self::Or),
            Op::Xor => Some(Self::Xor),
            Op::Shl => Some(Self::Shl),
            Op::Lshr => Some(Self::Lshr),
            Op::Ashr => Some(Self::Ashr),
            Op::Rotl => Some(Self::Rotl),
            Op::Rotr => Some(Self::Rotr),
            Op::Umin => Some(Self::Umin),
            Op::Umax => Some(Self::Umax),
            Op::Smin => Some(Self::Smin),
            Op::Smax => Some(Self::Smax),
            Op::Neg => Some(Self::Neg),
            Op::Not => Some(Self::Not),
            Op::Clz => Some(Self::Clz),
            Op::Ctz => Some(Self::Ctz),
            Op::Popcnt => Some(Self::Popcnt),
            Op::Bswap => Some(Self::Bswap),
            Op::Bitrev => Some(Self::Bitrev),
            Op::Select => Some(Self::Select),
            Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
             | Op::Uninit | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat
             | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
             | Op::SmulOverflow | Op::Icmp | Op::Fcmp | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext
             | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd
             | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
             | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil
             | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze | Op::Assume
             | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
             | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Load
             | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad
             | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract
             | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd
             | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin
             | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax
             | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call
             | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress
             | Op::ReturnAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return
             | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall
             | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast
             | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
             | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => None,
        }
    }

    const fn to_lir_op(self) -> Op {
        match self {
            Self::Add => Op::Add,
            Self::Sub => Op::Sub,
            Self::Mul => Op::Mul,
            Self::Udiv => Op::Udiv,
            Self::Sdiv => Op::Sdiv,
            Self::Urem => Op::Urem,
            Self::Srem => Op::Srem,
            Self::And => Op::And,
            Self::Or => Op::Or,
            Self::Xor => Op::Xor,
            Self::Shl => Op::Shl,
            Self::Lshr => Op::Lshr,
            Self::Ashr => Op::Ashr,
            Self::Rotl => Op::Rotl,
            Self::Rotr => Op::Rotr,
            Self::Umin => Op::Umin,
            Self::Umax => Op::Umax,
            Self::Smin => Op::Smin,
            Self::Smax => Op::Smax,
            Self::Neg => Op::Neg,
            Self::Not => Op::Not,
            Self::Clz => Op::Clz,
            Self::Ctz => Op::Ctz,
            Self::Popcnt => Op::Popcnt,
            Self::Bswap => Op::Bswap,
            Self::Bitrev => Op::Bitrev,
            Self::Select => Op::Select,
        }
    }

    const fn arity(self) -> Arity {
        match self {
            Self::Neg | Self::Not | Self::Clz | Self::Ctz | Self::Popcnt | Self::Bswap | Self::Bitrev => Arity::Unary,
            Self::Select => Arity::Ternary,
            Self::Add | Self::Sub | Self::Mul | Self::Udiv | Self::Sdiv | Self::Urem | Self::Srem
            | Self::And | Self::Or | Self::Xor | Self::Shl | Self::Lshr | Self::Ashr
            | Self::Rotl | Self::Rotr | Self::Umin | Self::Umax | Self::Smin | Self::Smax => Arity::Binary,
        }
    }

    const fn is_commutative(self) -> bool {
        matches!(
            self,
            Self::Add
                | Self::Mul
                | Self::And
                | Self::Or
                | Self::Xor
                | Self::Umin
                | Self::Umax
                | Self::Smin
                | Self::Smax
        )
    }

    const fn may_trap(self) -> bool {
        matches!(self, Self::Udiv | Self::Sdiv | Self::Urem | Self::Srem)
    }

    #[cfg(test)]
    const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Udiv => "udiv",
            Self::Sdiv => "sdiv",
            Self::Urem => "urem",
            Self::Srem => "srem",
            Self::And => "and",
            Self::Or => "or",
            Self::Xor => "xor",
            Self::Shl => "shl",
            Self::Lshr => "lshr",
            Self::Ashr => "ashr",
            Self::Rotl => "rotl",
            Self::Rotr => "rotr",
            Self::Umin => "umin",
            Self::Umax => "umax",
            Self::Smin => "smin",
            Self::Smax => "smax",
            Self::Neg => "neg",
            Self::Not => "not",
            Self::Clz => "clz",
            Self::Ctz => "ctz",
            Self::Popcnt => "popcnt",
            Self::Bswap => "bswap",
            Self::Bitrev => "bitrev",
            Self::Select => "select",
        }
    }

    const fn from_bytes(b: &[u8]) -> Option<Self> {
        if bytes_eq(b, b"add") {
            Some(Self::Add)
        } else if bytes_eq(b, b"sub") {
            Some(Self::Sub)
        } else if bytes_eq(b, b"mul") {
            Some(Self::Mul)
        } else if bytes_eq(b, b"udiv") {
            Some(Self::Udiv)
        } else if bytes_eq(b, b"sdiv") {
            Some(Self::Sdiv)
        } else if bytes_eq(b, b"urem") {
            Some(Self::Urem)
        } else if bytes_eq(b, b"srem") {
            Some(Self::Srem)
        } else if bytes_eq(b, b"and") {
            Some(Self::And)
        } else if bytes_eq(b, b"or") {
            Some(Self::Or)
        } else if bytes_eq(b, b"xor") {
            Some(Self::Xor)
        } else if bytes_eq(b, b"shl") {
            Some(Self::Shl)
        } else if bytes_eq(b, b"lshr") {
            Some(Self::Lshr)
        } else if bytes_eq(b, b"ashr") {
            Some(Self::Ashr)
        } else if bytes_eq(b, b"rotl") {
            Some(Self::Rotl)
        } else if bytes_eq(b, b"rotr") {
            Some(Self::Rotr)
        } else if bytes_eq(b, b"umin") {
            Some(Self::Umin)
        } else if bytes_eq(b, b"umax") {
            Some(Self::Umax)
        } else if bytes_eq(b, b"smin") {
            Some(Self::Smin)
        } else if bytes_eq(b, b"smax") {
            Some(Self::Smax)
        } else if bytes_eq(b, b"neg") {
            Some(Self::Neg)
        } else if bytes_eq(b, b"not") {
            Some(Self::Not)
        } else if bytes_eq(b, b"clz") {
            Some(Self::Clz)
        } else if bytes_eq(b, b"ctz") {
            Some(Self::Ctz)
        } else if bytes_eq(b, b"popcnt") {
            Some(Self::Popcnt)
        } else if bytes_eq(b, b"bswap") {
            Some(Self::Bswap)
        } else if bytes_eq(b, b"bitrev") {
            Some(Self::Bitrev)
        } else if bytes_eq(b, b"select") {
            Some(Self::Select)
        } else {
            None
        }
    }
}

/// Optional guard predicate on a matched constant pattern `#slot`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ConstPred {
    Any,
    IsPowerOfTwo,
    NonZero,
    /// Low-bit contiguous mask `2^k - 1` (`c != 0 && (c & (c + 1)) == 0`).
    Mask,
    /// Equals the instruction's scalar bit width.
    BitWidth,
    /// Strictly less than the instruction's scalar bit width (valid shift amount).
    LessThanWidth,
    /// All ones at the instruction's scalar bit width (`-1`).
    AllOnes,
    Exact(u64),
}

impl ConstPred {
    fn check(self, c: u128, width: u32) -> bool {
        let wmask = width_mask(width);
        let v = c & wmask;
        match self {
            Self::Any => true,
            Self::IsPowerOfTwo => v != 0 && (v & (v - 1)) == 0,
            Self::NonZero => v != 0,
            Self::Mask => v != 0 && (v & v.wrapping_add(1)) == 0,
            Self::BitWidth => v == u128::from(width),
            Self::LessThanWidth => v < u128::from(width),
            Self::AllOnes => v == wmask,
            Self::Exact(e) => v == (u128::from(e) & wmask),
        }
    }
}

/// Compile-time constant-folding expression permitted on rule RHS (`(@add #0 #1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum ConstFoldOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Dec,
    Ctz,
    Neg,
    Not,
}

impl ConstFoldOp {
    const fn is_unary(self) -> bool {
        matches!(self, Self::Dec | Self::Ctz | Self::Neg | Self::Not)
    }

    #[cfg(test)]
    const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::And => "and",
            Self::Or => "or",
            Self::Xor => "xor",
            Self::Dec => "dec",
            Self::Ctz => "ctz",
            Self::Neg => "neg",
            Self::Not => "not",
        }
    }

    const fn from_bytes(b: &[u8]) -> Option<Self> {
        if bytes_eq(b, b"add") {
            Some(Self::Add)
        } else if bytes_eq(b, b"sub") {
            Some(Self::Sub)
        } else if bytes_eq(b, b"mul") {
            Some(Self::Mul)
        } else if bytes_eq(b, b"and") {
            Some(Self::And)
        } else if bytes_eq(b, b"or") {
            Some(Self::Or)
        } else if bytes_eq(b, b"xor") {
            Some(Self::Xor)
        } else if bytes_eq(b, b"dec") {
            Some(Self::Dec)
        } else if bytes_eq(b, b"ctz") {
            Some(Self::Ctz)
        } else if bytes_eq(b, b"neg") {
            Some(Self::Neg)
        } else if bytes_eq(b, b"not") {
            Some(Self::Not)
        } else {
            None
        }
    }

    fn eval(self, a: u128, b: u128, width: u32) -> u128 {
        let m = width_mask(width);
        let ua = a & m;
        let ub = b & m;
        let r = match self {
            Self::Add => ua.wrapping_add(ub),
            Self::Sub => ua.wrapping_sub(ub),
            Self::Mul => ua.wrapping_mul(ub),
            Self::And => ua & ub,
            Self::Or => ua | ub,
            Self::Xor => ua ^ ub,
            Self::Dec => ua.wrapping_sub(1),
            Self::Ctz => u128::from(ua.trailing_zeros().min(width)),
            Self::Neg => ua.wrapping_neg(),
            Self::Not => !ua,
        };
        r & m
    }
}

/// Index into [`PatExpr::nodes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
struct PatIdx(u8);

/// One node in a pattern DAG (`lhs` or `rhs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PatNode {
    /// Wildcard SSA variable `?slot` (`0..MAX_VARS`). Repeated occurrences enforce equality.
    Var(u8),
    /// Pattern constant `#slot` (`0..MAX_CONSTS`) guarded by [`ConstPred`].
    Const { slot: u8, pred: ConstPred },
    /// Exact unsigned integer literal (masked to instruction bit width).
    Lit(u64),
    /// Width-polymorphic all-ones literal (`-1`, i.e. `width_mask(width)`).
    LitAllOnes,
    /// Operation node referencing `arity` (`1..=3`) child indices in `args`.
    Op { op: AirOpKind, args: [PatIdx; 3], arity: Arity },
    /// RHS-only constant fold over matched LHS constant slots.
    ConstFold { op: ConstFoldOp, lhs_slot: u8, rhs_slot: u8 },
}

/// Compact fixed-capacity pattern DAG valid in `const` and `#![no_std]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PatExpr {
    nodes: [PatNode; MAX_PAT_NODES],
    len: u8,
    root: PatIdx,
}

impl PatExpr {
    const fn empty() -> Self {
        Self { nodes: [PatNode::Lit(0); MAX_PAT_NODES], len: 0, root: PatIdx(0) }
    }

    const fn push(&mut self, node: PatNode) -> Option<PatIdx> {
        let idx = self.len;
        let Some(dest) = parser_slot(&mut self.nodes, byte_to_usize(idx)) else { return None };
        *dest = node;
        self.len += 1;
        Some(PatIdx(idx))
    }

    const fn active_nodes(&self) -> &[PatNode] {
        // Only push increments len, after obtaining the corresponding array slot.
        self.nodes.split_at(byte_to_usize(self.len)).0
    }

    const fn root_node(&self) -> Option<PatNode> {
        if self.root.0 >= self.len {
            return None;
        }
        let [root, ..] = self.active_nodes().split_at(byte_to_usize(self.root.0)).1 else { return None };
        Some(*root)
    }

    const fn has_trapping_op(&self) -> bool {
        let mut nodes = self.active_nodes();
        while let [node, tail @ ..] = nodes {
            if let PatNode::Op { op, .. } = *node {
                if op.may_trap() {
                    return true;
                }
            }
            nodes = tail;
        }
        false
    }
}

/// Target ISA bitmask for microarch-specific rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub(super) struct IsaMask(u8);

impl IsaMask {
    const AARCH64: Self = Self(1 << 0);
    const X86_64: Self = Self(1 << 1);
    const RISCV64: Self = Self(1 << 2);
    const ANY: Self = Self(0xFF);

    const fn matches(self, target: Self) -> bool {
        // A target-independent pass needs the rule to hold on every target.
        (self.0 & target.0) == target.0
    }
}

/// Soundness / microarch side condition required before a rule may fire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SideCond {
    None,
    NoSignedWrap,
    NoUnsignedWrap,
    Exact,
    InRange,
    Disjoint,
    WidthAtMost(u8),
    WidthAtLeast(u8),
    TargetIsa(IsaMask),
    NonZero(u8),
    NonNegative(u8),
}

/// Verification provenance carried by every [`DataRule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProofTag {
    /// Exhaustively checked at every allowed bit width up to `w <= 8`.
    ExhaustiveWidth(u8),
    /// Fast search-time `QF_BV` SMT filter result (awaiting Lean 4 zero-TCB certification).
    SmtVerified { solver_hash: u64 },
    /// Zero-TCB Lean 4 kernel theorem (`BlazeLir.BlazeAirRules.<name>`).
    LeanVerified { theorem: SmallStr<MAX_THEOREM_LEN> },
    /// Differential fuzzing only — NEVER admitted into production rule tables!
    DifferentialFuzz { cases: u32 },
}

/// Admission policy controlling which [`ProofTag`] variants are accepted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AdmissionPolicy {
    /// Production default: zero SMT TCB — ONLY `LeanVerified` or `ExhaustiveWidth(1..=8)`.
    ZeroTcbLeanDefault,
    /// Search-time preview: also permits `SmtVerified` (still unconditionally refuses `DifferentialFuzz`).
    #[cfg(test)]
    AllowSmtPreview,
}

impl ProofTag {
    fn certifies_width(&self, width: u32) -> bool {
        match *self {
            Self::LeanVerified { theorem } => !theorem.is_empty(),
            Self::ExhaustiveWidth(w) => width > 0 && width <= u32::from(w) && w <= MAX_EXHAUSTIVE_WIDTH,
            Self::SmtVerified { .. } | Self::DifferentialFuzz { .. } => false,
        }
    }

    const fn is_admitted(&self, policy: AdmissionPolicy) -> bool {
        match *self {
            Self::LeanVerified { theorem } => !theorem.is_empty(),
            Self::ExhaustiveWidth(w) => w >= 1 && w <= MAX_EXHAUSTIVE_WIDTH,
            Self::SmtVerified { .. } => match policy {
                AdmissionPolicy::ZeroTcbLeanDefault => false,
                #[cfg(test)]
                AdmissionPolicy::AllowSmtPreview => true,
            },
            Self::DifferentialFuzz { .. } => false,
        }
    }
}

/// One declarative E-Graph algebraic or target-specific rewrite rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DataRule {
    name: SmallStr<MAX_NAME_LEN>,
    lhs: PatExpr,
    rhs: PatExpr,
    conds: [SideCond; MAX_SIDE_CONDS],
    cond_len: u8,
    cost_delta_milli: i32,
    corpus_hits: u32,
    proof: ProofTag,
}

impl DataRule {
    const fn empty() -> Self {
        Self {
            name: SmallStr::empty(),
            lhs: PatExpr::empty(),
            rhs: PatExpr::empty(),
            conds: [SideCond::None; MAX_SIDE_CONDS],
            cond_len: 0,
            cost_delta_milli: 0,
            corpus_hits: 0,
            proof: ProofTag::DifferentialFuzz { cases: 0 },
        }
    }

    const fn cond_slice(&self) -> &[SideCond] {
        self.conds.split_at(byte_to_usize(self.cond_len)).0
    }
}

/// Fixed-capacity table of validated, admitted [`DataRule`]s.
#[derive(Clone, Copy)]
pub(super) struct RuleTable {
    rules: [DataRule; MAX_RULES],
    len: usize,
}

impl RuleTable {
    const fn empty() -> Self {
        Self { rules: [DataRule::empty(); MAX_RULES], len: 0 }
    }

    #[cfg(test)]
    const fn len(&self) -> usize {
        self.len
    }

    const fn as_slice(&self) -> &[DataRule] {
        self.rules.split_at(self.len).0
    }
}

/// Typed parse/validation error for `.blzrules` files.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RuleParseError {
    BadHeader { line: usize },
    BadFieldCount { line: usize },
    BadRulePrefix { line: usize },
    InvalidName { line: usize },
    MissingArrow { line: usize },
    InvalidPattern { line: usize },
    PatternTooLarge { line: usize },
    BadCond { line: usize },
    TooManyConds { line: usize },
    BadDelta { line: usize },
    BadHits { line: usize },
    BadProof { line: usize },
    UnverifiedRuleRejected { line: usize },
    UnboundRhsVar { line: usize },
    UnboundRhsConst { line: usize },
    UnverifiedTrapBehavior { line: usize },
    TooManyRules { line: usize },
}

impl fmt::Display for RuleParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

/// Compile-time parsed and zero-TCB verified shipped rule table (`rules.blzrules`).
pub(super) const SHIPPED_RULES: RuleTable = {
    let mut table = RuleTable::empty();
    let result = parse_rules_into(include_str!("rules.blzrules"), AdmissionPolicy::ZeroTcbLeanDefault, &mut table);
    assert!(
        !matches!(result, Err(RuleParseError::UnverifiedRuleRejected { .. })),
        "rules.blzrules contains a rule without zero-TCB proof certification"
    );
    assert!(
        !matches!(result, Err(RuleParseError::UnverifiedTrapBehavior { .. })),
        "rules.blzrules contains a rule with unverified trap behavior"
    );
    assert!(
        !matches!(result, Err(RuleParseError::UnboundRhsVar { .. })),
        "rules.blzrules contains a rule with an unbound RHS variable"
    );
    assert!(
        !matches!(result, Err(RuleParseError::UnboundRhsConst { .. })),
        "rules.blzrules contains a rule with an unbound RHS constant"
    );
    assert!(result.is_ok(), "rules.blzrules failed compile-time parse/validation");
    table
};

#[cfg(test)]
fn parse_rules(src: &str, policy: AdmissionPolicy) -> Result<RuleTable, RuleParseError> {
    let mut table = RuleTable::empty();
    parse_rules_into(src, policy, &mut table)?;
    Ok(table)
}

/// Parses and validates a `.blzrules` document under `policy`.
const fn parse_rules_into(
    src: &str,
    policy: AdmissionPolicy,
    table: &mut RuleTable,
) -> Result<(), RuleParseError> {
    let bytes = src.as_bytes();
    let mut pos = 0usize;
    let mut line_no = 0usize;
    let mut seen_version = false;

    while pos < bytes.len() {
        let start = pos;
        while pos < bytes.len() && !matches!(bytes.split_at(pos).1, [b'\n', ..]) {
            pos += 1;
        }
        let mut end = pos;
        if pos < bytes.len() {
            pos += 1;
        }
        if end > start && matches!(bytes.split_at(end).0, [.., b'\r']) {
            end -= 1;
        }
        line_no += 1;
        let line = trim_bytes(slice_range(bytes, start, end));
        if matches!(line, [] | [b'#', ..]) {
            continue;
        }
        if !seen_version {
            if !bytes_eq(line, b"version 1") {
                return Err(RuleParseError::BadHeader { line: line_no });
            }
            seen_version = true;
            continue;
        }
        let Some(dest) = parser_slot(&mut table.rules, table.len) else {
            return Err(RuleParseError::TooManyRules { line: line_no });
        };
        let rule = match parse_rule_line(line, line_no, policy) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        *dest = rule;
        table.len += 1;
    }

    if !seen_version {
        return Err(RuleParseError::BadHeader { line: 1 });
    }
    Ok(())
}

const fn parse_rule_line(
    line: &[u8],
    line_no: usize,
    policy: AdmissionPolicy,
) -> Result<DataRule, RuleParseError> {
    let mut parts: [&[u8]; 6] = [b""; 6];
    let mut part_idx = 0usize;
    let mut start = 0usize;
    let mut i = 0usize;
    while i <= line.len() {
        if matches!(line.split_at(i).1, [] | [b'|', ..]) {
            let Some(dest) = parser_slot(&mut parts, part_idx) else {
                return Err(RuleParseError::BadFieldCount { line: line_no });
            };
            *dest = trim_bytes(slice_range(line, start, i));
            part_idx += 1;
            start = i + 1;
        }
        i += 1;
    }
    if part_idx != 6 {
        return Err(RuleParseError::BadFieldCount { line: line_no });
    }

    let [header, rewrite, conditions, delta, hits, proof_field] = parts;
    // Field 0: `rule <name>`
    let Some(name_raw) = strip_prefix(header, b"rule ") else {
        return Err(RuleParseError::BadRulePrefix { line: line_no });
    };
    let name_bytes = trim_bytes(name_raw);
    if name_bytes.is_empty() {
        return Err(RuleParseError::InvalidName { line: line_no });
    }
    let Some(name) = SmallStr::<MAX_NAME_LEN>::from_bytes(name_bytes) else {
        return Err(RuleParseError::InvalidName { line: line_no });
    };

    // Field 1: `<lhs> => <rhs>`
    let Some(arrow) = find_subslice(rewrite, b"=>") else {
        return Err(RuleParseError::MissingArrow { line: line_no });
    };
    let lhs_bytes = trim_bytes(slice_range(rewrite, 0, arrow));
    let rhs_bytes = trim_bytes(slice_range(rewrite, arrow + 2, rewrite.len()));

    let lhs = match parse_pat_expr(lhs_bytes, false, line_no) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let rhs = match parse_pat_expr(rhs_bytes, true, line_no) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    // A bare variable binds the instruction itself, creating a cyclic replacement.
    if !matches!(lhs.root_node(), Some(PatNode::Op { .. })) {
        return Err(RuleParseError::InvalidPattern { line: line_no });
    }

    // Structural soundness checks: all RHS vars/consts must be bound by LHS;
    // these value-only proofs cannot justify adding, removing or changing a trap.
    let (lhs_vars, lhs_consts) = collect_bindings(&lhs);
    let (rhs_vars, rhs_consts) = collect_bindings(&rhs);
    if (rhs_vars & !lhs_vars) != 0 {
        return Err(RuleParseError::UnboundRhsVar { line: line_no });
    }
    if (rhs_consts & !lhs_consts) != 0 {
        return Err(RuleParseError::UnboundRhsConst { line: line_no });
    }
    if rhs.has_trapping_op() || lhs.has_trapping_op() {
        return Err(RuleParseError::UnverifiedTrapBehavior { line: line_no });
    }

    // Field 2: `cond=<none|c1,c2,...>`
    let Some(cond_val) = strip_prefix(conditions, b"cond=") else {
        return Err(RuleParseError::BadCond { line: line_no });
    };
    let (conds, cond_len) = match parse_conds(trim_bytes(cond_val), line_no) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };

    // Field 3: `delta=<i32>`
    let Some(delta_val) = strip_prefix(delta, b"delta=") else {
        return Err(RuleParseError::BadDelta { line: line_no });
    };
    let Some(cost_delta_milli) = parse_i32(trim_bytes(delta_val)) else {
        return Err(RuleParseError::BadDelta { line: line_no });
    };

    // Field 4: `hits=<u32>`
    let Some(hits_val) = strip_prefix(hits, b"hits=") else {
        return Err(RuleParseError::BadHits { line: line_no });
    };
    let Some(corpus_hits) = parse_u32(trim_bytes(hits_val)) else {
        return Err(RuleParseError::BadHits { line: line_no });
    };

    // Field 5: `proof=<tag>`
    let Some(proof_val) = strip_prefix(proof_field, b"proof=") else {
        return Err(RuleParseError::BadProof { line: line_no });
    };
    let proof = match parse_proof(trim_bytes(proof_val), line_no) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    if !proof.is_admitted(policy) {
        return Err(RuleParseError::UnverifiedRuleRejected { line: line_no });
    }

    Ok(DataRule { name, lhs, rhs, conds, cond_len, cost_delta_milli, corpus_hits, proof })
}

const fn collect_bindings(expr: &PatExpr) -> (u16, u16) {
    let mut vars = 0u16;
    let mut consts = 0u16;
    let mut nodes = expr.active_nodes();
    while let [node, tail @ ..] = nodes {
        match *node {
            PatNode::Var(v) => vars |= 1u16 << v,
            PatNode::Const { slot, .. } => consts |= 1u16 << slot,
            PatNode::ConstFold { op, lhs_slot, rhs_slot } => {
                consts |= 1u16 << lhs_slot;
                if !op.is_unary() {
                    consts |= 1u16 << rhs_slot;
                }
            }
            PatNode::Lit(_) | PatNode::LitAllOnes | PatNode::Op { .. } => {}
        }
        nodes = tail;
    }
    (vars, consts)
}

const fn parse_pat_expr(bytes: &[u8], is_rhs: bool, line_no: usize) -> Result<PatExpr, RuleParseError> {
    let mut expr = PatExpr::empty();
    let (root, next) = match parse_pat_node(bytes, 0, &mut expr, is_rhs, line_no) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let rest = skip_ws(bytes, next);
    if rest != bytes.len() {
        return Err(RuleParseError::InvalidPattern { line: line_no });
    }
    expr.root = root;
    Ok(expr)
}

const fn parse_pat_node(
    bytes: &[u8],
    pos: usize,
    expr: &mut PatExpr,
    is_rhs: bool,
    line_no: usize,
) -> Result<(PatIdx, usize), RuleParseError> {
    let pos = skip_ws(bytes, pos);
    if pos >= bytes.len() {
        return Err(RuleParseError::InvalidPattern { line: line_no });
    }
    if matches!(bytes.split_at(pos).1, [b'(', ..]) {
        let p = skip_ws(bytes, pos + 1);
        let (tok, mut cur) = read_atom(bytes, p);
        if tok.is_empty() {
            return Err(RuleParseError::InvalidPattern { line: line_no });
        }
        if matches!(tok, [b'@', ..]) {
            if !is_rhs {
                return Err(RuleParseError::InvalidPattern { line: line_no });
            }
            let Some(fold_op) = ConstFoldOp::from_bytes(slice_range(tok, 1, tok.len())) else {
                return Err(RuleParseError::InvalidPattern { line: line_no });
            };
            let p1 = skip_ws(bytes, cur);
            let (a_tok, c1) = read_atom(bytes, p1);
            let Some((lhs_slot, _)) = parse_const_atom(a_tok) else {
                return Err(RuleParseError::InvalidPattern { line: line_no });
            };
            let mut rhs_slot = 0u8;
            cur = c1;
            if !fold_op.is_unary() {
                let p2 = skip_ws(bytes, cur);
                let (b_tok, c2) = read_atom(bytes, p2);
                let Some((rs, _)) = parse_const_atom(b_tok) else {
                    return Err(RuleParseError::InvalidPattern { line: line_no });
                };
                rhs_slot = rs;
                cur = c2;
            }
            cur = skip_ws(bytes, cur);
            if cur >= bytes.len() || !matches!(bytes.split_at(cur).1, [b')', ..]) {
                return Err(RuleParseError::InvalidPattern { line: line_no });
            }
            let Some(idx) = expr.push(PatNode::ConstFold { op: fold_op, lhs_slot, rhs_slot }) else {
                return Err(RuleParseError::PatternTooLarge { line: line_no });
            };
            return Ok((idx, cur + 1));
        }

        let Some(op) = AirOpKind::from_bytes(tok) else {
            return Err(RuleParseError::InvalidPattern { line: line_no });
        };
        let arity = op.arity();
        let mut args = [PatIdx(0); 3];
        let mut k = 0usize;
        while k < arity.count() {
            let (child, next_cur) = match parse_pat_node(bytes, cur, expr, is_rhs, line_no) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let Some(dest) = parser_slot(&mut args, k) else {
                return Err(RuleParseError::InvalidPattern { line: line_no });
            };
            *dest = child;
            cur = next_cur;
            k += 1;
        }
        cur = skip_ws(bytes, cur);
        if cur >= bytes.len() || !matches!(bytes.split_at(cur).1, [b')', ..]) {
            return Err(RuleParseError::InvalidPattern { line: line_no });
        }
        let Some(idx) = expr.push(PatNode::Op { op, args, arity }) else {
            return Err(RuleParseError::PatternTooLarge { line: line_no });
        };
        return Ok((idx, cur + 1));
    }

    let (atom, next) = read_atom(bytes, pos);
    if atom.is_empty() {
        return Err(RuleParseError::InvalidPattern { line: line_no });
    }
    let node = if matches!(atom, [b'?', ..]) {
        let Some(slot) = parse_u8(slice_range(atom, 1, atom.len())) else {
            return Err(RuleParseError::InvalidPattern { line: line_no });
        };
        if byte_to_usize(slot) >= MAX_VARS {
            return Err(RuleParseError::InvalidPattern { line: line_no });
        }
        PatNode::Var(slot)
    } else if matches!(atom, [b'#', ..]) {
        let Some((slot, pred)) = parse_const_atom(atom) else {
            return Err(RuleParseError::InvalidPattern { line: line_no });
        };
        PatNode::Const { slot, pred }
    } else if bytes_eq(atom, b"-1") {
        PatNode::LitAllOnes
    } else if let Some(val) = parse_u64(atom) {
        PatNode::Lit(val)
    } else {
        return Err(RuleParseError::InvalidPattern { line: line_no });
    };
    let Some(idx) = expr.push(node) else {
        return Err(RuleParseError::PatternTooLarge { line: line_no });
    };
    Ok((idx, next))
}

const fn parse_const_atom(atom: &[u8]) -> Option<(u8, ConstPred)> {
    if atom.len() < 2 || !matches!(atom, [b'#', ..]) {
        return None;
    }
    let body = slice_range(atom, 1, atom.len());
    let colon = find_byte(body, b':');
    let (slot_bytes, pred) = match colon {
        None => (body, ConstPred::Any),
        Some(idx) => {
            let sb = slice_range(body, 0, idx);
            let pb = slice_range(body, idx + 1, body.len());
            let p = if bytes_eq(pb, b"any") {
                ConstPred::Any
            } else if bytes_eq(pb, b"pow2") {
                ConstPred::IsPowerOfTwo
            } else if bytes_eq(pb, b"nz") {
                ConstPred::NonZero
            } else if bytes_eq(pb, b"mask") {
                ConstPred::Mask
            } else if bytes_eq(pb, b"bitwidth") {
                ConstPred::BitWidth
            } else if bytes_eq(pb, b"ltw") {
                ConstPred::LessThanWidth
            } else if bytes_eq(pb, b"allones") {
                ConstPred::AllOnes
            } else if let Some(ex) = strip_prefix(pb, b"exact=") {
                match parse_u64(ex) {
                    Some(v) => ConstPred::Exact(v),
                    None => return None,
                }
            } else {
                return None;
            };
            (sb, p)
        }
    };
    let Some(slot) = parse_u8(slot_bytes) else {
        return None;
    };
    if byte_to_usize(slot) >= MAX_CONSTS {
        return None;
    }
    Some((slot, pred))
}

const fn parse_conds(
    raw: &[u8],
    line_no: usize,
) -> Result<([SideCond; MAX_SIDE_CONDS], u8), RuleParseError> {
    let mut out = [SideCond::None; MAX_SIDE_CONDS];
    if raw.is_empty() || bytes_eq(raw, b"none") {
        return Ok((out, 0));
    }
    let mut len = 0u8;
    let mut start = 0usize;
    let mut i = 0usize;
    while i <= raw.len() {
        if matches!(raw.split_at(i).1, [] | [b',', ..]) {
            let Some(dest) = parser_slot(&mut out, byte_to_usize(len)) else {
                return Err(RuleParseError::TooManyConds { line: line_no });
            };
            let tok = trim_bytes(slice_range(raw, start, i));
            let c = if bytes_eq(tok, b"nsw") {
                SideCond::NoSignedWrap
            } else if bytes_eq(tok, b"nuw") {
                SideCond::NoUnsignedWrap
            } else if bytes_eq(tok, b"exact") {
                SideCond::Exact
            } else if bytes_eq(tok, b"in_range") {
                SideCond::InRange
            } else if bytes_eq(tok, b"disjoint") {
                SideCond::Disjoint
            } else if let Some(w) = strip_prefix(tok, b"width<=") {
                match parse_u8(w) {
                    Some(v) if v > 0 => SideCond::WidthAtMost(v),
                    Some(_) | None => return Err(RuleParseError::BadCond { line: line_no }),
                }
            } else if let Some(w) = strip_prefix(tok, b"width>=") {
                match parse_u8(w) {
                    Some(v) if v > 0 => SideCond::WidthAtLeast(v),
                    Some(_) | None => return Err(RuleParseError::BadCond { line: line_no }),
                }
            } else if let Some(isa) = strip_prefix(tok, b"isa=") {
                let mask = if bytes_eq(isa, b"any") {
                    IsaMask::ANY
                } else if bytes_eq(isa, b"aarch64") {
                    IsaMask::AARCH64
                } else if bytes_eq(isa, b"x86_64") {
                    IsaMask::X86_64
                } else if bytes_eq(isa, b"riscv64") {
                    IsaMask::RISCV64
                } else {
                    return Err(RuleParseError::BadCond { line: line_no });
                };
                SideCond::TargetIsa(mask)
            } else if let Some(inner) = strip_prefix(tok, b"nonzero(?") {
                if inner.len() < 2 || !matches!(inner, [.., b')']) {
                    return Err(RuleParseError::BadCond { line: line_no });
                }
                match parse_u8(slice_range(inner, 0, inner.len() - 1)) {
                    Some(slot) if byte_to_usize(slot) < MAX_VARS => SideCond::NonZero(slot),
                    Some(_) | None => return Err(RuleParseError::BadCond { line: line_no }),
                }
            } else if let Some(inner) = strip_prefix(tok, b"nonneg(?") {
                if inner.len() < 2 || !matches!(inner, [.., b')']) {
                    return Err(RuleParseError::BadCond { line: line_no });
                }
                match parse_u8(slice_range(inner, 0, inner.len() - 1)) {
                    Some(slot) if byte_to_usize(slot) < MAX_VARS => SideCond::NonNegative(slot),
                    Some(_) | None => return Err(RuleParseError::BadCond { line: line_no }),
                }
            } else {
                return Err(RuleParseError::BadCond { line: line_no });
            };
            *dest = c;
            len += 1;
            start = i + 1;
        }
        i += 1;
    }
    Ok((out, len))
}

const fn parse_proof(raw: &[u8], line_no: usize) -> Result<ProofTag, RuleParseError> {
    if let Some(thm) = strip_prefix(raw, b"lean:") {
        if thm.is_empty() {
            return Err(RuleParseError::BadProof { line: line_no });
        }
        match SmallStr::<MAX_THEOREM_LEN>::from_bytes(thm) {
            Some(theorem) => Ok(ProofTag::LeanVerified { theorem }),
            None => Err(RuleParseError::BadProof { line: line_no }),
        }
    } else if let Some(w) = strip_prefix(raw, b"exhaustive:") {
        match parse_u8(w) {
            Some(bits) if bits >= 1 && bits <= MAX_EXHAUSTIVE_WIDTH => {
                Ok(ProofTag::ExhaustiveWidth(bits))
            }
            Some(_) | None => Err(RuleParseError::UnverifiedRuleRejected { line: line_no }),
        }
    } else if let Some(h) = strip_prefix(raw, b"smt:") {
        match parse_hex_u64(h) {
            Some(solver_hash) => Ok(ProofTag::SmtVerified { solver_hash }),
            None => Err(RuleParseError::BadProof { line: line_no }),
        }
    } else if let Some(c) = strip_prefix(raw, b"fuzz:") {
        match parse_u32(c) {
            Some(cases) => Ok(ProofTag::DifferentialFuzz { cases }),
            None => Err(RuleParseError::BadProof { line: line_no }),
        }
    } else {
        Err(RuleParseError::BadProof { line: line_no })
    }
}

// ---------------------------------------------------------------------------
// Deterministic Formatter (Round-Trip with `parse_rules`)
// ---------------------------------------------------------------------------

#[cfg(test)]
fn format_pat_expr(expr: &PatExpr, out: &mut impl fmt::Write) -> fmt::Result {
    format_pat_node(expr, expr.root, out)
}

#[cfg(test)]
fn format_pat_node(expr: &PatExpr, idx: PatIdx, out: &mut impl fmt::Write) -> fmt::Result {
    match expr.nodes[usize::from(idx.0)] {
        PatNode::Var(v) => write!(out, "?{v}"),
        PatNode::Const { slot, pred } => {
            write!(out, "#{slot}")?;
            match pred {
                ConstPred::Any => Ok(()),
                ConstPred::IsPowerOfTwo => out.write_str(":pow2"),
                ConstPred::NonZero => out.write_str(":nz"),
                ConstPred::Mask => out.write_str(":mask"),
                ConstPred::BitWidth => out.write_str(":bitwidth"),
                ConstPred::LessThanWidth => out.write_str(":ltw"),
                ConstPred::AllOnes => out.write_str(":allones"),
                ConstPred::Exact(v) => write!(out, ":exact={v}"),
            }
        }
        PatNode::Lit(v) => write!(out, "{v}"),
        PatNode::LitAllOnes => out.write_str("-1"),
        PatNode::Op { op, args, arity } => {
            write!(out, "({}", op.as_str())?;
            for &arg in &args[..arity.count()] {
                out.write_char(' ')?;
                format_pat_node(expr, arg, out)?;
            }
            out.write_char(')')
        }
        PatNode::ConstFold { op, lhs_slot, rhs_slot } => {
            if op.is_unary() {
                write!(out, "(@{} #{lhs_slot})", op.as_str())
            } else {
                write!(out, "(@{} #{lhs_slot} #{rhs_slot})", op.as_str())
            }
        }
    }
}

#[cfg(test)]
fn format_rule(rule: &DataRule, out: &mut impl fmt::Write) -> fmt::Result {
    write!(out, "rule {} | ", rule.name)?;
    format_pat_expr(&rule.lhs, out)?;
    out.write_str(" => ")?;
    format_pat_expr(&rule.rhs, out)?;
    out.write_str(" | cond=")?;
    if rule.cond_len == 0 {
        out.write_str("none")?;
    } else {
        for (idx, cond) in rule.cond_slice().iter().enumerate() {
            if idx > 0 {
                out.write_char(',')?;
            }
            match *cond {
                SideCond::None => out.write_str("none")?,
                SideCond::NoSignedWrap => out.write_str("nsw")?,
                SideCond::NoUnsignedWrap => out.write_str("nuw")?,
                SideCond::Exact => out.write_str("exact")?,
                SideCond::InRange => out.write_str("in_range")?,
                SideCond::Disjoint => out.write_str("disjoint")?,
                SideCond::WidthAtMost(w) => write!(out, "width<={w}")?,
                SideCond::WidthAtLeast(w) => write!(out, "width>={w}")?,
                SideCond::TargetIsa(m) => {
                    let s = if m == IsaMask::AARCH64 {
                        "aarch64"
                    } else if m == IsaMask::X86_64 {
                        "x86_64"
                    } else if m == IsaMask::RISCV64 {
                        "riscv64"
                    } else {
                        "any"
                    };
                    write!(out, "isa={s}")?;
                }
                SideCond::NonZero(v) => write!(out, "nonzero(?{v})")?,
                SideCond::NonNegative(v) => write!(out, "nonneg(?{v})")?,
            }
        }
    }
    write!(out, " | delta={} | hits={} | proof=", rule.cost_delta_milli, rule.corpus_hits)?;
    match rule.proof {
        ProofTag::LeanVerified { theorem } => write!(out, "lean:{theorem}"),
        ProofTag::ExhaustiveWidth(w) => write!(out, "exhaustive:{w}"),
        ProofTag::SmtVerified { solver_hash } => write!(out, "smt:{solver_hash:016x}"),
        ProofTag::DifferentialFuzz { cases } => write!(out, "fuzz:{cases}"),
    }
}

#[cfg(test)]
fn format_table(table: &RuleTable, out: &mut impl fmt::Write) -> fmt::Result {
    out.write_str("version 1\n\n")?;
    for rule in table.as_slice() {
        format_rule(rule, out)?;
        out.write_char('\n')?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Colored E-Graph Rule Matcher & LIR Materializer
// ---------------------------------------------------------------------------

/// Bound variable & constant slots captured when matching a rule's LHS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct MatchedRhs {
    expr: PatExpr,
    vars: [u32; MAX_VARS],
    consts: [u128; MAX_CONSTS],
}

impl MatchedRhs {
    /// Visit the SSA operands the replacement will actually emit, including repeated uses.
    pub(super) fn each_value(&self, mut f: impl FnMut(u32)) {
        for node in self.expr.active_nodes() {
            if let PatNode::Var(slot) = *node {
                if let Some(&value) = self.vars.get(usize::from(slot)) {
                    f(value);
                }
            }
        }
    }
}

/// Lowered rewrite action returned by [`match_first_rule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DataRuleMatch {
    Alias(u32),
    ConstInt(u128),
    BinaryWithConst { op: Op, lhs: u32, rhs_const: u128 },
    Emit(MatchedRhs),
}

/// Successful match of an admitted [`DataRule`] at an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct DataRuleHit {
    pub(super) outcome: DataRuleMatch,
    pub(super) used_color: bool,
}

/// Read-only environment provided by the LIR rewrite pass.
pub(super) trait RuleMatchEnv {
    fn resolve_alias(&self, v: u32) -> u32;
    fn resolve_const(&self, v: u32) -> (Option<(u128, u32)>, bool);
    fn vars_equal(&self, a: u32, b: u32) -> (bool, bool);
    fn is_nonzero(&self, v: u32) -> (bool, bool);
    fn is_nonnegative(&self, v: u32) -> (bool, bool);
    fn inspect_binconst(&self, v: u32) -> Option<(Op, u32, u128)>;
    fn target_isa(&self) -> IsaMask {
        IsaMask::ANY
    }
}

#[derive(Clone, Copy)]
struct Bindings {
    vars: [u32; MAX_VARS],
    var_set: u8,
    consts: [u128; MAX_CONSTS],
    const_set: u8,
    used_color: bool,
}

impl Bindings {
    const fn new() -> Self {
        Self {
            vars: [NONE_U32; MAX_VARS],
            var_set: 0,
            consts: [0; MAX_CONSTS],
            const_set: 0,
            used_color: false,
        }
    }
}

/// Matches the first admitted rule in `table` against `inst` in `view`.
pub(super) fn match_first_rule<E: RuleMatchEnv>(
    table: &RuleTable,
    view: View<'_>,
    inst: usize,
    env: &E,
) -> Option<DataRuleHit> {
    let Ok(inst_id) = u32::try_from(inst) else { return None };
    let ty = view.ty(Value(inst_id));
    if !ty.is_scalar() || !ty.is_int() {
        return None;
    }
    let width = ty.bits(view.head.ptr_bits);
    let root_op = AirOpKind::from_lir_op(view.op(inst))?;
    let root_flags = view.flags(inst);

    for rule in table.as_slice() {
        if !rule.proof.certifies_width(width) {
            continue;
        }
        // Fast root-op prefilter before touching operands or bindings.
        if let PatNode::Op { op, .. } = rule.lhs.root_node()? {
            if op != root_op {
                continue;
            }
        }
        let mut binds = Bindings::new();
        if !match_pat_at(
            &rule.lhs,
            rule.lhs.root,
            inst_id,
            ty,
            width,
            view,
            env,
            &mut binds,
            0,
        ) {
            continue;
        }
        if !check_side_conds(rule.cond_slice(), root_flags, width, env, &mut binds) {
            continue;
        }
        // Data rules use one bit width for every operand. The dedicated verified
        // select rules handle wide arms with an i1 condition.
        if width != 1 && rule.rhs.active_nodes().iter().any(|node| {
            matches!(node, PatNode::Op { op: AirOpKind::Select, .. })
        }) {
            continue;
        }
        let outcome = lower_rhs(&rule.rhs, &binds, width)?;
        return Some(DataRuleHit {
            outcome,
            used_color: binds.used_color,
        });
    }
    None
}

fn match_pat_at<E: RuleMatchEnv>(
    pat: &PatExpr,
    pidx: PatIdx,
    val: u32,
    expected_ty: Ty,
    width: u32,
    view: View<'_>,
    env: &E,
    binds: &mut Bindings,
    depth: u8,
) -> bool {
    if depth > 8 {
        return false;
    }
    let rv = env.resolve_alias(val);
    let vty = view.ty(Value(rv));
    if vty != expected_ty {
        return false;
    }
    let wmask = width_mask(width);

    let Some(&node) = pat.active_nodes().get(usize::from(pidx.0)) else { return false };
    match node {
        PatNode::Var(slot) => {
            let Some(bound) = binds.vars.get_mut(usize::from(slot)) else { return false };
            let bit = 1u8 << slot;
            if (binds.var_set & bit) != 0 {
                let prev = *bound;
                let (eq, col) = env.vars_equal(prev, rv);
                if eq {
                    binds.used_color |= col;
                    true
                } else {
                    false
                }
            } else {
                *bound = rv;
                binds.var_set |= bit;
                true
            }
        }
        PatNode::Const { slot, pred } => {
            let (c_opt, col) = env.resolve_const(rv);
            let Some((c, _)) = c_opt else {
                return false;
            };
            let masked = c & wmask;
            if !pred.check(masked, width) {
                return false;
            }
            let Some(bound) = binds.consts.get_mut(usize::from(slot)) else { return false };
            let bit = 1u8 << slot;
            if (binds.const_set & bit) != 0 {
                if *bound != masked {
                    return false;
                }
            } else {
                *bound = masked;
                binds.const_set |= bit;
            }
            binds.used_color |= col;
            true
        }
        PatNode::Lit(lit) => {
            let (c_opt, col) = env.resolve_const(rv);
            let Some((c, _)) = c_opt else {
                return false;
            };
            if (c & wmask) == (u128::from(lit) & wmask) {
                binds.used_color |= col;
                true
            } else {
                false
            }
        }
        PatNode::LitAllOnes => {
            let (c_opt, col) = env.resolve_const(rv);
            let Some((c, _)) = c_opt else {
                return false;
            };
            if (c & wmask) == wmask {
                binds.used_color |= col;
                true
            } else {
                false
            }
        }
        PatNode::ConstFold { .. } => false,
        PatNode::Op { op, args: [first, second, third], arity } => {
            // Check planned BinaryWithConst first so rules chain seamlessly.
            if arity == Arity::Binary {
                if let Some((bc_op, bc_lhs, bc_rhs_const)) = env.inspect_binconst(rv) {
                    if AirOpKind::from_lir_op(bc_op) == Some(op) {
                        let nodes = pat.active_nodes();
                        let Some(&left) = nodes.get(usize::from(first.0)) else { return false };
                        let Some(&right) = nodes.get(usize::from(second.0)) else { return false };
                        let saved = *binds;
                        if match_pat_at(
                            pat,
                            first,
                            bc_lhs,
                            expected_ty,
                            width,
                            view,
                            env,
                            binds,
                            depth + 1,
                        ) && match_const_pat(right, bc_rhs_const, width, binds)
                        {
                            return true;
                        }
                        *binds = saved;
                        if op.is_commutative() {
                            if match_const_pat(
                                left,
                                bc_rhs_const,
                                width,
                                binds,
                            ) && match_pat_at(
                                pat,
                                second,
                                bc_lhs,
                                expected_ty,
                                width,
                                view,
                                env,
                                binds,
                                depth + 1,
                            ) {
                                return true;
                            }
                            *binds = saved;
                        }
                        return false;
                    }
                }
            }

            let Ok(rv_idx) = usize::try_from(rv) else { return false };
            if AirOpKind::from_lir_op(view.op(rv_idx)) != Some(op) {
                return false;
            }
            let mut o = view.operands(rv_idx);
            match arity {
                Arity::Unary => {
                    let a = o.value().0;
                    match_pat_at(pat, first, a, expected_ty, width, view, env, binds, depth + 1)
                }
                Arity::Binary => {
                    let a = o.value().0;
                    let b = o.value().0;
                    let saved = *binds;
                    if match_pat_at(pat, first, a, expected_ty, width, view, env, binds, depth + 1)
                        && match_pat_at(
                            pat,
                            second,
                            b,
                            expected_ty,
                            width,
                            view,
                            env,
                            binds,
                            depth + 1,
                        )
                    {
                        return true;
                    }
                    *binds = saved;
                    if op.is_commutative() {
                        if match_pat_at(
                            pat,
                            first,
                            b,
                            expected_ty,
                            width,
                            view,
                            env,
                            binds,
                            depth + 1,
                        ) && match_pat_at(
                            pat,
                            second,
                            a,
                            expected_ty,
                            width,
                            view,
                            env,
                            binds,
                            depth + 1,
                        ) {
                            return true;
                        }
                        *binds = saved;
                    }
                    false
                }
                Arity::Ternary => {
                    // Select: cond has i1 type, true/false arms have expected_ty.
                    let c = o.value().0;
                    let t = o.value().0;
                    let f = o.value().0;
                    let saved = *binds;
                    if match_pat_at(pat, first, c, expected_ty, width, view, env, binds, depth + 1)
                        && match_pat_at(
                            pat,
                            second,
                            t,
                            expected_ty,
                            width,
                            view,
                            env,
                            binds,
                            depth + 1,
                        )
                        && match_pat_at(
                            pat,
                            third,
                            f,
                            expected_ty,
                            width,
                            view,
                            env,
                            binds,
                            depth + 1,
                        )
                    {
                        true
                    } else {
                        *binds = saved;
                        false
                    }
                }
            }
        }
    }
}

fn match_const_pat(node: PatNode, c: u128, width: u32, binds: &mut Bindings) -> bool {
    let wmask = width_mask(width);
    let masked = c & wmask;
    match node {
        PatNode::Const { slot, pred } => {
            if !pred.check(masked, width) {
                return false;
            }
            let Some(bound) = binds.consts.get_mut(usize::from(slot)) else { return false };
            let bit = 1u8 << slot;
            if (binds.const_set & bit) != 0 {
                *bound == masked
            } else {
                *bound = masked;
                binds.const_set |= bit;
                true
            }
        }
        PatNode::Lit(lit) => masked == (u128::from(lit) & wmask),
        PatNode::LitAllOnes => masked == wmask,
        PatNode::Var(_) | PatNode::Op { .. } | PatNode::ConstFold { .. } => false,
    }
}

fn check_side_conds<E: RuleMatchEnv>(
    conds: &[SideCond],
    root_flags: Flags,
    width: u32,
    env: &E,
    binds: &mut Bindings,
) -> bool {
    for &cond in conds {
        match cond {
            SideCond::None => {}
            SideCond::NoSignedWrap => {
                if !root_flags.contains(Flags::NSW) {
                    return false;
                }
            }
            SideCond::NoUnsignedWrap => {
                if !root_flags.contains(Flags::NUW) {
                    return false;
                }
            }
            SideCond::Exact => {
                if !root_flags.contains(Flags::EXACT) {
                    return false;
                }
            }
            SideCond::InRange => {
                if !root_flags.contains(Flags::IN_RANGE) {
                    return false;
                }
            }
            SideCond::Disjoint => {
                if !root_flags.contains(Flags::DISJOINT) {
                    return false;
                }
            }
            SideCond::WidthAtMost(max_w) => {
                if width > u32::from(max_w) {
                    return false;
                }
            }
            SideCond::WidthAtLeast(min_w) => {
                if width < u32::from(min_w) {
                    return false;
                }
            }
            SideCond::TargetIsa(mask) => {
                if !mask.matches(env.target_isa()) {
                    return false;
                }
            }
            SideCond::NonZero(slot) => {
                let Some(&value) = binds.vars.get(usize::from(slot)) else { return false };
                if (binds.var_set & (1u8 << slot)) == 0 {
                    return false;
                }
                let (ok, col) = env.is_nonzero(value);
                if !ok {
                    return false;
                }
                binds.used_color |= col;
            }
            SideCond::NonNegative(slot) => {
                let Some(&value) = binds.vars.get(usize::from(slot)) else { return false };
                if (binds.var_set & (1u8 << slot)) == 0 {
                    return false;
                }
                let (ok, col) = env.is_nonnegative(value);
                if !ok {
                    return false;
                }
                binds.used_color |= col;
            }
        }
    }
    true
}

fn eval_rhs_const(node: PatNode, binds: &Bindings, width: u32) -> Option<u128> {
    let wmask = width_mask(width);
    match node {
        PatNode::Lit(v) => Some(u128::from(v) & wmask),
        PatNode::LitAllOnes => Some(wmask),
        PatNode::Const { slot, .. } => Some(*binds.consts.get(usize::from(slot))? & wmask),
        PatNode::ConstFold { op, lhs_slot, rhs_slot } => {
            Some(op.eval(
                *binds.consts.get(usize::from(lhs_slot))?,
                *binds.consts.get(usize::from(rhs_slot))?,
                width,
            ))
        }
        PatNode::Var(_) | PatNode::Op { .. } => None,
    }
}

fn lower_rhs(rhs: &PatExpr, binds: &Bindings, width: u32) -> Option<DataRuleMatch> {
    match rhs.root_node()? {
        PatNode::Var(slot) => Some(DataRuleMatch::Alias(*binds.vars.get(usize::from(slot))?)),
        n @ (PatNode::Lit(_) | PatNode::LitAllOnes | PatNode::Const { .. } | PatNode::ConstFold { .. }) => {
            Some(DataRuleMatch::ConstInt(eval_rhs_const(n, binds, width)?))
        }
        PatNode::Op { op, args: [first, second, _], arity: Arity::Binary } => {
            if let (PatNode::Var(lhs_slot), Some(rc)) = (
                *rhs.active_nodes().get(usize::from(first.0))?,
                eval_rhs_const(*rhs.active_nodes().get(usize::from(second.0))?, binds, width),
            ) {
                return Some(DataRuleMatch::BinaryWithConst {
                    op: op.to_lir_op(),
                    lhs: *binds.vars.get(usize::from(lhs_slot))?,
                    rhs_const: rc,
                });
            }
            Some(DataRuleMatch::Emit(MatchedRhs {
                expr: *rhs,
                vars: binds.vars,
                consts: binds.consts,
            }))
        }
        PatNode::Op { .. } => Some(DataRuleMatch::Emit(MatchedRhs {
            expr: *rhs,
            vars: binds.vars,
            consts: binds.consts,
        })),
    }
}

/// Emits a general [`MatchedRhs`] DAG into `writer`, recording forward-value fixups.
pub(super) fn emit_matched_rhs(
    rhs: MatchedRhs,
    ty: Ty,
    loc: u32,
    writer: &mut FuncWriter<'_>,
    val_map: &[u32],
    resolve_alias: impl Fn(u32) -> u32,
    push_fixup: &mut impl FnMut(FixupSite, u32),
) -> Result<u32, super::RuleError> {
    let width = ty.bits(writer.ptr_bits());
    let wmask = width_mask(width);
    let mut emitted = [NONE_U32; MAX_PAT_NODES];
    let mut orig_var = [NONE_U32; MAX_PAT_NODES];

    let invalid = || super::RuleError::Malformed { pass: "rules", detail: "invalid RHS operand" };
    for (i, &node) in rhs.expr.active_nodes().iter().enumerate() {
        let value = match node {
            PatNode::Var(slot) => {
                let orig = resolve_alias(*rhs.vars.get(usize::from(slot)).ok_or_else(invalid)?);
                *orig_var.get_mut(i).ok_or_else(invalid)? = orig;
                let Ok(index) = usize::try_from(orig) else { return Err(invalid()) };
                *val_map.get(index).ok_or_else(invalid)?
            }
            PatNode::Lit(v) => {
                writer.iconst(ty, u128::from(v) & wmask, loc)?.0
            }
            PatNode::LitAllOnes => {
                writer.iconst(ty, wmask, loc)?.0
            }
            PatNode::Const { slot, .. } => {
                writer.iconst(ty, *rhs.consts.get(usize::from(slot)).ok_or_else(invalid)? & wmask, loc)?.0
            }
            PatNode::ConstFold { op, lhs_slot, rhs_slot } => {
                let c = op.eval(
                    *rhs.consts.get(usize::from(lhs_slot)).ok_or_else(invalid)?,
                    *rhs.consts.get(usize::from(rhs_slot)).ok_or_else(invalid)?,
                    width,
                );
                writer.iconst(ty, c, loc)?.0
            }
            PatNode::Op { op, args: [first, second, third], arity } => {
                // Children must precede their parent in the emitted DAG.
                let child = |idx: PatIdx| {
                    let index = usize::from(idx.0);
                    if index >= i {
                        return Err(invalid());
                    }
                    Ok((*emitted.get(index).ok_or_else(invalid)?, *orig_var.get(index).ok_or_else(invalid)?))
                };
                let lir_op = op.to_lir_op();
                match arity {
                    Arity::Unary => {
                        let (a_val, a_orig) = child(first)?;
                        let out_inst = writer.func.ops.len();
                        let v = writer.unary(lir_op, Flags::NONE, ty, Value(a_val), loc);
                        if a_val == NONE_U32 && a_orig != NONE_U32 {
                            push_fixup(FixupSite::Data(out_inst), a_orig);
                        }
                        v.0
                    }
                    Arity::Binary => {
                        let (a_val, a_orig) = child(first)?;
                        let (b_val, b_orig) = child(second)?;
                        let extra_pos = writer.func.extra.len();
                        let v = writer.binary(
                            lir_op,
                            Flags::NONE,
                            ty,
                            Value(a_val),
                            Value(b_val),
                            loc,
                        );
                        if a_val == NONE_U32 && a_orig != NONE_U32 {
                            push_fixup(FixupSite::Extra(extra_pos), a_orig);
                        }
                        if b_val == NONE_U32 && b_orig != NONE_U32 {
                            push_fixup(FixupSite::Extra(extra_pos + 1), b_orig);
                        }
                        v.0
                    }
                    Arity::Ternary => {
                        let (c_val, c_orig) = child(first)?;
                        let (t_val, t_orig) = child(second)?;
                        let (f_val, f_orig) = child(third)?;
                        let extra_pos = writer.func.extra.len();
                        let Ok(offset) = u32::try_from(extra_pos) else {
                            return Err(super::RuleError::Malformed {
                                pass: "rules",
                                detail: "select operand offset exceeds u32",
                            });
                        };
                        writer.func.extra.push(c_val);
                        writer.func.extra.push(t_val);
                        writer.func.extra.push(f_val);
                        let v = writer.push_raw(
                            Op::Select,
                            Flags::NONE,
                            ty,
                            offset,
                            0,
                            loc,
                        );
                        if c_val == NONE_U32 && c_orig != NONE_U32 {
                            push_fixup(FixupSite::Extra(extra_pos), c_orig);
                        }
                        if t_val == NONE_U32 && t_orig != NONE_U32 {
                            push_fixup(FixupSite::Extra(extra_pos + 1), t_orig);
                        }
                        if f_val == NONE_U32 && f_orig != NONE_U32 {
                            push_fixup(FixupSite::Extra(extra_pos + 2), f_orig);
                        }
                        v.0
                    }
                }
            }
        };
        *emitted.get_mut(i).ok_or_else(invalid)? = value;
    }

    emitted.get(usize::from(rhs.expr.root.0)).copied().ok_or_else(invalid)
}

// ---------------------------------------------------------------------------
// Zero-Dependency `const fn` Byte Slice Utilities
// ---------------------------------------------------------------------------

const fn slice_range(bytes: &[u8], start: usize, end: usize) -> &[u8] {
    let (_, tail) = bytes.split_at(start);
    tail.split_at(end - start).0
}

const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut left = a;
    let mut right = b;
    while let [x, rest @ ..] = left {
        let [y, tail @ ..] = right else { return false };
        if *x != *y {
            return false;
        }
        left = rest;
        right = tail;
    }
    true
}

const fn is_ws(b: u8) -> bool {
    b == b' ' || b == b'\t'
}

const fn trim_bytes(bytes: &[u8]) -> &[u8] {
    let mut rest = bytes.split_at(skip_ws(bytes, 0)).1;
    while let [head @ .., last] = rest {
        if !is_ws(*last) {
            break;
        }
        rest = head;
    }
    rest
}

const fn skip_ws(bytes: &[u8], mut pos: usize) -> usize {
    while let [byte, ..] = bytes.split_at(pos).1 {
        if !is_ws(*byte) {
            break;
        }
        pos += 1;
    }
    pos
}

const fn read_atom(bytes: &[u8], start: usize) -> (&[u8], usize) {
    let mut end = start;
    while let [byte, ..] = bytes.split_at(end).1 {
        if is_ws(*byte) || *byte == b'(' || *byte == b')' {
            break;
        }
        end += 1;
    }
    (slice_range(bytes, start, end), end)
}

const fn strip_prefix<'a>(bytes: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    if bytes.len() < prefix.len() {
        return None;
    }
    let (head, tail) = bytes.split_at(prefix.len());
    if bytes_eq(head, prefix) { Some(tail) } else { None }
}

const fn find_byte(bytes: &[u8], target: u8) -> Option<usize> {
    let mut i = 0;
    while let [byte, ..] = bytes.split_at(i).1 {
        if *byte == target {
            return Some(i);
        }
        i += 1;
    }
    None
}

const fn find_subslice(bytes: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || bytes.len() < needle.len() {
        return None;
    }
    let last = bytes.len() - needle.len();
    let mut i = 0;
    while i <= last {
        if bytes_eq(slice_range(bytes, i, i + needle.len()), needle) {
            return Some(i);
        }
        i += 1;
    }
    None
}

const fn parse_u64(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    let mut acc = 0u64;
    let mut rest = bytes;
    while let [digit, tail @ ..] = rest {
        let b = *digit;
        if b < b'0' || b > b'9' {
            return None;
        }
        let d = digit_value(b - b'0');
        let Some(mul) = acc.checked_mul(10) else {
            return None;
        };
        let Some(next) = mul.checked_add(d) else {
            return None;
        };
        acc = next;
        rest = tail;
    }
    Some(acc)
}

const fn parse_u32(bytes: &[u8]) -> Option<u32> {
    let Some(v) = parse_u64(bytes) else { return None };
    let [a, b, c, d, 0, 0, 0, 0] = v.to_le_bytes() else { return None };
    Some(u32::from_le_bytes([a, b, c, d]))
}

const fn parse_u8(bytes: &[u8]) -> Option<u8> {
    let Some(v) = parse_u64(bytes) else { return None };
    let [byte, 0, 0, 0, 0, 0, 0, 0] = v.to_le_bytes() else { return None };
    Some(byte)
}

const fn parse_i32(bytes: &[u8]) -> Option<i32> {
    if let [b'-', digits @ ..] = bytes {
        let Some(magnitude) = parse_u32(digits) else { return None };
        if magnitude > (1u32 << 31) {
            return None;
        }
        Some(i32::from_le_bytes(magnitude.wrapping_neg().to_le_bytes()))
    } else {
        let Some(value) = parse_u32(bytes) else { return None };
        if value >= (1u32 << 31) {
            return None;
        }
        Some(i32::from_le_bytes(value.to_le_bytes()))
    }
}

const fn parse_hex_u64(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() || bytes.len() > 16 {
        return None;
    }
    let mut acc = 0u64;
    let mut rest = bytes;
    while let [digit, tail @ ..] = rest {
        let byte = *digit;
        let d = if byte >= b'0' && byte <= b'9' {
            byte - b'0'
        } else if byte >= b'a' && byte <= b'f' {
            byte - b'a' + 10
        } else if byte >= b'A' && byte <= b'F' {
            byte - b'A' + 10
        } else {
            return None;
        };
        acc = (acc << 4) | digit_value(d);
        rest = tail;
    }
    Some(acc)
}

// ---------------------------------------------------------------------------
// Unit & DST Verification Tests (Zero `std`, Pure `blaze-own` + `blaze-sim`)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use core::fmt;

    use super::{
        AdmissionPolicy, ConstFoldOp, IsaMask, ProofTag, RuleMatchEnv, RuleParseError,
        SHIPPED_RULES, format_table, match_first_rule, parse_rules,
    };
    use crate::simplify::sound_tests::{must_ok, must_ok_msg};
    use crate::builder::{Builder, Param, Variadic};
    use crate::eval::{Outcome as LirOutcome, Val as LirVal, run_in as lir_run_in};
    use crate::func::{BlockKind, Conv};
    use crate::{Flags, IntCond, Op, Ty};
    use blaze_own::testing::heap;
    use blaze_sim::{Broken, Config, Tape};

    use super::super::{RuleFuel, apply_rules_owned as apply_rules};

    #[derive(Clone, Copy, Debug)]
    struct DataRuleMismatch(&'static str);

    impl fmt::Display for DataRuleMismatch {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(self.0)
        }
    }

    #[test]
    fn shipped_rules_are_zero_tcb_certified_and_round_trip() {
        let alloc = heap().alloc();
        assert_eq!(SHIPPED_RULES.len(), 24);
        for rule in SHIPPED_RULES.as_slice() {
            assert!(
                rule.proof.is_admitted(AdmissionPolicy::ZeroTcbLeanDefault),
                "shipped rule `{}` must carry zero-TCB proof certification",
                rule.name
            );
        }
        let mut writer = crate::simplify::cap_str_writer(alloc, 0);
        must_ok_msg(format_table(&SHIPPED_RULES, &mut writer), "format_table");
        let reparsed = must_ok_msg(
            parse_rules(writer.as_str(), AdmissionPolicy::ZeroTcbLeanDefault),
            "round-trip parse_rules",
        );
        assert_eq!(reparsed.len(), SHIPPED_RULES.len());
        for (a, b) in SHIPPED_RULES.as_slice().iter().zip(reparsed.as_slice()) {
            assert_eq!(a, b);
        }
        drop(writer);
    }

    #[test]
    fn admission_gate_rejects_unverified_and_ub_introducing_rules() {
        let cyclic = "version 1\nrule cycle | ?0 => (not ?0) | cond=none | delta=1 | hits=1 | proof=exhaustive:8\n";
        assert_eq!(
            parse_rules(cyclic, AdmissionPolicy::ZeroTcbLeanDefault).err(),
            Some(RuleParseError::InvalidPattern { line: 2 })
        );
        assert_eq!(ConstFoldOp::Ctz.eval(0, 0, 8), 8);
        let bounded = ProofTag::ExhaustiveWidth(8);
        assert!(bounded.certifies_width(8));
        assert!(!bounded.certifies_width(16));
        assert!(!ProofTag::ExhaustiveWidth(16).certifies_width(8));
        assert!(!IsaMask::AARCH64.matches(IsaMask::ANY));
        assert!(IsaMask::ANY.matches(IsaMask::AARCH64));
        let fuzz_doc = "version 1\nrule bad_fuzz | (add ?0 ?1) => (or ?0 ?1) | cond=none | delta=1000 | hits=10 | proof=fuzz:99999\n";
        assert_eq!(
            parse_rules(fuzz_doc, AdmissionPolicy::ZeroTcbLeanDefault).err(),
            Some(RuleParseError::UnverifiedRuleRejected { line: 2 })
        );
        assert_eq!(
            parse_rules(fuzz_doc, AdmissionPolicy::AllowSmtPreview).err(),
            Some(RuleParseError::UnverifiedRuleRejected { line: 2 })
        );

        let smt_doc = "version 1\nrule smt_only | (not (not ?0)) => ?0 | cond=none | delta=1000 | hits=10 | proof=smt:0123456789abcdef\n";
        assert_eq!(
            parse_rules(smt_doc, AdmissionPolicy::ZeroTcbLeanDefault).err(),
            Some(RuleParseError::UnverifiedRuleRejected { line: 2 })
        );
        assert!(parse_rules(smt_doc, AdmissionPolicy::AllowSmtPreview).is_ok());

        let trap_rhs = "version 1\nrule intro_div | (add ?0 ?1) => (udiv ?0 ?1) | cond=none | delta=100 | hits=1 | proof=exhaustive:8\n";
        let drop_trap = "version 1\nrule div_self | (udiv ?0 ?0) => 1 | cond=none | delta=100 | hits=1 | proof=exhaustive:8\n";
        let change_trap = "version 1\nrule swap_div | (udiv ?0 ?1) => (udiv ?1 ?0) | cond=none | delta=100 | hits=1 | proof=exhaustive:8\n";
        for rule in [trap_rhs, drop_trap, change_trap] {
            assert_eq!(
                parse_rules(rule, AdmissionPolicy::ZeroTcbLeanDefault).err(),
                Some(RuleParseError::UnverifiedTrapBehavior { line: 2 })
            );
        }

        let unbound_rhs = "version 1\nrule unbound | (not ?0) => ?1 | cond=none | delta=100 | hits=1 | proof=exhaustive:8\n";
        assert_eq!(
            parse_rules(unbound_rhs, AdmissionPolicy::ZeroTcbLeanDefault).err(),
            Some(RuleParseError::UnboundRhsVar { line: 2 })
        );

        let wide_exhaustive = "version 1\nrule too_wide | (not (not ?0)) => ?0 | cond=none | delta=100 | hits=1 | proof=exhaustive:16\n";
        assert_eq!(
            parse_rules(wide_exhaustive, AdmissionPolicy::ZeroTcbLeanDefault).err(),
            Some(RuleParseError::UnverifiedRuleRejected { line: 2 })
        );
    }

    #[test]
    fn side_cond_nsw_refuses_flagless_instruction() {
        struct SimpleEnv;
        impl RuleMatchEnv for SimpleEnv {
            fn resolve_alias(&self, v: u32) -> u32 {
                v
            }
            fn resolve_const(&self, _v: u32) -> (Option<(u128, u32)>, bool) {
                (None, false)
            }
            fn vars_equal(&self, a: u32, b: u32) -> (bool, bool) {
                (a == b, false)
            }
            fn is_nonzero(&self, _v: u32) -> (bool, bool) {
                (false, false)
            }
            fn is_nonnegative(&self, _v: u32) -> (bool, bool) {
                (false, false)
            }
            fn inspect_binconst(&self, _v: u32) -> Option<(Op, u32, u128)> {
                None
            }
        }

        let alloc = heap().alloc();
        let nsw_table = must_ok_msg(
            parse_rules(
                "version 1\nrule nsw_guard | (add ?0 ?1) => (or ?0 ?1) | cond=nsw | delta=1000 | hits=1 | proof=lean:BlazeLir.BlazeAirRules.add_and_xor_to_or\n",
                AdmissionPolicy::ZeroTcbLeanDefault,
            ),
            "parse nsw rule",
        );

        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let plain_add = b.binary(Op::Add, Flags::NONE, x, y);
        let nsw_add = b.binary(Op::Add, Flags::NSW, x, y);
        let res = b.binary(Op::Xor, Flags::NONE, plain_add, nsw_add);
        b.ret(&[res]);
        let func = must_ok_msg(b.finish_verified(), "valid func").into_func();

        assert!(
            match_first_rule(&nsw_table, func.view(), plain_add.index(), &SimpleEnv).is_none(),
            "nsw-guarded rule must NOT match flagless Op::Add"
        );
        assert!(
            match_first_rule(&nsw_table, func.view(), nsw_add.index(), &SimpleEnv).is_some(),
            "nsw-guarded rule must match Op::Add with Flags::NSW"
        );
    }

    #[test]
    fn egraph_fires_data_rule_add_and_xor_to_or_and_preserves_semantics() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let and_v = b.binary(Op::And, Flags::NONE, x, y);
        let xor_v = b.binary(Op::Xor, Flags::NONE, x, y);
        let sum_v = b.binary(Op::Add, Flags::NONE, and_v, xor_v);
        b.ret(&[sum_v]);
        let func = must_ok_msg(b.finish_verified(), "valid func").into_func();

        let out = must_ok_msg(apply_rules(func.view(), RuleFuel::default(), alloc), "apply_rules");
        assert!(out.changed, "DataRule add_and_xor_to_or must fire");
        assert!(out.stats.egraph_rewrites_applied >= 1);
        let has_or = (0..out.func.view().len()).any(|i| out.func.view().op(i) == Op::Or);
        assert!(has_or, "expected Op::Or emitted by DataRule add_and_xor_to_or");

        let cases: &[(u64, u64)] = &[
            (0, 0),
            (0, u64::MAX),
            (u64::MAX, u64::MAX),
            (0x5555_5555_5555_5555, 0xAAAA_AAAA_AAAA_AAAA),
            (0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_9ABC_DEF0),
            (u64::from_ne_bytes(i64::MIN.to_ne_bytes()), 1),
        ];
        for &(vx, vy) in cases {
            let args = [LirVal::Int(u128::from(vx)), LirVal::Int(u128::from(vy))];
            let before = must_ok_msg(lir_run_in(func.view(), &args, 10_000, alloc), "eval before");
            let after = must_ok_msg(lir_run_in(out.func.view(), &args, 10_000, alloc), "eval after");
            assert_eq!(before, after, "mismatch on ({vx:#x}, {vy:#x})");
            match after {
                LirOutcome::Returned(vals) => {
                    assert_eq!(vals[0], LirVal::Int(u128::from(vx | vy)));
                }
                other @ (LirOutcome::Trapped(_) | LirOutcome::Undefined { .. } | LirOutcome::OutOfFuel) => {
                    panic!("unexpected outcome: {other:?}")
                }
            }
        }
    }

    #[test]
    fn egraph_fires_data_rule_sub_add_cancel_and_demorgan() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let sub_v = b.binary(Op::Sub, Flags::NONE, x, y);
        let cancel_v = b.binary(Op::Add, Flags::NONE, sub_v, y);
        let nx = b.unary(Op::Not, Flags::NONE, cancel_v);
        let ny = b.unary(Op::Not, Flags::NONE, y);
        let nand = b.binary(Op::And, Flags::NONE, nx, ny);
        let res = b.unary(Op::Not, Flags::NONE, nand);
        b.ret(&[res]);
        let func = must_ok_msg(b.finish_verified(), "valid func").into_func();

        let out = must_ok_msg(apply_rules(func.view(), RuleFuel::default(), alloc), "apply_rules");
        assert!(out.changed);
        assert!(out.stats.egraph_rewrites_applied >= 2);

        let args = [LirVal::Int(0x1357_9BDF_2468_ACE0), LirVal::Int(0xF0F0_0F0F_AA55_55AA)];
        let before = must_ok_msg(lir_run_in(func.view(), &args, 10_000, alloc), "eval before");
        let after = must_ok_msg(lir_run_in(out.func.view(), &args, 10_000, alloc), "eval after");
        assert_eq!(before, after);
    }

    #[test]
    fn egraph_fires_data_rule_with_colored_branch_equality() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let then_b = b.create_block(BlockKind::Normal);
        let else_b = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let z = b.param(Ty::I64);
        let cmp = b.icmp(IntCond::Eq, x, y);
        b.br(Flags::NONE, cmp, (then_b, &[]), (else_b, &[]));
        b.begin(then_b);
        // Under branch color `x == y`, `(x & z) + (y ^ z)` matches `(add (and ?0 ?1) (xor ?0 ?1))`!
        let a = b.binary(Op::And, Flags::NONE, x, z);
        let c = b.binary(Op::Xor, Flags::NONE, y, z);
        let s = b.binary(Op::Add, Flags::NONE, a, c);
        b.ret(&[s]);
        b.begin(else_b);
        b.ret(&[z]);
        let func = must_ok_msg(b.finish_verified(), "valid func").into_func();

        let out = must_ok_msg(apply_rules(func.view(), RuleFuel::default(), alloc), "apply_rules");
        assert!(out.changed);
        assert!(out.stats.colored_branch_facts_used >= 1, "expected colored equality to enable DataRule");
        let args_eq = [LirVal::Int(0xCAFE), LirVal::Int(0xCAFE), LirVal::Int(0x1234)];
        assert_eq!(
            must_ok(lir_run_in(func.view(), &args_eq, 10_000, alloc)),
            must_ok(lir_run_in(out.func.view(), &args_eq, 10_000, alloc))
        );
    }

    #[test]
    fn dst_data_rules_preserve_exact_semantics_across_seeds() {
        let alloc = heap().alloc();
        blaze_sim::check(Config::cases(32), |tape: &Tape| -> Result<(), Broken<DataRuleMismatch>> {
            let mut b = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let choice = tape.below(6, "data_rule_family");
            let res = match choice {
                0 => {
                    let a = b.binary(Op::And, Flags::NONE, x, y);
                    let c = b.binary(Op::Xor, Flags::NONE, x, y);
                    b.binary(Op::Add, Flags::NONE, a, c)
                }
                1 => {
                    let o = b.binary(Op::Or, Flags::NONE, x, y);
                    let c = b.binary(Op::Xor, Flags::NONE, x, y);
                    b.binary(Op::Sub, Flags::NONE, o, c)
                }
                2 => {
                    let o = b.binary(Op::Or, Flags::NONE, x, y);
                    let a = b.binary(Op::And, Flags::NONE, x, y);
                    b.binary(Op::Add, Flags::NONE, o, a)
                }
                3 => {
                    let a = b.binary(Op::And, Flags::NONE, x, y);
                    b.binary(Op::Sub, Flags::NONE, x, a)
                }
                4 => {
                    let nx = b.unary(Op::Not, Flags::NONE, x);
                    let a = b.binary(Op::And, Flags::NONE, nx, y);
                    b.binary(Op::Or, Flags::NONE, x, a)
                }
                5.. => {
                    let ny = b.unary(Op::Neg, Flags::NONE, y);
                    b.binary(Op::Sub, Flags::NONE, x, ny)
                }
            };
            b.ret(&[res]);
            let func = must_ok_msg(b.finish_verified(), "valid dst func").into_func();
            let Ok(out) = apply_rules(func.view(), RuleFuel::default(), alloc) else {
                return Err(Broken::Oracle(DataRuleMismatch("apply_rules failed")));
            };
            if out.stats.egraph_rewrites_applied == 0 {
                return Err(Broken::Oracle(DataRuleMismatch("expected DataRule rewrite to fire")));
            }
            let vx = tape.int_in(0u64..=u64::MAX, "x");
            let vy = tape.int_in(0u64..=u64::MAX, "y");
            let args = [LirVal::Int(u128::from(vx)), LirVal::Int(u128::from(vy))];
            let Ok(before) = lir_run_in(func.view(), &args, 10_000, alloc) else {
                return Err(Broken::Oracle(DataRuleMismatch("eval before failed")));
            };
            let Ok(after) = lir_run_in(out.func.view(), &args, 10_000, alloc) else {
                return Err(Broken::Oracle(DataRuleMismatch("eval after failed")));
            };
            if before != after {
                return Err(Broken::Oracle(DataRuleMismatch(
                    "DataRule changed observable LIR output",
                )));
            }
            Ok(())
        });
    }
}
