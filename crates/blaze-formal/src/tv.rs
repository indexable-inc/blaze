//! Per-pass symbolic Translation Validation & UB-refinement checker over a compact SSA/CFG IR
//! plus Rule-74 [`ValidatedTransformProof`].
//!
//! Validates compiler optimizations (algebraic identities, strength reduction, GVN, safe LICM,
//! DCE, constant folding, dead-branch elimination) under exact two's-complement `i64` semantics
//! and Poison/UB refinement:
//!
//! - `source_ub => target_may_do_anything`
//! - `!source_ub => !target_ub && target_value == source_value`
//!
//! Every accepted rewrite emits a BLAKE3-sealed [`ValidatedTransformProof`] so optimizer passes
//! leave the trusted computing base (TCB).

#![blaze::sans_io]

use core::num::NonZeroU32;

use blaze_blake3::Hasher;
use blaze_own::cap::{BTreeMap, CompactVec};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_text::{Put, Show, Writes};

use crate::error::ProofDigest;
use crate::plant::FormalPlant;

const DOMAIN_TV_IR: &str = "blaze-formal v2 tv-ir";
const DOMAIN_TV_PROOF: &str = "blaze-formal v2 tv-validated-transform";

/// Maximum symbolic branch depth explored in a CFG (rule 18 bounded-progress).
pub const MAX_CFG_DEPTH: u16 = 32;

// Depth alone permits billions of paths through a small DAG. Charge the shared
// budget for block visits, instructions, normalization and implication work.
const MAX_SYMBOLIC_WORK: usize = 1 << 20;

/// SSA value index inside a [`FuncIr`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct ValId(pub u16);

/// Basic block index inside a [`FuncIr`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct BlockId(pub u16);

/// Pure and UB-bearing SSA operations over signed 64-bit integers (`0` = false, nonzero = true).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IrOp {
    /// Function parameter `idx` (`0..param_count`).
    Param(u16),
    /// 64-bit signed integer constant.
    Const(i64),
    /// Wrapping two's-complement addition (`a.wrapping_add(b)`).
    Add(ValId, ValId),
    /// Signed no-wrap addition (UB/Poison if signed `i64` overflows).
    AddNsw(ValId, ValId),
    /// Wrapping two's-complement subtraction (`a.wrapping_sub(b)`).
    Sub(ValId, ValId),
    /// Signed no-wrap subtraction (UB/Poison if signed `i64` overflows).
    SubNsw(ValId, ValId),
    /// Wrapping two's-complement multiplication (`a.wrapping_mul(b)`).
    Mul(ValId, ValId),
    /// Signed no-wrap multiplication (UB/Poison if signed `i64` overflows).
    MulNsw(ValId, ValId),
    /// Signed integer division (UB/Poison if `rhs == 0` or `(lhs == i64::MIN && rhs == -1)`).
    SDiv(ValId, ValId),
    /// Shift left (UB/Poison if `rhs < 0 || rhs >= 64`).
    Shl(ValId, ValId),
    /// Arithmetic shift right (UB/Poison if `rhs < 0 || rhs >= 64`).
    AShr(ValId, ValId),
    /// Bitwise AND.
    BitAnd(ValId, ValId),
    /// Bitwise OR.
    BitOr(ValId, ValId),
    /// Bitwise XOR.
    BitXor(ValId, ValId),
    /// Signed less-than comparison (`1` if `a < b`, else `0`).
    CmpLt(ValId, ValId),
    /// Equality comparison (`1` if `a == b`, else `0`).
    CmpEq(ValId, ValId),
    /// Pure conditional selection: if `cond != 0` then `then_val` else `else_val`.
    Select { cond: ValId, then_val: ValId, else_val: ValId },
    /// Assumption: UB/Poison if `val == 0`, otherwise evaluates to `val`.
    AssumeNonZero(ValId),
}

/// Basic-block terminator in [`FuncIr`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Terminator {
    /// Returns the SSA value `val`.
    Return(ValId),
    /// Unconditional jump to `target`.
    Jump(BlockId),
    /// Conditional branch: if `cond != 0` jump to `then_bb`, else `else_bb`.
    Branch { cond: ValId, then_bb: BlockId, else_bb: BlockId },
}

/// One basic block referencing a contiguous range `inst_start..inst_start + inst_len` in `FuncIr::insts`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct IrBlock {
    pub inst_start: u16,
    pub inst_len: u16,
    pub term: Terminator,
}

/// Compact SSA/CFG function IR borrowed with zero stored allocators.
///
/// Block ranges partition the instructions. Instruction `i` defines `ValId(i)`.
/// Every operand referenced inside block `b` must be defined
/// strictly earlier along the execution path reaching `b`.
#[derive(Clone, Copy, Debug)]
pub struct FuncIr<'a> {
    pub param_count: u16,
    pub insts: &'a [IrOp],
    pub blocks: &'a [IrBlock],
    pub entry: BlockId,
}

/// Concrete evaluation outcome of [`eval_ir`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EvalOutcome {
    /// Defined execution returning a 64-bit integer value.
    Value(i64),
    /// Undefined behavior / Poison triggered along the executed path.
    Ub,
    /// Malformed IR or step limit exceeded.
    Invalid,
}

/// Rule-74 proof token witnessing that `after` refines `before` under exact integer + UB semantics.
///
/// Private fields prevent forging outside [`validate_transform`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ValidatedTransformProof {
    before_digest: ProofDigest,
    after_digest: ProofDigest,
    proof_digest: ProofDigest,
}

impl ValidatedTransformProof {
    /// BLAKE3 digest of the canonical source IR (`before`).
    #[inline]
    pub const fn before_digest(self) -> ProofDigest {
        self.before_digest
    }

    /// BLAKE3 digest of the canonical target IR (`after`).
    #[inline]
    pub const fn after_digest(self) -> ProofDigest {
        self.after_digest
    }

    /// BLAKE3 seal binding both digests to the validated refinement verdict.
    #[inline]
    pub const fn proof_digest(self) -> ProofDigest {
        self.proof_digest
    }
}

/// Why [`validate_transform`] refused a compiler transformation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TvRejection {
    /// `before` and `after` have different parameter arities.
    ArityMismatch { before: u16, after: u16 },
    /// Malformed block, terminator, or out-of-range SSA value reference.
    InvalidIr,
    /// CFG path depth or aggregate symbolic work limit exceeded.
    DepthExceeded,
    /// Target can trigger UB/Poison on an input where source is defined.
    IntroducedUb,
    /// Target computes a different value than source on defined inputs.
    ValueMismatch,
    /// Allocator refused memory.
    AllocFailure,
}

impl Show for TvRejection {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            TvRejection::ArityMismatch { before, after } => {
                out.str("IR arity mismatch (").int(before).str(" vs ").int(after).byte(b')');
            }
            TvRejection::InvalidIr => {
                out.str("malformed SSA/CFG IR");
            }
            TvRejection::DepthExceeded => {
                out.str("symbolic validation depth or work limit exceeded");
            }
            TvRejection::IntroducedUb => {
                out.str("transformation introduced UB/Poison on defined inputs");
            }
            TvRejection::ValueMismatch => {
                out.str("transformation changed return value on defined inputs");
            }
            TvRejection::AllocFailure => {
                out.str("allocator refused memory");
            }
        }
    }
}

/// Hash-consed symbolic expression id inside [`SymPool`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct SymId(NonZeroU32);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Option<SymId>>() == 4);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum SymNode {
    Param(u16),
    Const(i64),
    /// Interned conjunction. Only guard links reference this variant.
    Guard { parent: Option<SymId>, cond: SymId, nonzero: bool },
    Add(SymId, SymId),
    Mul(SymId, SymId),
    SDiv(SymId, SymId),
    Shl(SymId, SymId),
    AShr(SymId, SymId),
    BitAnd(SymId, SymId),
    BitOr(SymId, SymId),
    BitXor(SymId, SymId),
    CmpLt(SymId, SymId),
    CmpEq(SymId, SymId),
    Select { cond: SymId, then_val: SymId, else_val: SymId },
}

/// Canonical UB precondition required to avoid Poison/UB on a path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum UbPred {
    /// Unconditional UB (e.g. division by constant 0, constant signed overflow, shift >= 64).
    AlwaysUb,
    /// `lhs + rhs` does not overflow signed `i64` (operands sorted: `lhs <= rhs`).
    NoSignedAddOverflow(SymId, SymId),
    /// `lhs - rhs` does not overflow signed `i64`.
    NoSignedSubOverflow(SymId, SymId),
    /// `lhs * rhs` does not overflow signed `i64` (operands sorted: `lhs <= rhs`).
    NoSignedMulOverflow(SymId, SymId),
    /// `rhs != 0 && !(lhs == i64::MIN && rhs == -1)`.
    DivSafe(SymId, SymId),
    /// `0 <= shift < 64`.
    ShiftInRange(SymId),
    /// `val != 0`.
    NonZero(SymId),
}

/// Path-guarded UB obligation: active only when all `guard` literals hold.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct GuardedUb {
    pred: UbPred,
    guard: Option<SymId>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<GuardedUb>() == 16);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SymNode>() == 16);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LinearTerm {
    coeff: i64,
    base: SymId,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<LinearTerm>() == 16);

#[blaze::linear]
struct SymPool {
    nodes: CompactVec<SymNode>,
    ids: BTreeMap<SymNode, SymId>,
    remaining: usize,
}

impl SymPool {
    fn new() -> SymPool {
        SymPool { nodes: CompactVec::new(), ids: BTreeMap::new(), remaining: MAX_SYMBOLIC_WORK }
    }

    fn charge(&mut self, amount: usize) -> Result<(), TvRejection> {
        self.remaining = self.remaining.checked_sub(amount).ok_or(TvRejection::DepthExceeded)?;
        Ok(())
    }

    fn literal(&mut self, mut guard: Option<SymId>, key: SymId) -> Result<Option<bool>, TvRejection> {
        while let Some(id) = guard {
            self.charge(1)?;
            let Some(SymNode::Guard { parent, cond, nonzero }) = self.get(id) else {
                return Err(TvRejection::InvalidIr);
            };
            if cond == key {
                return Ok(Some(nonzero));
            }
            guard = parent;
        }
        Ok(None)
    }

    /// A source obligation applies whenever the target path contains all its literals.
    fn covers(&mut self, mut src: Option<SymId>, dst: Option<SymId>) -> Result<bool, TvRejection> {
        while let Some(id) = src {
            if src == dst {
                return Ok(true);
            }
            self.charge(1)?;
            let Some(SymNode::Guard { parent, cond, nonzero }) = self.get(id) else {
                return Err(TvRejection::InvalidIr);
            };
            if self.literal(dst, cond)? != Some(nonzero) {
                return Ok(false);
            }
            src = parent;
        }
        Ok(true)
    }

    fn get(&self, id: SymId) -> Option<SymNode> {
        let Ok(idx) = usize::try_from(id.0.get() - 1) else { return None };
        self.nodes.as_slice().get(idx).copied()
    }

    fn intern(
        &mut self,
        node: SymNode,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        self.charge(1)?;
        if let Some(&id) = self.ids.get(&node) {
            return Ok(id);
        }
        self.nodes.try_push(node).map_err(|_| TvRejection::AllocFailure)?;
        // One-based IDs leave zero for unassigned SSA slots and absent guards.
        let end = u32::try_from(self.nodes.len()).map_err(|_| TvRejection::DepthExceeded)?;
        let id = SymId(NonZeroU32::new(end).ok_or(TvRejection::DepthExceeded)?);
        if self.ids.try_insert(node, id).map_err(|_| TvRejection::AllocFailure)?.is_some() {
            return Err(TvRejection::InvalidIr);
        }
        Ok(id)
    }

    fn mk_const(
        &mut self,
        v: i64,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        self.intern(SymNode::Const(v))
    }

    fn as_const(&self, id: SymId) -> Option<i64> {
        let SymNode::Const(v) = self.get(id)? else { return None };
        Some(v)
    }

    fn shift(&self, id: SymId) -> Option<i64> {
        let shift = self.as_const(id)?;
        if !(0..64).contains(&shift) {
            return None;
        }
        Some(shift)
    }

    /// Collects `id` into an additive linear combination `const_part + sum(coeff_i * base_i)`.
    fn collect_linear(
        &mut self,
        id: SymId,
        scale: i64,
        const_acc: &mut i64,
        terms: &mut CompactVec<LinearTerm>,
        depth: u16,
    ) -> Result<(), TvRejection> using alloc: Alloc<'_> {
        if depth >= MAX_CFG_DEPTH {
            return Err(TvRejection::DepthExceeded);
        }
        self.charge(1 + terms.len())?;
        if scale == 0 {
            return Ok(());
        }
        match self.get(id) {
            Some(SymNode::Const(c)) => {
                *const_acc = const_acc.wrapping_add(c.wrapping_mul(scale));
                Ok(())
            }
            Some(SymNode::Add(a, b)) => {
                self.collect_linear(a, scale, const_acc, terms, depth + 1)?;
                self.collect_linear(b, scale, const_acc, terms, depth + 1)
            }
            Some(SymNode::Mul(a, b)) => {
                if let Some(c) = self.as_const(a) {
                    self.collect_linear(b, scale.wrapping_mul(c), const_acc, terms, depth + 1)
                } else if let Some(c) = self.as_const(b) {
                    self.collect_linear(a, scale.wrapping_mul(c), const_acc, terms, depth + 1)
                } else {
                    add_linear_term(terms, id, scale)
                }
            }
            Some(SymNode::Shl(a, b)) => {
                if let Some(sh) = self.shift(b) {
                    let factor = 1i64 << sh;
                    return self.collect_linear(
                        a,
                        scale.wrapping_mul(factor),
                        const_acc,
                        terms,
                        depth + 1,
                    );
                }
                add_linear_term(terms, id, scale)
            }
            None | Some(SymNode::Guard { .. }) => Err(TvRejection::InvalidIr),
            Some(
                SymNode::Param(_)
                | SymNode::SDiv(..)
                | SymNode::AShr(..)
                | SymNode::BitAnd(..)
                | SymNode::BitOr(..)
                | SymNode::BitXor(..)
                | SymNode::CmpLt(..)
                | SymNode::CmpEq(..)
                | SymNode::Select { .. },
            ) => add_linear_term(terms, id, scale),
        }
    }

    fn build_linear(
        &mut self,
        const_part: i64,
        terms: &mut CompactVec<LinearTerm>,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        terms.sort_unstable_by(|a, b| a.base.cmp(&b.base));
        let mut acc: Option<SymId> = None;
        let len = terms.len();
        let mut i = 0usize;
        while i < len {
            let t = terms.as_slice().get(i).copied().ok_or(TvRejection::InvalidIr)?;
            if t.coeff != 0 {
                let scaled = if t.coeff == 1 {
                    t.base
                } else {
                    let c_id = self.mk_const(t.coeff)?;
                    self.intern(SymNode::Mul(c_id, t.base))?
                };
                acc = Some(match acc {
                    None => scaled,
                    Some(prev) => self.intern(SymNode::Add(prev, scaled))?,
                });
            }
            i += 1;
        }
        match (acc, const_part) {
            (None, c) => self.mk_const(c),
            (Some(expr), 0) => Ok(expr),
            (Some(expr), c) => {
                let c_id = self.mk_const(c)?;
                self.intern(SymNode::Add(expr, c_id))
            }
        }
    }

    fn mk_add(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x.wrapping_add(y));
        }
        let mut const_acc = 0i64;
        let mut terms = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<LinearTerm>| v.drop_with(alloc),
        );
        self.collect_linear(a, 1, &mut const_acc, &mut terms, 0)?;
        self.collect_linear(b, 1, &mut const_acc, &mut terms, 0)?;
        self.build_linear(const_acc, &mut terms)
    }

    fn mk_sub(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if a == b {
            return self.mk_const(0);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x.wrapping_sub(y));
        }
        let mut const_acc = 0i64;
        let mut terms = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<LinearTerm>| v.drop_with(alloc),
        );
        self.collect_linear(a, 1, &mut const_acc, &mut terms, 0)?;
        self.collect_linear(b, -1, &mut const_acc, &mut terms, 0)?;
        self.build_linear(const_acc, &mut terms)
    }

    fn mk_mul(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x.wrapping_mul(y));
        }
        if self.as_const(a) == Some(0) || self.as_const(b) == Some(0) {
            return self.mk_const(0);
        }
        if self.as_const(a) == Some(1) {
            return Ok(b);
        }
        if self.as_const(b) == Some(1) {
            return Ok(a);
        }
        // Distribute constant factor through linear combinations so `2 * (x + 1)` == `(x << 1) + 2`.
        if let Some(c) = self.as_const(a) {
            let mut const_acc = 0i64;
            let mut terms = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<LinearTerm>| v.drop_with(alloc),
            );
            self.collect_linear(b, c, &mut const_acc, &mut terms, 0)?;
            return self.build_linear(const_acc, &mut terms);
        }
        if let Some(c) = self.as_const(b) {
            let mut const_acc = 0i64;
            let mut terms = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<LinearTerm>| v.drop_with(alloc),
            );
            self.collect_linear(a, c, &mut const_acc, &mut terms, 0)?;
            return self.build_linear(const_acc, &mut terms);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::Mul(lo, hi))
    }

    fn mk_shl(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if let Some(sh) = self.shift(b) {
            // Canonicalize `a << k` to `a * (1 << k)` so strength reduction `x * 8 <-> x << 3`
            // and `(x << 1) + x <-> x * 3` normalize to identical canonical forms!
            let factor = 1i64 << sh;
            let f_id = self.mk_const(factor)?;
            return self.mk_mul(a, f_id);
        }
        self.intern(SymNode::Shl(a, b))
    }

    fn mk_ashr(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if let (Some(x), Some(sh)) = (self.as_const(a), self.shift(b)) {
            return self.mk_const(x >> sh);
        }
        if self.as_const(b) == Some(0) {
            return Ok(a);
        }
        self.intern(SymNode::AShr(a, b))
    }

    fn mk_sdiv(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if self.as_const(b) == Some(1) {
            return Ok(a);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            if let Some(q) = x.checked_div(y) {
                return self.mk_const(q);
            }
        }
        self.intern(SymNode::SDiv(a, b))
    }

    fn mk_bitand(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if a == b {
            return Ok(a);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x & y);
        }
        if self.as_const(a) == Some(0) || self.as_const(b) == Some(0) {
            return self.mk_const(0);
        }
        if self.as_const(a) == Some(-1) {
            return Ok(b);
        }
        if self.as_const(b) == Some(-1) {
            return Ok(a);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::BitAnd(lo, hi))
    }

    fn mk_bitor(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if a == b {
            return Ok(a);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x | y);
        }
        if self.as_const(a) == Some(-1) || self.as_const(b) == Some(-1) {
            return self.mk_const(-1);
        }
        if self.as_const(a) == Some(0) {
            return Ok(b);
        }
        if self.as_const(b) == Some(0) {
            return Ok(a);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::BitOr(lo, hi))
    }

    fn mk_bitxor(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if a == b {
            return self.mk_const(0);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x ^ y);
        }
        if self.as_const(a) == Some(0) {
            return Ok(b);
        }
        if self.as_const(b) == Some(0) {
            return Ok(a);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::BitXor(lo, hi))
    }

    fn mk_cmplt(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if a == b {
            return self.mk_const(0);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(if x < y { 1 } else { 0 });
        }
        self.intern(SymNode::CmpLt(a, b))
    }

    fn mk_cmpeq(
        &mut self,
        a: SymId,
        b: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if a == b {
            return self.mk_const(1);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(if x == y { 1 } else { 0 });
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::CmpEq(lo, hi))
    }

    fn simplify_under_guard(
        &mut self,
        guard: Option<SymId>,
        id: SymId,
        depth: u16,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if depth >= MAX_CFG_DEPTH {
            return Err(TvRejection::DepthExceeded);
        }
        self.charge(1)?;
        let node = self.get(id).ok_or(TvRejection::InvalidIr)?;
        if matches!(node, SymNode::Guard { .. }) {
            return Err(TvRejection::InvalidIr);
        }
        let SymNode::Select { cond, then_val, else_val } = node else {
            return Ok(id);
        };
        if let Some(c) = self.as_const(cond) {
            let branch = if c != 0 { then_val } else { else_val };
            return self.simplify_under_guard(guard, branch, depth + 1);
        }
        if let Some(nonzero) = self.literal(guard, cond)? {
            let branch = if nonzero { then_val } else { else_val };
            return self.simplify_under_guard(guard, branch, depth + 1);
        }
        let yes = self.intern(SymNode::Guard { parent: guard, cond, nonzero: true })?;
        let no = self.intern(SymNode::Guard { parent: guard, cond, nonzero: false })?;
        let st = self.simplify_under_guard(Some(yes), then_val, depth + 1)?;
        let se = self.simplify_under_guard(Some(no), else_val, depth + 1)?;
        if st == se {
            return Ok(st);
        }
        self.intern(SymNode::Select { cond, then_val: st, else_val: se })
    }

    fn mk_select(
        &mut self,
        guard: Option<SymId>,
        cond: SymId,
        then_val: SymId,
        else_val: SymId,
    ) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
        if then_val == else_val {
            return self.simplify_under_guard(guard, then_val, 0);
        }
        if let Some(c) = self.as_const(cond) {
            let branch = if c != 0 { then_val } else { else_val };
            return self.simplify_under_guard(guard, branch, 0);
        }
        if let Some(nonzero) = self.literal(guard, cond)? {
            let branch = if nonzero { then_val } else { else_val };
            return self.simplify_under_guard(guard, branch, 0);
        }
        let yes = self.intern(SymNode::Guard { parent: guard, cond, nonzero: true })?;
        let no = self.intern(SymNode::Guard { parent: guard, cond, nonzero: false })?;
        let st = self.simplify_under_guard(Some(yes), then_val, 0)?;
        let se = self.simplify_under_guard(Some(no), else_val, 0)?;
        if st == se {
            return Ok(st);
        }
        self.intern(SymNode::Select { cond, then_val: st, else_val: se })
    }
}

fn add_linear_term(
    terms: &mut CompactVec<LinearTerm>,
    base: SymId,
    coeff: i64,
) -> Result<(), TvRejection> using alloc: Alloc<'_> {
    for t in terms.as_mut_slice() {
        if t.base == base {
            t.coeff = t.coeff.wrapping_add(coeff);
            return Ok(());
        }
    }
    terms
        .try_push(LinearTerm { base, coeff })
        .map_err(|_| TvRejection::AllocFailure)
}

fn push_ub(
    ubs: &mut CompactVec<GuardedUb>,
    item: GuardedUb,
) -> Result<(), TvRejection> using alloc: Alloc<'_> {
    ubs.try_push(item).map_err(|_| TvRejection::AllocFailure)
}

/// Symbolically evaluates a [`FuncIr`] into its canonical return [`SymId`] and set of
/// path-guarded UB preconditions.
fn lower_cfg(
    ir: &FuncIr<'_>,
    block_id: BlockId,
    depth: u16,
    active_guard: Option<SymId>,
    env: &mut CompactVec<Option<SymId>>,
    pool: &mut SymPool,
    ubs: &mut CompactVec<GuardedUb>,
) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
    if depth >= MAX_CFG_DEPTH {
        return Err(TvRejection::DepthExceeded);
    }
    let &block = ir.blocks.get(usize::from(block_id.0)).ok_or(TvRejection::InvalidIr)?;
    let start = usize::from(block.inst_start);
    let end = start.checked_add(usize::from(block.inst_len)).ok_or(TvRejection::InvalidIr)?;
    if end > ir.insts.len() {
        return Err(TvRejection::InvalidIr);
    }

    pool.charge(1)?;
    pool.charge(usize::from(block.inst_len))?;
    let mut i = start;
    while i < end {
        let &op = ir.insts.get(i).ok_or(TvRejection::InvalidIr)?;
        let sym = eval_sym_op(op, ir.param_count, active_guard, env.as_slice(), pool, ubs)?;
        let slot = env.as_mut_slice().get_mut(i).ok_or(TvRejection::InvalidIr)?;
        if slot.replace(sym).is_some() {
            return Err(TvRejection::InvalidIr);
        }
        i += 1;
    }

    let result = match block.term {
        Terminator::Return(val_id) => lookup_val(env.as_slice(), val_id),
        Terminator::Jump(next_bb) => {
            lower_cfg(ir, next_bb, depth + 1, active_guard, env, pool, ubs)
        }
        Terminator::Branch { cond, then_bb, else_bb } => {
            let cond_sym = lookup_val(env.as_slice(), cond)?;
            let decision = if then_bb == else_bb {
                Some(true)
            } else if let Some(c) = pool.as_const(cond_sym) {
                Some(c != 0)
            } else {
                pool.literal(active_guard, cond_sym)?
            };
            if let Some(nonzero) = decision {
                // Folding a branch proves its other edge infeasible, but does
                // not establish SSA dominance or termination of the walk there.
                // Check both edges under the shared budget. Dead operations
                // cannot impose UB obligations on the live execution.
                if then_bb != else_bb {
                    let dead = if nonzero { else_bb } else { then_bb };
                    let mut dead_ubs = LinearGuard::new(
                        CompactVec::new(),
                        move |v: CompactVec<GuardedUb>| v.drop_with(alloc),
                    );
                    lower_cfg(ir, dead, depth + 1, active_guard, env, pool, &mut dead_ubs)?;
                }
                let target = if nonzero { then_bb } else { else_bb };
                lower_cfg(ir, target, depth + 1, active_guard, env, pool, ubs)
            } else {
                let yes = pool.intern(SymNode::Guard {
                    parent: active_guard, cond: cond_sym, nonzero: true,
                })?;
                let no = pool.intern(SymNode::Guard {
                    parent: active_guard, cond: cond_sym, nonzero: false,
                })?;
                let then_ret = lower_cfg(ir, then_bb, depth + 1, Some(yes), env, pool, ubs)?;
                let else_ret = lower_cfg(ir, else_bb, depth + 1, Some(no), env, pool, ubs)?;
                pool.mk_select(active_guard, cond_sym, then_ret, else_ret)
            }
        }
    }?;
    // Undo just this block's definitions before exploring its sibling. Errors
    // abort the entire walk, so only successful exits need to restore slots.
    env.as_mut_slice().get_mut(start..end).ok_or(TvRejection::InvalidIr)?.fill(None);
    Ok(result)
}

fn lookup_val(env: &[Option<SymId>], id: ValId) -> Result<SymId, TvRejection> {
    match env.get(usize::from(id.0)) {
        Some(Some(sym)) => Ok(*sym),
        None | Some(None) => Err(TvRejection::InvalidIr),
    }
}

fn eval_sym_op(
    op: IrOp,
    param_count: u16,
    active_guard: Option<SymId>,
    env: &[Option<SymId>],
    pool: &mut SymPool,
    ubs: &mut CompactVec<GuardedUb>,
) -> Result<SymId, TvRejection> using alloc: Alloc<'_> {
    match op {
        IrOp::Param(idx) => {
            if idx >= param_count {
                return Err(TvRejection::InvalidIr);
            }
            pool.intern(SymNode::Param(idx))
        }
        IrOp::Const(v) => pool.mk_const(v),
        IrOp::Add(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_add(sa, sb)
        }
        IrOp::AddNsw(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            if let (Some(x), Some(y)) = (pool.as_const(sa), pool.as_const(sb)) {
                if x.checked_add(y).is_none() {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb })?;
                }
            } else if pool.as_const(sa) != Some(0) && pool.as_const(sb) != Some(0) {
                let (lo, hi) = if sa <= sb { (sa, sb) } else { (sb, sa) };
                push_ub(
                    ubs,
                    GuardedUb { guard: active_guard, pred: UbPred::NoSignedAddOverflow(lo, hi) },
                )?;
            }
            pool.mk_add(sa, sb)
        }
        IrOp::Sub(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_sub(sa, sb)
        }
        IrOp::SubNsw(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            if let (Some(x), Some(y)) = (pool.as_const(sa), pool.as_const(sb)) {
                if x.checked_sub(y).is_none() {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb })?;
                }
            } else if sa != sb && pool.as_const(sb) != Some(0) {
                push_ub(
                    ubs,
                    GuardedUb { guard: active_guard, pred: UbPred::NoSignedSubOverflow(sa, sb) },
                )?;
            }
            pool.mk_sub(sa, sb)
        }
        IrOp::Mul(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_mul(sa, sb)
        }
        IrOp::MulNsw(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            if let (Some(x), Some(y)) = (pool.as_const(sa), pool.as_const(sb)) {
                if x.checked_mul(y).is_none() {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb })?;
                }
            } else if pool.as_const(sa) != Some(0)
                && pool.as_const(sb) != Some(0)
                && pool.as_const(sa) != Some(1)
                && pool.as_const(sb) != Some(1)
            {
                let (lo, hi) = if sa <= sb { (sa, sb) } else { (sb, sa) };
                push_ub(
                    ubs,
                    GuardedUb { guard: active_guard, pred: UbPred::NoSignedMulOverflow(lo, hi) },
                )?;
            }
            pool.mk_mul(sa, sb)
        }
        IrOp::SDiv(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            match (pool.as_const(sa), pool.as_const(sb)) {
                (None | Some(_), Some(0)) => {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb })?;
                }
                (Some(x), Some(y)) => {
                    if x == i64::MIN && y == -1 {
                        push_ub(
                            ubs,
                            GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb },
                        )?;
                    }
                }
                (None, Some(y)) if y != -1 => {
                    // Non-zero constant divisor != -1 can never trigger UB.
                }
                (None | Some(_), None) | (None, Some(_)) => {
                    push_ub(
                        ubs,
                        GuardedUb { guard: active_guard, pred: UbPred::DivSafe(sa, sb) },
                    )?;
                }
            }
            pool.mk_sdiv(sa, sb)
        }
        IrOp::Shl(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            match pool.as_const(sb) {
                Some(sh) if (0..64).contains(&sh) => {}
                Some(_) => {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb })?;
                }
                None => {
                    push_ub(
                        ubs,
                        GuardedUb { guard: active_guard, pred: UbPred::ShiftInRange(sb) },
                    )?;
                }
            }
            pool.mk_shl(sa, sb)
        }
        IrOp::AShr(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            match pool.as_const(sb) {
                Some(sh) if (0..64).contains(&sh) => {}
                Some(_) => {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb })?;
                }
                None => {
                    push_ub(
                        ubs,
                        GuardedUb { guard: active_guard, pred: UbPred::ShiftInRange(sb) },
                    )?;
                }
            }
            pool.mk_ashr(sa, sb)
        }
        IrOp::BitAnd(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_bitand(sa, sb)
        }
        IrOp::BitOr(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_bitor(sa, sb)
        }
        IrOp::BitXor(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_bitxor(sa, sb)
        }
        IrOp::CmpLt(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_cmplt(sa, sb)
        }
        IrOp::CmpEq(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_cmpeq(sa, sb)
        }
        IrOp::Select { cond, then_val, else_val } => {
            let sc = lookup_val(env, cond)?;
            let st = lookup_val(env, then_val)?;
            let se = lookup_val(env, else_val)?;
            pool.mk_select(active_guard, sc, st, se)
        }
        IrOp::AssumeNonZero(v) => {
            let sv = lookup_val(env, v)?;
            match pool.as_const(sv) {
                Some(0) => {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb })?;
                }
                Some(_) => {}
                None => {
                    push_ub(
                        ubs,
                        GuardedUb { guard: active_guard, pred: UbPred::NonZero(sv) },
                    )?;
                }
            }
            Ok(sv)
        }
    }
}

/// Source obligations are sorted by predicate, then guard. Only matching
/// predicates, unconditional UB and division-implied nonzero facts matter.
fn ub_implied_by_source(
    target: GuardedUb,
    source: &[GuardedUb],
    pool: &mut SymPool,
) -> Result<bool, TvRejection> {
    // Exact matches and unconditional guards skip the literal walk, but
    // each target obligation still consumes one unit of implication work.
    pool.charge(1)?;
    if let UbPred::NonZero(id) = target.pred {
        if pool.literal(target.guard, id)? == Some(true) {
            return Ok(true);
        }
    }
    for pred in [target.pred, UbPred::AlwaysUb] {
        if source.binary_search(&GuardedUb { guard: target.guard, pred }).is_ok() {
            return Ok(true);
        }
        let start = source.partition_point(|item| item.pred < pred);
        for item in source.iter().skip(start) {
            if item.pred != pred {
                break;
            }
            if pool.covers(item.guard, target.guard)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[cfg(test)]
#[test]
fn implication_requires_fuel_even_for_identical_obligations() {
    use blaze_own::Erased;
    use blaze_own::testing::{Counting, TestHeap};

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let mut pool = LinearGuard::new(SymPool::new(), move |p: SymPool| {
            p.nodes.drop_with(handle);
            p.ids.drop_with(handle);
        });
        let fact = GuardedUb { guard: None, pred: UbPred::AlwaysUb };
        pool.remaining = 1;
        assert_eq!(ub_implied_by_source(fact, &[fact], &mut pool), Ok(true));
        assert_eq!(
            ub_implied_by_source(fact, &[fact], &mut pool),
            Err(TvRejection::DepthExceeded),
        );
        pool.remaining = 1;
        assert_eq!(
            pool.simplify_under_guard(None, SymId(NonZeroU32::MIN), 0),
            Err(TvRejection::InvalidIr),
        );
        pool.remaining = 3;
        let result = (|| {
            let cond = pool.mk_const(1)?;
            let guard = pool.intern(SymNode::Guard { parent: None, cond, nonzero: true })?;
            pool.simplify_under_guard(None, guard, 0)
        })();
        assert_eq!(result, Err(TvRejection::InvalidIr));
    }
    counting.assert_empty();
}

/// All IDs are u16. Reject ambiguous or truncated lengths before allocating
/// environments and validate even branch destinations pruned by folding.
fn valid_structure(ir: &FuncIr<'_>) -> bool {
    let valid_block = |id: BlockId| usize::from(id.0) < ir.blocks.len();
    if !valid_block(ir.entry)
        || ir.blocks.len().saturating_sub(1) > usize::from(u16::MAX)
        || ir.insts.len().saturating_sub(1) > usize::from(u16::MAX)
    {
        return false;
    }
    let valid_value = |id: ValId| usize::from(id.0) < ir.insts.len();
    for &op in ir.insts {
        let valid_op = match op {
            IrOp::Param(p) => p < ir.param_count,
            IrOp::Const(_) => true,
            IrOp::Add(a, b) | IrOp::AddNsw(a, b)
            | IrOp::Sub(a, b) | IrOp::SubNsw(a, b)
            | IrOp::Mul(a, b) | IrOp::MulNsw(a, b)
            | IrOp::SDiv(a, b) | IrOp::Shl(a, b) | IrOp::AShr(a, b)
            | IrOp::BitAnd(a, b) | IrOp::BitOr(a, b) | IrOp::BitXor(a, b)
            | IrOp::CmpLt(a, b) | IrOp::CmpEq(a, b) => valid_value(a) && valid_value(b),
            IrOp::Select { cond, then_val, else_val } => {
                valid_value(cond) && valid_value(then_val) && valid_value(else_val)
            }
            IrOp::AssumeNonZero(v) => valid_value(v),
        };
        if !valid_op {
            return false;
        }
    }
    for block in ir.blocks {
        let Some(end) = usize::from(block.inst_start).checked_add(usize::from(block.inst_len)) else {
            return false;
        };
        let valid_term = match block.term {
            Terminator::Return(v) => valid_value(v),
            Terminator::Jump(b) => valid_block(b),
            Terminator::Branch { cond, then_bb, else_bb } => {
                valid_value(cond) && valid_block(then_bb) && valid_block(else_bb)
            }
        };
        if end > ir.insts.len() || !valid_term {
            return false;
        }
    }
    true
}

/// A path-local environment cannot detect overlapping sibling blocks or
/// instructions omitted from every block (including omitted UB operations).
fn check_instruction_ownership(ir: &FuncIr<'_>) -> Result<(), TvRejection> using alloc: Alloc<'_> {
    let mut owned = LinearGuard::new(
        CompactVec::try_from_elem(false, ir.insts.len()).map_err(|_| TvRejection::AllocFailure)?,
        move |v: CompactVec<bool>| v.drop_with(alloc),
    );
    for block in ir.blocks {
        let start = usize::from(block.inst_start);
        let end = start.checked_add(usize::from(block.inst_len)).ok_or(TvRejection::InvalidIr)?;
        let range = owned.as_mut_slice().get_mut(start..end).ok_or(TvRejection::InvalidIr)?;
        if range.contains(&true) {
            return Err(TvRejection::InvalidIr);
        }
        range.fill(true);
    }
    if owned.as_slice().contains(&false) {
        return Err(TvRejection::InvalidIr);
    }
    Ok(())
}

/// Validates that `after` refines `before` and returns a BLAKE3-sealed Rule-74
/// [`ValidatedTransformProof`].
#[inline]
pub fn validate_transform(
    before: &FuncIr<'_>,
    after: &FuncIr<'_>,
) -> Result<ValidatedTransformProof, TvRejection> using alloc: Alloc<'_> {
    validate_transform_planted(before, after, NoPlant)
}

/// Translation validation with planted-bug seam for `blaze-sim` controls.
pub fn validate_transform_planted(
    before: &FuncIr<'_>,
    after: &FuncIr<'_>,
    plant: impl Planted<FormalPlant>,
) -> Result<ValidatedTransformProof, TvRejection> using alloc: Alloc<'_> {
    if before.param_count != after.param_count {
        return Err(TvRejection::ArityMismatch {
            before: before.param_count,
            after: after.param_count,
        });
    }

    if !valid_structure(before) || !valid_structure(after) {
        return Err(TvRejection::InvalidIr);
    }
    let mut pool = LinearGuard::new(SymPool::new(), move |p: SymPool| {
        p.nodes.drop_with(alloc);
        p.ids.drop_with(alloc);
    });

    let mut src_env = LinearGuard::new(
        CompactVec::try_from_elem(None, before.insts.len()).map_err(|_| TvRejection::AllocFailure)?,
        move |v: CompactVec<Option<SymId>>| v.drop_with(alloc),
    );

    let mut dst_env = LinearGuard::new(
        CompactVec::try_from_elem(None, after.insts.len()).map_err(|_| TvRejection::AllocFailure)?,
        move |v: CompactVec<Option<SymId>>| v.drop_with(alloc),
    );

    let mut src_ubs = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<GuardedUb>| v.drop_with(alloc),
    );
    let mut dst_ubs = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<GuardedUb>| v.drop_with(alloc),
    );

    let src_ret = lower_cfg(
        before,
        before.entry,
        0,
        None,
        &mut src_env,
        &mut pool,
        &mut src_ubs,
    )?;
    let dst_ret = lower_cfg(
        after,
        after.entry,
        0,
        None,
        &mut dst_env,
        &mut pool,
        &mut dst_ubs,
    )?;

    check_instruction_ownership(before)?;
    check_instruction_ownership(after)?;

    // If source unconditionally hits UB, target may refine it to anything!
    let source_always_ub =
        src_ubs.as_slice().contains(&GuardedUb { guard: None, pred: UbPred::AlwaysUb });

    if !source_always_ub {
        // 1. UB refinement: every UB obligation of `after` must be implied by `before`.
        if !cfg!(test) || !plant.has(FormalPlant::SkipTvUbRefinementCheck) {
            // DivSafe(_, d) also proves NonZero(d) under exactly the same path.
            for i in 0..src_ubs.len() {
                let item = *src_ubs.as_slice().get(i).ok_or(TvRejection::InvalidIr)?;
                if let UbPred::DivSafe(_, d) = item.pred {
                    push_ub(&mut src_ubs, GuardedUb { guard: item.guard, pred: UbPred::NonZero(d) })?;
                }
            }
            src_ubs.as_mut_slice().sort_unstable();
            for &t_ub in dst_ubs.as_slice() {
                if !ub_implied_by_source(t_ub, src_ubs.as_slice(), &mut pool)? {
                    return Err(TvRejection::IntroducedUb);
                }
            }
        }

        // 2. Symbolic value equivalence on all defined inputs.
        if src_ret != dst_ret {
            return Err(TvRejection::ValueMismatch);
        }
    }

    let before_digest = digest_ir(before);
    let after_digest = digest_ir(after);
    let proof_digest = seal_tv_proof(before_digest, after_digest);
    Ok(ValidatedTransformProof { before_digest, after_digest, proof_digest })
}

/// Concrete interpreter for [`FuncIr`] over concrete `args` (useful for differential testing and
/// validating planted-bug counterexamples).
pub fn eval_ir(
    ir: &FuncIr<'_>,
    args: &[i64],
) -> EvalOutcome using alloc: Alloc<'_> {
    if args.len() != usize::from(ir.param_count)
        || !valid_structure(ir)
        || check_instruction_ownership(ir).is_err()
    {
        return EvalOutcome::Invalid;
    }
    let Ok(vec) = CompactVec::try_from_elem(None, ir.insts.len()) else {
        return EvalOutcome::Invalid;
    };
    let mut vals = LinearGuard::new(vec, move |v: CompactVec<Option<i64>>| v.drop_with(alloc));

    let mut cur_bb = ir.entry;
    let mut steps = 0u16;
    while steps < MAX_CFG_DEPTH {
        let Some(&block) = ir.blocks.get(usize::from(cur_bb.0)) else {
            return EvalOutcome::Invalid;
        };
        let start = usize::from(block.inst_start);
        let Some(end) = start.checked_add(usize::from(block.inst_len)) else {
            return EvalOutcome::Invalid;
        };
        if end > ir.insts.len() {
            return EvalOutcome::Invalid;
        }
        let mut idx = start;
        while idx < end {
            let Some(&op) = ir.insts.get(idx) else {
                return EvalOutcome::Invalid;
            };
            let computed = match op {
                IrOp::Param(p) => match args.get(usize::from(p)) {
                    Some(&v) => v,
                    None => return EvalOutcome::Invalid,
                },
                IrOp::Const(c) => c,
                IrOp::Add(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    x.wrapping_add(y)
                }
                IrOp::AddNsw(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    match x.checked_add(y) {
                        Some(v) => v,
                        None => return EvalOutcome::Ub,
                    }
                }
                IrOp::Sub(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    x.wrapping_sub(y)
                }
                IrOp::SubNsw(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    match x.checked_sub(y) {
                        Some(v) => v,
                        None => return EvalOutcome::Ub,
                    }
                }
                IrOp::Mul(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    x.wrapping_mul(y)
                }
                IrOp::MulNsw(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    match x.checked_mul(y) {
                        Some(v) => v,
                        None => return EvalOutcome::Ub,
                    }
                }
                IrOp::SDiv(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    if y == 0 || (x == i64::MIN && y == -1) {
                        return EvalOutcome::Ub;
                    }
                    x / y
                }
                IrOp::Shl(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    if !(0..64).contains(&y) {
                        return EvalOutcome::Ub;
                    }
                    let Ok(sh) = u32::try_from(y) else {
                        return EvalOutcome::Ub;
                    };
                    x.wrapping_shl(sh)
                }
                IrOp::AShr(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    if !(0..64).contains(&y) {
                        return EvalOutcome::Ub;
                    }
                    let Ok(sh) = u32::try_from(y) else {
                        return EvalOutcome::Ub;
                    };
                    x.wrapping_shr(sh)
                }
                IrOp::BitAnd(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    x & y
                }
                IrOp::BitOr(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    x | y
                }
                IrOp::BitXor(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    x ^ y
                }
                IrOp::CmpLt(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    if x < y { 1 } else { 0 }
                }
                IrOp::CmpEq(a, b) => {
                    let (Some(x), Some(y)) = (read_v(vals.as_slice(), a), read_v(vals.as_slice(), b)) else {
                        return EvalOutcome::Invalid;
                    };
                    if x == y { 1 } else { 0 }
                }
                IrOp::Select { cond, then_val, else_val } => {
                    let (Some(c), Some(t), Some(e)) = (
                        read_v(vals.as_slice(), cond),
                        read_v(vals.as_slice(), then_val),
                        read_v(vals.as_slice(), else_val),
                    ) else {
                        return EvalOutcome::Invalid;
                    };
                    if c != 0 { t } else { e }
                }
                IrOp::AssumeNonZero(v) => {
                    let Some(x) = read_v(vals.as_slice(), v) else {
                        return EvalOutcome::Invalid;
                    };
                    if x == 0 {
                        return EvalOutcome::Ub;
                    }
                    x
                }
            };
            let Some(slot) = vals.as_mut_slice().get_mut(idx) else {
                return EvalOutcome::Invalid;
            };
            if slot.replace(computed).is_some() {
                return EvalOutcome::Invalid;
            }
            idx += 1;
        }
        match block.term {
            Terminator::Return(v) => {
                return match read_v(vals.as_slice(), v) {
                    Some(res) => EvalOutcome::Value(res),
                    None => EvalOutcome::Invalid,
                };
            }
            Terminator::Jump(next) => cur_bb = next,
            Terminator::Branch { cond, then_bb, else_bb } => {
                let Some(c) = read_v(vals.as_slice(), cond) else {
                    return EvalOutcome::Invalid;
                };
                cur_bb = if c != 0 { then_bb } else { else_bb };
            }
        }
        steps += 1;
    }
    EvalOutcome::Invalid
}

#[inline]
fn read_v(vals: &[Option<i64>], id: ValId) -> Option<i64> {
    match vals.get(usize::from(id.0)) {
        Some(&v) => v,
        None => None,
    }
}

/// Computes the deterministic BLAKE3 digest of a [`FuncIr`].
pub fn digest_ir(ir: &FuncIr<'_>) -> ProofDigest {
    let mut h = Hasher::new_derive_key(DOMAIN_TV_IR);
    h.update(&ir.param_count.to_le_bytes());
    h.update(&ir.entry.0.to_le_bytes());
    h.update(&(u64::try_from(ir.insts.len()).unwrap_or(u64::MAX)).to_le_bytes());
    for &op in ir.insts {
        hash_op(&mut h, op);
    }
    h.update(&(u64::try_from(ir.blocks.len()).unwrap_or(u64::MAX)).to_le_bytes());
    for &b in ir.blocks {
        h.update(&b.inst_start.to_le_bytes());
        h.update(&b.inst_len.to_le_bytes());
        match b.term {
            Terminator::Return(v) => {
                h.update(&[0u8]);
                h.update(&v.0.to_le_bytes());
            }
            Terminator::Jump(bb) => {
                h.update(&[1u8]);
                h.update(&bb.0.to_le_bytes());
            }
            Terminator::Branch { cond, then_bb, else_bb } => {
                h.update(&[2u8]);
                h.update(&cond.0.to_le_bytes());
                h.update(&then_bb.0.to_le_bytes());
                h.update(&else_bb.0.to_le_bytes());
            }
        }
    }
    ProofDigest(h.finalize())
}

fn hash_op(h: &mut Hasher, op: IrOp) {
    match op {
        IrOp::Param(p) => {
            h.update(&[0u8]);
            h.update(&p.to_le_bytes());
        }
        IrOp::Const(c) => {
            h.update(&[1u8]);
            h.update(&c.to_le_bytes());
        }
        IrOp::Add(a, b) => {
            h.update(&[2u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::AddNsw(a, b) => {
            h.update(&[3u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::Sub(a, b) => {
            h.update(&[4u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::SubNsw(a, b) => {
            h.update(&[5u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::Mul(a, b) => {
            h.update(&[6u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::MulNsw(a, b) => {
            h.update(&[7u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::SDiv(a, b) => {
            h.update(&[8u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::Shl(a, b) => {
            h.update(&[9u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::AShr(a, b) => {
            h.update(&[10u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::BitAnd(a, b) => {
            h.update(&[11u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::BitOr(a, b) => {
            h.update(&[12u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::BitXor(a, b) => {
            h.update(&[13u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::CmpLt(a, b) => {
            h.update(&[14u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::CmpEq(a, b) => {
            h.update(&[15u8]);
            h.update(&a.0.to_le_bytes());
            h.update(&b.0.to_le_bytes());
        }
        IrOp::Select { cond, then_val, else_val } => {
            h.update(&[16u8]);
            h.update(&cond.0.to_le_bytes());
            h.update(&then_val.0.to_le_bytes());
            h.update(&else_val.0.to_le_bytes());
        }
        IrOp::AssumeNonZero(v) => {
            h.update(&[17u8]);
            h.update(&v.0.to_le_bytes());
        }
    }
}

fn seal_tv_proof(before: ProofDigest, after: ProofDigest) -> ProofDigest {
    let mut h = Hasher::new_derive_key(DOMAIN_TV_PROOF);
    h.update(before.as_bytes());
    h.update(after.as_bytes());
    ProofDigest(h.finalize())
}
