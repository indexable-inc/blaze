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

use core::alloc::Allocator;

use blaze_blake3::Hasher;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedVec};
use blaze_text::{Put, Show, Writes};

use crate::error::{ProofDigest, alloc_vec};
use crate::plant::FormalPlant;

const DOMAIN_TV_IR: &str = "blaze-formal v1 tv-ir";
const DOMAIN_TV_PROOF: &str = "blaze-formal v1 tv-validated-transform";

/// Maximum symbolic branch depth explored in a CFG (rule 18 bounded-progress).
pub const MAX_CFG_DEPTH: u16 = 32;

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
/// Instruction `i` defines `ValId(i)`. Every operand referenced inside block `b` must be defined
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
    /// CFG path depth exceeded [`MAX_CFG_DEPTH`].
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
                out.str("CFG validation depth exceeded");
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
struct SymId(u32);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum SymNode {
    Param(u16),
    Const(i64),
    /// Linear term `coeff * base` (used inside canonical `Add` / strength reduction).
    Add(SymId, SymId),
    Sub(SymId, SymId),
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct GuardedUb {
    /// Active only if `cond` equals `expect_nonzero` (`None` = unguarded / unconditional).
    guard: Option<(SymId, bool)>,
    pred: UbPred,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LinearTerm {
    base: SymId,
    coeff: i64,
}

struct SymPool<'id> {
    nodes: UnmanagedVec<'id, SymNode>,
}

impl<'id> SymPool<'id> {
    fn new() -> SymPool<'id> {
        SymPool { nodes: UnmanagedVec::new() }
    }

    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.nodes.free(alloc);
    }

    fn get(&self, id: SymId) -> Option<SymNode> {
        let idx = usize::try_from(id.0).ok()?;
        self.nodes.as_slice().get(idx).copied()
    }

    fn intern<A: Allocator>(
        &mut self,
        node: SymNode,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        let slice = self.nodes.as_slice();
        let mut i = 0usize;
        while i < slice.len() {
            if slice.get(i) == Some(&node) {
                let id = u32::try_from(i).map_err(|_| TvRejection::AllocFailure)?;
                return Ok(SymId(id));
            }
            i += 1;
        }
        let id = u32::try_from(self.nodes.len()).map_err(|_| TvRejection::AllocFailure)?;
        self.nodes.try_push(alloc, node).map_err(|_| TvRejection::AllocFailure)?;
        Ok(SymId(id))
    }

    fn mk_const<A: Allocator>(
        &mut self,
        v: i64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        self.intern(SymNode::Const(v), alloc)
    }

    fn as_const(&self, id: SymId) -> Option<i64> {
        match self.get(id) {
            Some(SymNode::Const(v)) => Some(v),
            _ => None,
        }
    }

    /// Collects `id` into an additive linear combination `const_part + sum(coeff_i * base_i)`.
    fn collect_linear<A: Allocator>(
        &self,
        id: SymId,
        scale: i64,
        const_acc: &mut i64,
        terms: &mut UnmanagedVec<'id, LinearTerm>,
        depth: u8,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), TvRejection> {
        if scale == 0 {
            return Ok(());
        }
        if depth > 12 {
            return add_linear_term(terms, id, scale, alloc);
        }
        match self.get(id) {
            Some(SymNode::Const(c)) => {
                *const_acc = const_acc.wrapping_add(c.wrapping_mul(scale));
                Ok(())
            }
            Some(SymNode::Add(a, b)) => {
                self.collect_linear(a, scale, const_acc, terms, depth + 1, alloc)?;
                self.collect_linear(b, scale, const_acc, terms, depth + 1, alloc)
            }
            Some(SymNode::Sub(a, b)) => {
                self.collect_linear(a, scale, const_acc, terms, depth + 1, alloc)?;
                self.collect_linear(b, scale.wrapping_neg(), const_acc, terms, depth + 1, alloc)
            }
            Some(SymNode::Mul(a, b)) => {
                if let Some(c) = self.as_const(a) {
                    self.collect_linear(b, scale.wrapping_mul(c), const_acc, terms, depth + 1, alloc)
                } else if let Some(c) = self.as_const(b) {
                    self.collect_linear(a, scale.wrapping_mul(c), const_acc, terms, depth + 1, alloc)
                } else {
                    add_linear_term(terms, id, scale, alloc)
                }
            }
            Some(SymNode::Shl(a, b)) => {
                if let Some(sh) = self.as_const(b)
                    && (0..64).contains(&sh)
                    && let Ok(sh_u32) = u32::try_from(sh)
                {
                    let factor = 1i64.wrapping_shl(sh_u32);
                    return self.collect_linear(
                        a,
                        scale.wrapping_mul(factor),
                        const_acc,
                        terms,
                        depth + 1,
                        alloc,
                    );
                }
                add_linear_term(terms, id, scale, alloc)
            }
            _ => add_linear_term(terms, id, scale, alloc),
        }
    }

    fn build_linear<A: Allocator>(
        &mut self,
        const_part: i64,
        terms: &mut UnmanagedVec<'id, LinearTerm>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        terms.sort_unstable_by(|a, b| a.base.cmp(&b.base));
        let mut acc: Option<SymId> = None;
        let len = terms.len();
        let mut i = 0usize;
        while i < len {
            let Some(t) = terms.as_slice().get(i).copied() else {
                break;
            };
            if t.coeff != 0 {
                let scaled = if t.coeff == 1 {
                    t.base
                } else {
                    let c_id = self.mk_const(t.coeff, alloc)?;
                    self.intern(SymNode::Mul(c_id, t.base), alloc)?
                };
                acc = Some(match acc {
                    None => scaled,
                    Some(prev) => self.intern(SymNode::Add(prev, scaled), alloc)?,
                });
            }
            i += 1;
        }
        match (acc, const_part) {
            (None, c) => self.mk_const(c, alloc),
            (Some(expr), 0) => Ok(expr),
            (Some(expr), c) => {
                let c_id = self.mk_const(c, alloc)?;
                self.intern(SymNode::Add(expr, c_id), alloc)
            }
        }
    }

    fn mk_add<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x.wrapping_add(y), alloc);
        }
        let mut const_acc = 0i64;
        let mut terms = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, LinearTerm>| v.free(alloc),
        );
        self.collect_linear(a, 1, &mut const_acc, &mut terms, 0, alloc)?;
        self.collect_linear(b, 1, &mut const_acc, &mut terms, 0, alloc)?;
        self.build_linear(const_acc, &mut terms, alloc)
    }

    fn mk_sub<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if a == b {
            return self.mk_const(0, alloc);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x.wrapping_sub(y), alloc);
        }
        let mut const_acc = 0i64;
        let mut terms = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, LinearTerm>| v.free(alloc),
        );
        self.collect_linear(a, 1, &mut const_acc, &mut terms, 0, alloc)?;
        self.collect_linear(b, -1, &mut const_acc, &mut terms, 0, alloc)?;
        self.build_linear(const_acc, &mut terms, alloc)
    }

    fn mk_mul<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x.wrapping_mul(y), alloc);
        }
        if self.as_const(a) == Some(0) || self.as_const(b) == Some(0) {
            return self.mk_const(0, alloc);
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
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, LinearTerm>| v.free(alloc),
            );
            self.collect_linear(b, c, &mut const_acc, &mut terms, 0, alloc)?;
            return self.build_linear(const_acc, &mut terms, alloc);
        }
        if let Some(c) = self.as_const(b) {
            let mut const_acc = 0i64;
            let mut terms = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, LinearTerm>| v.free(alloc),
            );
            self.collect_linear(a, c, &mut const_acc, &mut terms, 0, alloc)?;
            return self.build_linear(const_acc, &mut terms, alloc);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::Mul(lo, hi), alloc)
    }

    fn mk_shl<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if let Some(sh) = self.as_const(b)
            && (0..64).contains(&sh)
            && let Ok(sh_u32) = u32::try_from(sh)
        {
            // Canonicalize `a << k` to `a * (1 << k)` so strength reduction `x * 8 <-> x << 3`
            // and `(x << 1) + x <-> x * 3` normalize to identical canonical forms!
            let factor = 1i64.wrapping_shl(sh_u32);
            let f_id = self.mk_const(factor, alloc)?;
            return self.mk_mul(a, f_id, alloc);
        }
        self.intern(SymNode::Shl(a, b), alloc)
    }

    fn mk_ashr<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if let (Some(x), Some(sh)) = (self.as_const(a), self.as_const(b))
            && (0..64).contains(&sh)
            && let Ok(sh_u32) = u32::try_from(sh)
        {
            return self.mk_const(x.wrapping_shr(sh_u32), alloc);
        }
        if self.as_const(b) == Some(0) {
            return Ok(a);
        }
        self.intern(SymNode::AShr(a, b), alloc)
    }

    fn mk_sdiv<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if self.as_const(b) == Some(1) {
            return Ok(a);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b))
            && y != 0
            && !(x == i64::MIN && y == -1)
        {
            return self.mk_const(x / y, alloc);
        }
        self.intern(SymNode::SDiv(a, b), alloc)
    }

    fn mk_bitand<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if a == b {
            return Ok(a);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x & y, alloc);
        }
        if self.as_const(a) == Some(0) || self.as_const(b) == Some(0) {
            return self.mk_const(0, alloc);
        }
        if self.as_const(a) == Some(-1) {
            return Ok(b);
        }
        if self.as_const(b) == Some(-1) {
            return Ok(a);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::BitAnd(lo, hi), alloc)
    }

    fn mk_bitor<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if a == b {
            return Ok(a);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x | y, alloc);
        }
        if self.as_const(a) == Some(-1) || self.as_const(b) == Some(-1) {
            return self.mk_const(-1, alloc);
        }
        if self.as_const(a) == Some(0) {
            return Ok(b);
        }
        if self.as_const(b) == Some(0) {
            return Ok(a);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::BitOr(lo, hi), alloc)
    }

    fn mk_bitxor<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if a == b {
            return self.mk_const(0, alloc);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(x ^ y, alloc);
        }
        if self.as_const(a) == Some(0) {
            return Ok(b);
        }
        if self.as_const(b) == Some(0) {
            return Ok(a);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::BitXor(lo, hi), alloc)
    }

    fn mk_cmplt<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if a == b {
            return self.mk_const(0, alloc);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(if x < y { 1 } else { 0 }, alloc);
        }
        self.intern(SymNode::CmpLt(a, b), alloc)
    }

    fn mk_cmpeq<A: Allocator>(
        &mut self,
        a: SymId,
        b: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if a == b {
            return self.mk_const(1, alloc);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.mk_const(if x == y { 1 } else { 0 }, alloc);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.intern(SymNode::CmpEq(lo, hi), alloc)
    }

    fn mk_select<A: Allocator>(
        &mut self,
        cond: SymId,
        then_val: SymId,
        else_val: SymId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SymId, TvRejection> {
        if then_val == else_val {
            return Ok(then_val);
        }
        if let Some(c) = self.as_const(cond) {
            return Ok(if c != 0 { then_val } else { else_val });
        }
        self.intern(SymNode::Select { cond, then_val, else_val }, alloc)
    }
}

fn add_linear_term<'id, A: Allocator>(
    terms: &mut UnmanagedVec<'id, LinearTerm>,
    base: SymId,
    coeff: i64,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), TvRejection> {
    for t in terms.as_mut_slice() {
        if t.base == base {
            t.coeff = t.coeff.wrapping_add(coeff);
            return Ok(());
        }
    }
    terms
        .try_push(alloc, LinearTerm { base, coeff })
        .map_err(|_| TvRejection::AllocFailure)
}

fn push_ub<'id, A: Allocator>(
    ubs: &mut UnmanagedVec<'id, GuardedUb>,
    item: GuardedUb,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), TvRejection> {
    if !ubs.as_slice().contains(&item) {
        ubs.try_push(alloc, item).map_err(|_| TvRejection::AllocFailure)?;
    }
    Ok(())
}

/// Symbolically evaluates a [`FuncIr`] into its canonical return [`SymId`] and set of
/// path-guarded UB preconditions.
fn lower_cfg<'id, A: Allocator>(
    ir: &FuncIr<'_>,
    block_id: BlockId,
    depth: u16,
    active_guard: Option<(SymId, bool)>,
    env: &mut UnmanagedVec<'id, Option<SymId>>,
    pool: &mut SymPool<'id>,
    ubs: &mut UnmanagedVec<'id, GuardedUb>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SymId, TvRejection> {
    if depth >= MAX_CFG_DEPTH {
        return Err(TvRejection::DepthExceeded);
    }
    let &block = ir.blocks.get(usize::from(block_id.0)).ok_or(TvRejection::InvalidIr)?;
    let start = usize::from(block.inst_start);
    let end = start.checked_add(usize::from(block.inst_len)).ok_or(TvRejection::InvalidIr)?;
    if end > ir.insts.len() {
        return Err(TvRejection::InvalidIr);
    }

    let mut i = start;
    while i < end {
        let &op = ir.insts.get(i).ok_or(TvRejection::InvalidIr)?;
        let sym = eval_sym_op(op, ir.param_count, active_guard, env.as_slice(), pool, ubs, alloc)?;
        if let Some(slot) = env.as_mut_slice().get_mut(i) {
            *slot = Some(sym);
        } else {
            return Err(TvRejection::InvalidIr);
        }
        i += 1;
    }

    match block.term {
        Terminator::Return(val_id) => lookup_val(env.as_slice(), val_id),
        Terminator::Jump(next_bb) => {
            lower_cfg(ir, next_bb, depth + 1, active_guard, env, pool, ubs, alloc)
        }
        Terminator::Branch { cond, then_bb, else_bb } => {
            let cond_sym = lookup_val(env.as_slice(), cond)?;
            if let Some(c) = pool.as_const(cond_sym) {
                let target = if c != 0 { then_bb } else { else_bb };
                return lower_cfg(ir, target, depth + 1, active_guard, env, pool, ubs, alloc);
            }
            // Check if active guard already settles `cond_sym`.
            if let Some((g_sym, g_nz)) = active_guard
                && g_sym == cond_sym
            {
                let target = if g_nz { then_bb } else { else_bb };
                return lower_cfg(ir, target, depth + 1, active_guard, env, pool, ubs, alloc);
            }

            // Snapshot env for the else branch so branch-local SSA defs don't collide.
            let mut else_env = LinearGuard::new(
                alloc_vec(alloc, env.len()).map_err(|_| TvRejection::AllocFailure)?,
                move |v: UnmanagedVec<'id, Option<SymId>>| v.free(alloc),
            );
            else_env
                .try_extend_from_slice(alloc, env.as_slice())
                .map_err(|_| TvRejection::AllocFailure)?;

            let then_guard = Some((cond_sym, true));
            let else_guard = Some((cond_sym, false));
            let then_ret =
                lower_cfg(ir, then_bb, depth + 1, then_guard, env, pool, ubs, alloc)?;
            let else_ret =
                lower_cfg(ir, else_bb, depth + 1, else_guard, &mut else_env, pool, ubs, alloc)?;
            pool.mk_select(cond_sym, then_ret, else_ret, alloc)
        }
    }
}

fn lookup_val(env: &[Option<SymId>], id: ValId) -> Result<SymId, TvRejection> {
    match env.get(usize::from(id.0)) {
        Some(Some(sym)) => Ok(*sym),
        _ => Err(TvRejection::InvalidIr),
    }
}

fn eval_sym_op<'id, A: Allocator>(
    op: IrOp,
    param_count: u16,
    active_guard: Option<(SymId, bool)>,
    env: &[Option<SymId>],
    pool: &mut SymPool<'id>,
    ubs: &mut UnmanagedVec<'id, GuardedUb>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SymId, TvRejection> {
    match op {
        IrOp::Param(idx) => {
            if idx >= param_count {
                return Err(TvRejection::InvalidIr);
            }
            pool.intern(SymNode::Param(idx), alloc)
        }
        IrOp::Const(v) => pool.mk_const(v, alloc),
        IrOp::Add(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_add(sa, sb, alloc)
        }
        IrOp::AddNsw(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            if let (Some(x), Some(y)) = (pool.as_const(sa), pool.as_const(sb)) {
                if x.checked_add(y).is_none() {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb }, alloc)?;
                }
            } else if pool.as_const(sa) != Some(0) && pool.as_const(sb) != Some(0) {
                let (lo, hi) = if sa <= sb { (sa, sb) } else { (sb, sa) };
                push_ub(
                    ubs,
                    GuardedUb { guard: active_guard, pred: UbPred::NoSignedAddOverflow(lo, hi) },
                    alloc,
                )?;
            }
            pool.mk_add(sa, sb, alloc)
        }
        IrOp::Sub(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_sub(sa, sb, alloc)
        }
        IrOp::SubNsw(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            if let (Some(x), Some(y)) = (pool.as_const(sa), pool.as_const(sb)) {
                if x.checked_sub(y).is_none() {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb }, alloc)?;
                }
            } else if sa != sb && pool.as_const(sb) != Some(0) {
                push_ub(
                    ubs,
                    GuardedUb { guard: active_guard, pred: UbPred::NoSignedSubOverflow(sa, sb) },
                    alloc,
                )?;
            }
            pool.mk_sub(sa, sb, alloc)
        }
        IrOp::Mul(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_mul(sa, sb, alloc)
        }
        IrOp::MulNsw(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            if let (Some(x), Some(y)) = (pool.as_const(sa), pool.as_const(sb)) {
                if x.checked_mul(y).is_none() {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb }, alloc)?;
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
                    alloc,
                )?;
            }
            pool.mk_mul(sa, sb, alloc)
        }
        IrOp::SDiv(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            match (pool.as_const(sa), pool.as_const(sb)) {
                (_, Some(0)) => {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb }, alloc)?;
                }
                (Some(x), Some(y)) => {
                    if x == i64::MIN && y == -1 {
                        push_ub(
                            ubs,
                            GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb },
                            alloc,
                        )?;
                    }
                }
                (_, Some(y)) if y != -1 => {
                    // Non-zero constant divisor != -1 can never trigger UB.
                }
                _ => {
                    push_ub(
                        ubs,
                        GuardedUb { guard: active_guard, pred: UbPred::DivSafe(sa, sb) },
                        alloc,
                    )?;
                }
            }
            pool.mk_sdiv(sa, sb, alloc)
        }
        IrOp::Shl(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            match pool.as_const(sb) {
                Some(sh) if (0..64).contains(&sh) => {}
                Some(_) => {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb }, alloc)?;
                }
                None => {
                    push_ub(
                        ubs,
                        GuardedUb { guard: active_guard, pred: UbPred::ShiftInRange(sb) },
                        alloc,
                    )?;
                }
            }
            pool.mk_shl(sa, sb, alloc)
        }
        IrOp::AShr(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            match pool.as_const(sb) {
                Some(sh) if (0..64).contains(&sh) => {}
                Some(_) => {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb }, alloc)?;
                }
                None => {
                    push_ub(
                        ubs,
                        GuardedUb { guard: active_guard, pred: UbPred::ShiftInRange(sb) },
                        alloc,
                    )?;
                }
            }
            pool.mk_ashr(sa, sb, alloc)
        }
        IrOp::BitAnd(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_bitand(sa, sb, alloc)
        }
        IrOp::BitOr(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_bitor(sa, sb, alloc)
        }
        IrOp::BitXor(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_bitxor(sa, sb, alloc)
        }
        IrOp::CmpLt(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_cmplt(sa, sb, alloc)
        }
        IrOp::CmpEq(a, b) => {
            let sa = lookup_val(env, a)?;
            let sb = lookup_val(env, b)?;
            pool.mk_cmpeq(sa, sb, alloc)
        }
        IrOp::Select { cond, then_val, else_val } => {
            let sc = lookup_val(env, cond)?;
            let st = lookup_val(env, then_val)?;
            let se = lookup_val(env, else_val)?;
            pool.mk_select(sc, st, se, alloc)
        }
        IrOp::AssumeNonZero(v) => {
            let sv = lookup_val(env, v)?;
            match pool.as_const(sv) {
                Some(0) => {
                    push_ub(ubs, GuardedUb { guard: active_guard, pred: UbPred::AlwaysUb }, alloc)?;
                }
                Some(_) => {}
                None => {
                    push_ub(
                        ubs,
                        GuardedUb { guard: active_guard, pred: UbPred::NonZero(sv) },
                        alloc,
                    )?;
                }
            }
            Ok(sv)
        }
    }
}

/// Checks whether a target UB obligation `t_ub` is already implied by `src_ubs`.
///
/// An unguarded source obligation implies both unguarded and guarded target obligations with the
/// same predicate; a guarded source obligation implies only a target obligation with the same
/// guard; unconditional `AlwaysUb` in source implies any target obligation.
fn ub_implied_by_source(t_ub: GuardedUb, src_ubs: &[GuardedUb]) -> bool {
    for &s_ub in src_ubs {
        let guard_covers = match (s_ub.guard, t_ub.guard) {
            (None, _) => true,
            (Some(sg), Some(tg)) => sg == tg,
            (Some(_), None) => false,
        };
        if !guard_covers {
            continue;
        }
        if s_ub.pred == UbPred::AlwaysUb || s_ub.pred == t_ub.pred {
            return true;
        }
        // `DivSafe(_, d)` implies `NonZero(d)`.
        if let (UbPred::DivSafe(_, d), UbPred::NonZero(nd)) = (s_ub.pred, t_ub.pred)
            && d == nd
        {
            return true;
        }
    }
    false
}

/// Validates that `after` refines `before` and returns a BLAKE3-sealed Rule-74
/// [`ValidatedTransformProof`].
#[inline]
pub fn validate_transform<'id, A: Allocator>(
    before: &FuncIr<'_>,
    after: &FuncIr<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ValidatedTransformProof, TvRejection> {
    validate_transform_planted(before, after, alloc, NoPlant)
}

/// Translation validation with planted-bug seam for `blaze-sim` controls.
pub fn validate_transform_planted<'id, A: Allocator>(
    before: &FuncIr<'_>,
    after: &FuncIr<'_>,
    alloc: &BrandedAlloc<'id, A>,
    plant: impl Planted<FormalPlant>,
) -> Result<ValidatedTransformProof, TvRejection> {
    if before.param_count != after.param_count {
        return Err(TvRejection::ArityMismatch {
            before: before.param_count,
            after: after.param_count,
        });
    }

    let mut pool = LinearGuard::new(SymPool::new(), move |p: SymPool<'id>| p.free(alloc));

    let mut src_env = LinearGuard::new(
        alloc_vec(alloc, before.insts.len()).map_err(|_| TvRejection::AllocFailure)?,
        move |v: UnmanagedVec<'id, Option<SymId>>| v.free(alloc),
    );
    let mut i = 0usize;
    while i < before.insts.len() {
        src_env.try_push(alloc, None).map_err(|_| TvRejection::AllocFailure)?;
        i += 1;
    }

    let mut dst_env = LinearGuard::new(
        alloc_vec(alloc, after.insts.len()).map_err(|_| TvRejection::AllocFailure)?,
        move |v: UnmanagedVec<'id, Option<SymId>>| v.free(alloc),
    );
    let mut j = 0usize;
    while j < after.insts.len() {
        dst_env.try_push(alloc, None).map_err(|_| TvRejection::AllocFailure)?;
        j += 1;
    }

    let mut src_ubs = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, GuardedUb>| v.free(alloc),
    );
    let mut dst_ubs = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, GuardedUb>| v.free(alloc),
    );

    let src_ret = lower_cfg(
        before,
        before.entry,
        0,
        None,
        &mut src_env,
        &mut pool,
        &mut src_ubs,
        alloc,
    )?;
    let dst_ret = lower_cfg(
        after,
        after.entry,
        0,
        None,
        &mut dst_env,
        &mut pool,
        &mut dst_ubs,
        alloc,
    )?;

    // If source unconditionally hits UB, target may refine it to anything!
    let source_always_ub =
        src_ubs.as_slice().contains(&GuardedUb { guard: None, pred: UbPred::AlwaysUb });

    if !source_always_ub {
        // 1. UB refinement: every UB obligation of `after` must be implied by `before`.
        if !plant.has(FormalPlant::SkipTvUbRefinementCheck) {
            for &t_ub in dst_ubs.as_slice() {
                if !ub_implied_by_source(t_ub, src_ubs.as_slice()) {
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
pub fn eval_ir<'id, A: Allocator>(
    ir: &FuncIr<'_>,
    args: &[i64],
    alloc: &BrandedAlloc<'id, A>,
) -> EvalOutcome {
    if args.len() != usize::from(ir.param_count) {
        return EvalOutcome::Invalid;
    }
    let Ok(vec) = alloc_vec(alloc, ir.insts.len()) else {
        return EvalOutcome::Invalid;
    };
    let mut vals = LinearGuard::new(vec, move |v: UnmanagedVec<'id, Option<i64>>| v.free(alloc));
    let mut i = 0usize;
    while i < ir.insts.len() {
        if vals.try_push(alloc, None).is_err() {
            return EvalOutcome::Invalid;
        }
        i += 1;
    }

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
            if let Some(slot) = vals.as_mut_slice().get_mut(idx) {
                *slot = Some(computed);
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
    h.update(&(u32::try_from(ir.insts.len()).unwrap_or(u32::MAX)).to_le_bytes());
    for &op in ir.insts {
        hash_op(&mut h, op);
    }
    h.update(&(u32::try_from(ir.blocks.len()).unwrap_or(u32::MAX)).to_le_bytes());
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
