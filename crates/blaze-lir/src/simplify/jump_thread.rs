//! Phi-discriminant jump threading, trivial forwarding-block collapse, and single-predecessor
//! block merging (`thread_jumps`).
//!
//! After inlining `core::ops::Range::next` or `core::slice::Iter::next` and promoting their stack
//! slots via [`super::scalar_replace`], loop bodies still pass an `Option` discriminant (an
//! integer tag `0`/`1`, or a niche pointer `null`/non-null) through a merge block `M(tag, ...)`:
//!
//! - `SomeArm` jumps to `M(1, payload)` (or `M(non_null_ptr)`),
//! - `NoneArm` jumps to `M(0, undef)` (or `M(null)`),
//! - `M` branches via `icmp` + `br` or `switch` on `tag` to `Exit` or `Body`.
//!
//! [`thread_jumps`] runs a bounded fixpoint (zero recursion) of three verified-LIR-preserving
//! rewrites:
//!
//! - **Pattern A (Phi-Discriminant Jump Threading)**: when a small pure block `M` terminates in
//!   `br` or `switch` whose outcome evaluates statically for a predecessor edge `P -> M(args)`
//!   (from integer constants or statically known `null`/non-null pointer facts), redirects that
//!   edge straight to the resolved successor `S`, reconstructing SSA via iterated dominance
//!   frontiers on the post-threading CFG for any externally used parameter of `M` (including
//!   uses in multi-predecessor post-merge blocks such as loop exits) and hoisting zero-operand
//!   constants of `M` to the entry block when needed.
//! - **Pattern B (Trivial Forwarding Block Collapse)**: when a non-entry block `B` has only pure
//!   dead instructions and ends in `jump S(s_args)`, threads plain incoming edges straight through
//!   `B` to `S`.
//! - **Pattern C (Single-Predecessor Block Merge & Unreachable Cleanup)**: coalesces
//!   `A -> jump B(args)` whenever `B` has `A` as its unique reachable predecessor and drops
//!   unreachable blocks via [`super::dce::coalesce_cfg`].
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, `#![no_std]` compatible, deterministic (Rule 25),
//! bounded loops (Rule 18), explicit allocator only.

use core::alloc::Allocator;


use super::{
    SimplifyError,
    dce::{Edit, Edge, Item, NONE, coalesce_cfg, dead, each, for_each_use, scratch_owners, reachable, rebuild},
    set_at, to_idx, to_u32,
};
use crate::{
    Block, Flags, Func, IntCond, Op, Ty, View,
    arith::{binary, compare, convert, iconst_value, mask, unary, wide_value},
    cfg::{CfgAnalysis, build_csr},
    func::{MemAttrsRec, ParamFactsRec, SigId},
    op::{ConstKind, Field, IntExtendKind, Layout},
    verify,
};

/// Maximum threading + coalescing fixpoint rounds per call.
const MAX_ROUNDS: usize = 64;

/// Mega-function CFG bounds matching `value_info::MAX_BLOCKS` and `layout::EXACT_LOOP_MAX_BLOCKS`
/// (rule 18): above this size (e.g. generated `cranelift-isle` decision trees), skip the
/// multi-round fixpoint and run one linear `coalesce_cfg` pass.
const MAX_THREAD_BLOCKS: usize = 4096;
const MAX_THREAD_INSTS: usize = 65_536;

/// Maximum non-param, non-terminator pure instructions allowed inside a Pattern A candidate block.
const MAX_THREAD_BLOCK_INSTS: usize = 16;

/// Maximum optimistic fixed-point rounds for pointer non-null analysis.
const MAX_NONNULL_ROUNDS: usize = 16;

/// Sentinel in `unique_pred` indicating a block has two or more distinct reachable predecessors.
const MULTI_PRED: u32 = u32::MAX - 1;

// ---------------------------------------------------------------------------
// Ratchet-clean indexing and conversion helpers
// ---------------------------------------------------------------------------

#[inline]
fn at<T: Copy>(s: &[T], i: usize, default: T) -> T {
    s.get(i).copied().unwrap_or(default)
}

/// Signed integer constant value of `inst` if it is a flagless scalar `iconst` / `iconst_wide`.
fn signed_const(view: &View<'_>, inst: usize) -> Option<i128> {
    let raw = unsigned_const(view, inst)?;
    let ty = Ty(at(view.tys, inst, 0));
    Some(crate::arith::sext(raw, ty.bits(view.head.ptr_bits)))
}

/// Unsigned integer constant value of `inst` (bits above width zero) if scalar `iconst` / `iconst_wide`.
fn unsigned_const(view: &View<'_>, inst: usize) -> Option<u128> {
    let ty = Ty(at(view.tys, inst, 0));
    if !ty.is_scalar() || !ty.is_int() || at(view.flags, inst, 0) != 0 {
        return None;
    }
    let width = ty.bits(view.head.ptr_bits);
    match view.op(inst).constant_kind() {
        ConstKind::Int => Some(iconst_value(at(view.data, inst, 0), width)),
        ConstKind::WideInt => {
            let start = to_idx(at(view.data, inst, 0));
            let end = start.checked_add(to_idx(ty.const_words()))?;
            Some(wide_value(view.extra.get(start..end)?, width))
        }
        ConstKind::None | ConstKind::Float | ConstKind::WideFloat | ConstKind::Vector | ConstKind::Null
        | ConstKind::Uninit | ConstKind::FuncAddr | ConstKind::DataAddr | ConstKind::SlotAddr
        | ConstKind::TlsAddr => None,
    }
}

// ---------------------------------------------------------------------------
// CFG, dominators, and cross-block def-use analysis
// ---------------------------------------------------------------------------

/// One reachable plain-target incoming edge into a block.
#[derive(Clone, Copy, Debug)]
struct InEdge {
    pred: u32,
    ordinal: u32,
    args_start: usize,
    args_len: usize,
}

/// Compact CFG, dominators, incoming plain edges, and instruction owners for one round.
struct Cfg<'a, A: Allocator> {
    inner: CfgAnalysis<A>,
    plain_only: crate::GuardedVec<'a, bool>,
    /// `NONE` = 0 reachable preds; `p` = sole reachable pred `p`; `MULTI_PRED` = 2+ distinct preds.
    unique_pred: crate::GuardedVec<'a, u32>,
    in_start: crate::GuardedVec<'a, u32>,
    in_edges: crate::GuardedVec<'a, InEdge>,
    owner: crate::GuardedVec<'a, u32>,
}

impl<'a, A: Allocator + Copy> Cfg<'a, A> {
    fn build(view: &View<'_>, alloc: A, wave_alloc: blaze_own::Alloc<'a>) -> Result<Self, SimplifyError> {
        let blocks = view.blocks();
        let owner = scratch_owners(view, wave_alloc);
        let inner = CfgAnalysis::build(view, alloc);
        if !inner.dom_settled {
            return Err(SimplifyError::Refused {
                inst: 0,
                what: "a block graph whose dominators did not settle in jump_thread",
            });
        }

        // Collect `plain_only` across ALL blocks (including unreachable ones, since `verify` checks
        // non-plain edges on every block), and reachable incoming plain edge lists.
        let mut plain_only = crate::simplify::scratch_filled(blocks, true, wave_alloc);
        set_at(&mut plain_only, 0, false);
        for b in 0..blocks {
            let term = view.terminator(Block(to_u32(b)));
            each(view, term, |item| {
                if let Item::Edge(Edge { block: target, args: None, .. }) = item {
                    set_at(&mut plain_only, to_idx(target), false);
                }
            });
        }

        let mut unique_pred = crate::simplify::scratch_filled(blocks, NONE, wave_alloc);
        for b in 0..blocks {
            let ps = inner.preds(to_u32(b));
            let val = match ps {
                [] => NONE,
                [p] => *p,
                [_, _, ..] => MULTI_PRED,
            };
            set_at(&mut unique_pred, b, val);
        }

        let mut in_start = crate::simplify::scratch_filled(blocks + 1, 0u32, wave_alloc);
        let mut in_edges = super::scratch_vec(0, wave_alloc);
        let dummy = InEdge { pred: 0, ordinal: NONE, args_start: 0, args_len: 0 };
        if !build_csr::<InEdge, _>(&mut in_start, &mut in_edges, |v, n| with alloc = wave_alloc { v.resize(n, dummy) }, |emit| {
            for &pred in &inner.rpo {
                each(view, view.terminator(Block(pred)), |item| {
                    if let Item::Edge(Edge { block, args: Some((args_start, args_len)), ordinal }) = item {
                        emit(to_idx(block), InEdge { pred, ordinal, args_start, args_len });
                    }
                });
            }
        }) {
            return Err(SimplifyError::Refused { inst: 0, what: "incoming edge count exceeds CSR bounds" });
        }

        Ok(Self { inner, plain_only, unique_pred, in_start, in_edges, owner })
    }

    #[inline]
    fn reachable(&self, b: u32) -> bool {
        self.inner.is_reachable(b)
    }

    fn incoming_of(&self, b: u32) -> &[InEdge] {
        let idx = to_idx(b);
        let s = to_idx(at(&self.in_start, idx, 0));
        let e = to_idx(at(&self.in_start, idx + 1, 0));
        self.in_edges.get(s..e).unwrap_or(&[])
    }

    /// O(1) dominance check: whether `anc` dominates `b` (including `anc == b`).
    #[inline]
    fn is_dom(&self, b: u32, anc: u32) -> bool {
        self.inner.dominates(anc, b)
    }
}

/// CSR mapping each instruction `v` to every reachable block `b != owner[v]` that uses `v`.
struct CrossUses<'a> {
    start: crate::GuardedVec<'a, u32>,
    blocks: crate::GuardedVec<'a, u32>,
}

impl<'a> CrossUses<'a> {
    fn build<A: Allocator + Copy>(view: &View<'_>, cfg: &Cfg<'_, A>, wave_alloc: blaze_own::Alloc<'a>) -> Self {
        let len = view.len();
        let mut pairs = super::scratch_vec(0, wave_alloc);
        for &b in cfg.inner.rpo.iter() {
            for inst in view.block(Block(b)) {
                for_each_use(view, inst, |v| {
                    if at(&cfg.owner, to_idx(v), NONE) != b {
                        with alloc = wave_alloc { pairs.push((v, b)) };
                    }
                });
            }
        }
        pairs.sort_unstable();
        pairs.dedup();
        let mut start = crate::simplify::scratch_filled(len + 1, 0u32, wave_alloc);
        for &(v, _) in pairs.iter() {
            if let Some(c) = start.get_mut(to_idx(v) + 1) {
                *c += 1;
            }
        }
        for v in 0..len {
            let prev = at(&start, v, 0);
            if let Some(cur) = start.get_mut(v + 1) {
                *cur += prev;
            }
        }
        let mut blocks = super::scratch_vec(pairs.len(), wave_alloc);
        for &(_, b) in pairs.iter() {
            with alloc = wave_alloc { blocks.push(b) };
        }
        Self { start, blocks }
    }

    fn of(&self, inst: usize) -> &[u32] {
        let s = to_idx(at(&self.start, inst, 0));
        let e = to_idx(at(&self.start, inst + 1, 0));
        self.blocks.get(s..e).unwrap_or(&[])
    }
}

// ---------------------------------------------------------------------------
// Static constant & pointer non-null abstract evaluation
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum EvalVal {
    Unknown,
    Int(u128),
    /// Provably non-zero scalar integer (e.g., `ptr_addr` of a non-null pointer).
    IntNonZero,
    PtrNull,
    PtrNonNull,
}

#[inline]
fn is_nonnull_facts(facts: &ParamFactsRec) -> bool {
    (facts.bits & ParamFactsRec::NONNULL) != 0
        || (facts.deref > 0 && (facts.bits & ParamFactsRec::DEREF_OR_NULL) == 0)
}

/// Abstractly evaluates `Op::Icmp(cond, la, lb)` for scalar integer or pointer operands.
fn eval_icmp(cond: IntCond, op_ty: Ty, ptr_bits: u32, la: EvalVal, lb: EvalVal) -> EvalVal {
    if op_ty == Ty::PTR {
        match (la, lb) {
            (EvalVal::PtrNull, EvalVal::PtrNull) => {
                EvalVal::Int(u128::from(compare(cond, 0, 0, ptr_bits)))
            }
            (EvalVal::PtrNonNull, EvalVal::PtrNull) => match cond {
                IntCond::Eq | IntCond::Ult | IntCond::Ule => EvalVal::Int(0),
                IntCond::Ne | IntCond::Ugt | IntCond::Uge => EvalVal::Int(1),
                IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => EvalVal::Unknown,
            },
            (EvalVal::PtrNull, EvalVal::PtrNonNull) => match cond {
                IntCond::Eq | IntCond::Ugt | IntCond::Uge => EvalVal::Int(0),
                IntCond::Ne | IntCond::Ult | IntCond::Ule => EvalVal::Int(1),
                IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => EvalVal::Unknown,
            },
            (EvalVal::PtrNonNull, EvalVal::PtrNonNull)
            | (EvalVal::Unknown | EvalVal::Int(_) | EvalVal::IntNonZero, _)
            | (EvalVal::PtrNull | EvalVal::PtrNonNull, EvalVal::Unknown | EvalVal::Int(_) | EvalVal::IntNonZero) => EvalVal::Unknown,
        }
    } else if op_ty.is_scalar() && op_ty.is_int() {
        let width = op_ty.bits(ptr_bits);
        match (la, lb) {
            (EvalVal::Int(a), EvalVal::Int(b)) => EvalVal::Int(u128::from(compare(cond, a, b, width))),
            (EvalVal::IntNonZero, EvalVal::Int(0)) => {
                if width == 1 {
                    EvalVal::Int(u128::from(compare(cond, 1, 0, 1)))
                } else {
                    match cond {
                        IntCond::Eq | IntCond::Ult | IntCond::Ule => EvalVal::Int(0),
                        IntCond::Ne | IntCond::Ugt | IntCond::Uge => EvalVal::Int(1),
                        IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => EvalVal::Unknown,
                    }
                }
            }
            (EvalVal::Int(0), EvalVal::IntNonZero) => {
                if width == 1 {
                    EvalVal::Int(u128::from(compare(cond, 0, 1, 1)))
                } else {
                    match cond {
                        IntCond::Eq | IntCond::Ugt | IntCond::Uge => EvalVal::Int(0),
                        IntCond::Ne | IntCond::Ult | IntCond::Ule => EvalVal::Int(1),
                        IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => EvalVal::Unknown,
                    }
                }
            }
            (EvalVal::IntNonZero, EvalVal::Int(1)) => {
                if width == 1 {
                    EvalVal::Int(u128::from(compare(cond, 1, 1, 1)))
                } else {
                    match cond {
                        IntCond::Ult => EvalVal::Int(0),
                        IntCond::Uge => EvalVal::Int(1),
                        IntCond::Eq | IntCond::Ne | IntCond::Ule | IntCond::Ugt | IntCond::Slt
                        | IntCond::Sle | IntCond::Sgt | IntCond::Sge => EvalVal::Unknown,
                    }
                }
            }
            (EvalVal::Int(1), EvalVal::IntNonZero) => {
                if width == 1 {
                    EvalVal::Int(u128::from(compare(cond, 1, 1, 1)))
                } else {
                    match cond {
                        IntCond::Ugt => EvalVal::Int(0),
                        IntCond::Ule => EvalVal::Int(1),
                        IntCond::Eq | IntCond::Ne | IntCond::Ult | IntCond::Uge | IntCond::Slt
                        | IntCond::Sle | IntCond::Sgt | IntCond::Sge => EvalVal::Unknown,
                    }
                }
            }
            (EvalVal::IntNonZero, EvalVal::IntNonZero | EvalVal::Int(_))
            | (EvalVal::Int(_), EvalVal::IntNonZero)
            | (EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull, _)
            | (EvalVal::Int(_) | EvalVal::IntNonZero, EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull) => EvalVal::Unknown,
        }
    } else {
        EvalVal::Unknown
    }
}

/// Abstractly evaluates `Op::Zext`, `Op::Sext`, or `Op::Trunc` on a scalar integer.
fn eval_int_convert(op: Op, from_ty: Ty, to_ty: Ty, ptr_bits: u32, src: EvalVal) -> EvalVal {
    if !from_ty.is_scalar() || !from_ty.is_int() || !to_ty.is_scalar() || !to_ty.is_int() {
        return EvalVal::Unknown;
    }
    let from_bits = from_ty.bits(ptr_bits);
    let to_bits = to_ty.bits(ptr_bits);
    match src {
        EvalVal::Int(a) => convert(op, a, from_bits, to_bits).map_or(EvalVal::Unknown, EvalVal::Int),
        EvalVal::IntNonZero if op.int_extend_kind() != IntExtendKind::None => {
            if from_bits == 1 {
                convert(op, 1, 1, to_bits).map_or(EvalVal::Unknown, EvalVal::Int)
            } else {
                EvalVal::IntNonZero
            }
        }
        EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull | EvalVal::IntNonZero => EvalVal::Unknown,
    }
}

/// Operations recognized while deriving edge facts and decoding guards.
/// Keep the policy for unrelated opcodes in one exhaustive dispatch.
#[derive(Clone, Copy)]
enum FactOp {
    Br,
    Switch,
    Freeze,
    Not,
    Xor,
    Icmp,
    Trunc,
    And,
    Select,
    Shl,
    Extend,
    Other,
}

fn fact_op(op: Op) -> FactOp {
    match op {
        Op::Br => FactOp::Br,
        Op::Switch => FactOp::Switch,
        Op::Freeze => FactOp::Freeze,
        Op::Not => FactOp::Not,
        Op::Xor => FactOp::Xor,
        Op::Icmp => FactOp::Icmp,
        Op::Trunc => FactOp::Trunc,
        Op::And => FactOp::And,
        Op::Select => FactOp::Select,
        Op::Shl => FactOp::Shl,
        Op::Zext | Op::Sext => FactOp::Extend,
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
        | Op::Uninit | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem
        | Op::Or | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat
        | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax
        | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
        | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Fcmp
        | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast
        | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
        | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil
        | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Assume | Op::PtrAdd
        | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr
        | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy
        | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw
        | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
        | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul
        | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather
        | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project
        | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Jump | Op::Return
        | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall
        | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast
        | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample
        | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => FactOp::Other,
    }
}

/// If `cond_inst` being `when_true` proves that scalar integer `var` equals a single constant `c`,
/// returns `Some(c)`. Used to recognize two-valued niche selects such as
/// `select (icmp ule addr, 0), addr, 1` -> `{0, 1}`.
fn cond_implies_eq(view: &View<'_>, mut cond_inst: usize, mut when_true: bool, var: u32) -> Option<u128> {
    for _ in 0..4 {
        if cond_inst >= view.len() {
            return None;
        }
        let flagless = at(view.flags, cond_inst, 0) == 0;
        match fact_op(view.op(cond_inst)) {
            FactOp::Freeze => {
                cond_inst = to_idx(view.operands(cond_inst).value().0);
            }
            FactOp::Not if flagless && Ty(at(view.tys, cond_inst, 0)) == Ty::I1 => {
                cond_inst = to_idx(view.operands(cond_inst).value().0);
                when_true = !when_true;
            }
            FactOp::Icmp if flagless => {
                let mut o = view.operands(cond_inst);
                let raw_cond = o.int_cond();
                let lhs = o.value().0;
                let rhs = o.value().0;
                let op_ty = Ty(at(view.tys, to_idx(lhs), 0));
                if !op_ty.is_scalar() || !op_ty.is_int() {
                    return None;
                }
                let eff = if when_true { raw_cond } else { raw_cond.invert() };
                return match eff {
                    IntCond::Eq => {
                        if lhs == var {
                            unsigned_const(view, to_idx(rhs))
                        } else if rhs == var {
                            unsigned_const(view, to_idx(lhs))
                        } else {
                            None
                        }
                    }
                    IntCond::Ule => {
                        if lhs == var && unsigned_const(view, to_idx(rhs)) == Some(0) {
                            Some(0)
                        } else {
                            None
                        }
                    }
                    IntCond::Uge => {
                        if rhs == var && unsigned_const(view, to_idx(lhs)) == Some(0) {
                            Some(0)
                        } else {
                            None
                        }
                    }
                    IntCond::Ne | IntCond::Ult | IntCond::Ugt | IntCond::Slt | IntCond::Sle | IntCond::Sgt
                    | IntCond::Sge => None,
                };
            }
            FactOp::Br | FactOp::Switch | FactOp::Not | FactOp::Xor | FactOp::Icmp | FactOp::Trunc
            | FactOp::And | FactOp::Select | FactOp::Shl | FactOp::Extend | FactOp::Other => return None,
        }
    }
    None
}

/// If scalar integer instruction `inst` can only ever evaluate to one of two distinct constants
/// `(a, b)`, returns `Some((a, b))`. Never relies on `Op::Uninit` being consistent across uses.
fn two_const_range(view: &View<'_>, mut inst: usize) -> Option<(u128, u128)> {
    for _ in 0..4 {
        if inst >= view.len() {
            return None;
        }
        let op = view.op(inst);
        if op == Op::Uninit {
            return None;
        }
        let ty = Ty(at(view.tys, inst, 0));
        if !ty.is_scalar() || !ty.is_int() {
            return None;
        }
        if ty == Ty::I1 {
            return Some((0, 1));
        }
        let flagless = at(view.flags, inst, 0) == 0;
        match fact_op(op) {
            FactOp::Freeze => {
                inst = to_idx(view.operands(inst).value().0);
            }
            FactOp::Extend if flagless && op.int_extend_kind() == IntExtendKind::Zero => {
                inst = to_idx(view.operands(inst).value().0);
            }
            FactOp::And if flagless => {
                let mut o = view.operands(inst);
                let a = to_idx(o.value().0);
                let b = to_idx(o.value().0);
                if unsigned_const(view, a) == Some(1) || unsigned_const(view, b) == Some(1) {
                    return Some((0, 1));
                }
                return None;
            }
            FactOp::Select => {
                let mut o = view.operands(inst);
                let cond = to_idx(o.value().0);
                let t_v = to_idx(o.value().0);
                let f_v = to_idx(o.value().0);
                let t_c = unsigned_const(view, t_v);
                let f_c = unsigned_const(view, f_v);
                if let (Some(a), Some(b)) = (t_c, f_c) {
                    return if a != b { Some((a, b)) } else { None };
                }
                if let Some(b) = f_c {
                    if t_v < view.len() && view.op(t_v) != Op::Uninit {
                        if let Some(a) = cond_implies_eq(view, cond, true, to_u32(t_v)) {
                            return if a != b { Some((a, b)) } else { None };
                        }
                    }
                }
                if let Some(a) = t_c {
                    if f_v < view.len() && view.op(f_v) != Op::Uninit {
                        if let Some(b) = cond_implies_eq(view, cond, false, to_u32(f_v)) {
                            return if a != b { Some((a, b)) } else { None };
                        }
                    }
                }
                return None;
            }
            FactOp::Br | FactOp::Switch | FactOp::Not | FactOp::Xor | FactOp::Icmp | FactOp::Trunc
            | FactOp::And | FactOp::Shl | FactOp::Extend | FactOp::Other => return None,
        }
    }
    None
}

/// Small stack-allocated table of edge-refined value facts valid along a CFG edge or dominated region.
const MAX_EDGE_FACTS: usize = 8;

#[derive(Clone, Copy)]
struct EdgeFacts {
    items: [(u32, EvalVal); MAX_EDGE_FACTS],
    len: usize,
}

impl EdgeFacts {
    #[inline]
    fn empty() -> Self {
        Self { items: [(NONE, EvalVal::Unknown); MAX_EDGE_FACTS], len: 0 }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn is_full(&self) -> bool {
        self.len >= MAX_EDGE_FACTS
    }

    fn push(&mut self, v: u32, val: EvalVal) {
        if val == EvalVal::Unknown {
            return;
        }
        for i in 0..self.len {
            let (cur_v, cur_val) = at(&self.items, i, (NONE, EvalVal::Unknown));
            if cur_v == v {
                if cur_val == EvalVal::IntNonZero && matches!(val, EvalVal::Int(_)) {
                    set_at(&mut self.items, i, (v, val));
                }
                return;
            }
        }
        if self.len < MAX_EDGE_FACTS {
            set_at(&mut self.items, self.len, (v, val));
            self.len += 1;
        }
    }

    #[inline]
    fn lookup(&self, v: u32, global_vals: &[EvalVal]) -> EvalVal {
        for i in 0..self.len {
            let (fv, fval) = at(&self.items, i, (NONE, EvalVal::Unknown));
            if fv == v {
                return fval;
            }
        }
        at(global_vals, to_idx(v), EvalVal::Unknown)
    }
}

/// Records sound value facts implied by taking this incoming edge.
fn derive_edge_facts(
    view: &View<'_>,
    edge: InEdge,
    global_vals: &[EvalVal],
    out: &mut EdgeFacts,
) {
    let pred_term = view.terminator(Block(edge.pred));
    let ordinal = edge.ordinal;
    let is_stable = |v: u32| -> bool {
        let idx = to_idx(v);
        idx < view.len() && view.op(idx) != Op::Uninit
    };

    match fact_op(view.op(pred_term)) {
        FactOp::Br => {
            let mut cond_v = view.operands(pred_term).value().0;
            let mut taken_true = ordinal == 0;
            if is_stable(cond_v) {
                out.push(cond_v, EvalVal::Int(u128::from(taken_true)));
            }
            for _ in 0..4 {
                let idx = to_idx(cond_v);
                if idx >= view.len() {
                    return;
                }
                let flagless = at(view.flags, idx, 0) == 0;
                match fact_op(view.op(idx)) {
                    FactOp::Freeze => {
                        cond_v = view.operands(idx).value().0;
                    }
                    FactOp::Not if flagless && Ty(at(view.tys, idx, 0)) == Ty::I1 => {
                        cond_v = view.operands(idx).value().0;
                        taken_true = !taken_true;
                        if is_stable(cond_v) {
                            out.push(cond_v, EvalVal::Int(u128::from(taken_true)));
                        }
                    }
                    FactOp::Xor if flagless && Ty(at(view.tys, idx, 0)) == Ty::I1 => {
                        let mut o = view.operands(idx);
                        let a = o.value().0;
                        let b = o.value().0;
                        let av = at(global_vals, to_idx(a), EvalVal::Unknown);
                        let bv = at(global_vals, to_idx(b), EvalVal::Unknown);
                        if av == EvalVal::Int(1) {
                            cond_v = b;
                            taken_true = !taken_true;
                        } else if bv == EvalVal::Int(1) {
                            cond_v = a;
                            taken_true = !taken_true;
                        } else if av == EvalVal::Int(0) {
                            cond_v = b;
                        } else if bv == EvalVal::Int(0) {
                            cond_v = a;
                        } else {
                            return;
                        }
                        if is_stable(cond_v) {
                            out.push(cond_v, EvalVal::Int(u128::from(taken_true)));
                        }
                    }
                    FactOp::Br | FactOp::Switch | FactOp::Not | FactOp::Xor | FactOp::Icmp | FactOp::Trunc
                    | FactOp::And | FactOp::Select | FactOp::Shl | FactOp::Extend | FactOp::Other => break,
                }
            }

            let cond_idx = to_idx(cond_v);
            if cond_idx >= view.len() || at(view.flags, cond_idx, 0) != 0 {
                return;
            }
            match fact_op(view.op(cond_idx)) {
                FactOp::Icmp => {
                    let mut o = view.operands(cond_idx);
                    let raw_cond = o.int_cond();
                    let lhs = o.value().0;
                    let rhs = o.value().0;
                    let eff = if taken_true { raw_cond } else { raw_cond.invert() };
                    let op_ty = Ty(at(view.tys, to_idx(lhs), 0));
                    let lval = at(global_vals, to_idx(lhs), EvalVal::Unknown);
                    let rval = at(global_vals, to_idx(rhs), EvalVal::Unknown);

                    if op_ty == Ty::PTR {
                        match eff {
                            IntCond::Eq => {
                                if rval == EvalVal::PtrNull && is_stable(lhs) {
                                    out.push(lhs, EvalVal::PtrNull);
                                } else if lval == EvalVal::PtrNull && is_stable(rhs) {
                                    out.push(rhs, EvalVal::PtrNull);
                                }
                            }
                            IntCond::Ne => {
                                if rval == EvalVal::PtrNull && is_stable(lhs) {
                                    out.push(lhs, EvalVal::PtrNonNull);
                                } else if lval == EvalVal::PtrNull && is_stable(rhs) {
                                    out.push(rhs, EvalVal::PtrNonNull);
                                }
                            }
                            IntCond::Ule if rval == EvalVal::PtrNull && is_stable(lhs) => {
                                out.push(lhs, EvalVal::PtrNull);
                            }
                            IntCond::Uge if lval == EvalVal::PtrNull && is_stable(rhs) => {
                                out.push(rhs, EvalVal::PtrNull);
                            }
                            IntCond::Ugt if rval == EvalVal::PtrNull && is_stable(lhs) => {
                                out.push(lhs, EvalVal::PtrNonNull);
                            }
                            IntCond::Ult if lval == EvalVal::PtrNull && is_stable(rhs) => {
                                out.push(rhs, EvalVal::PtrNonNull);
                            }
                            IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge | IntCond::Slt
                            | IntCond::Sle | IntCond::Sgt | IntCond::Sge => {}
                        }
                    } else if op_ty.is_scalar() && op_ty.is_int() {
                        let width = op_ty.bits(view.head.ptr_bits);
                        let push_int = |var: u32, refined: EvalVal, out: &mut EdgeFacts| {
                            out.push(var, refined);
                            let v_idx = to_idx(var);
                            if v_idx < view.len() && view.op(v_idx) == Op::PtrAddr {
                                let ptr_v = view.operands(v_idx).value().0;
                                if is_stable(ptr_v) {
                                    match refined {
                                        EvalVal::Int(0) => out.push(ptr_v, EvalVal::PtrNull),
                                        EvalVal::Int(_) | EvalVal::IntNonZero => {
                                            out.push(ptr_v, EvalVal::PtrNonNull);
                                        }
                                        EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull => {}
                                    }
                                }
                            }
                        };

                        let refine_var_vs_const =
                            |var: u32, c: u128, var_on_left: bool, out: &mut EdgeFacts| {
                                if !is_stable(var) {
                                    return;
                                }
                                if let Some((a, b)) = two_const_range(view, to_idx(var)) {
                                    let a_ok = if var_on_left {
                                        compare(eff, a, c, width)
                                    } else {
                                        compare(eff, c, a, width)
                                    };
                                    let b_ok = if var_on_left {
                                        compare(eff, b, c, width)
                                    } else {
                                        compare(eff, c, b, width)
                                    };
                                    if a_ok && !b_ok {
                                        push_int(var, EvalVal::Int(a), out);
                                        return;
                                    } else if !a_ok && b_ok {
                                        push_int(var, EvalVal::Int(b), out);
                                        return;
                                    }
                                }
                                let cond = if var_on_left { eff } else { eff.swap() };
                                match cond {
                                    IntCond::Eq => push_int(var, EvalVal::Int(c), out),
                                    IntCond::Ule if c == 0 => push_int(var, EvalVal::Int(0), out),
                                    IntCond::Ne | IntCond::Ugt if c == 0 => {
                                        let v = if width == 1 {
                                            EvalVal::Int(1)
                                        } else {
                                            EvalVal::IntNonZero
                                        };
                                        push_int(var, v, out);
                                    }
                                    IntCond::Ne | IntCond::Ult | IntCond::Ule | IntCond::Ugt
                                    | IntCond::Uge | IntCond::Slt | IntCond::Sle | IntCond::Sgt
                                    | IntCond::Sge => {}
                                }
                            };

                        if let EvalVal::Int(c) = rval {
                            refine_var_vs_const(lhs, c, true, out);
                        } else if let EvalVal::Int(c) = lval {
                            refine_var_vs_const(rhs, c, false, out);
                        }
                    }
                }
                FactOp::Trunc => {
                    let src = view.operands(cond_idx).value().0;
                    if is_stable(src) {
                        if let Some((a, b)) = two_const_range(view, to_idx(src)) {
                            let a_ok = ((a & 1) != 0) == taken_true;
                            let b_ok = ((b & 1) != 0) == taken_true;
                            if a_ok && !b_ok {
                                out.push(src, EvalVal::Int(a));
                            } else if !a_ok && b_ok {
                                out.push(src, EvalVal::Int(b));
                            }
                        }
                    }
                }
                FactOp::Br | FactOp::Switch | FactOp::Freeze | FactOp::Not | FactOp::Xor | FactOp::And
                | FactOp::Select | FactOp::Shl | FactOp::Extend | FactOp::Other => {}
            }
        }
        FactOp::Switch => {
            let mut o = view.operands(pred_term);
            let scrut = o.value();
            if !is_stable(scrut.0) {
                return;
            }
            let width = Ty(at(view.tys, scrut.index(), 0)).bits(view.head.ptr_bits);
            let _default = o.target();
            if ordinal >= 1 {
                // The CSR edge already locates the case: constant, block, argc,
                // then args. Scanning from case zero per successor is quadratic.
                let words = to_idx(Ty(at(view.tys, scrut.index(), 0)).const_words());
                if let Some(end) = edge.args_start.checked_sub(2) {
                    if let Some(start) = end.checked_sub(words) {
                        if let Some(bits) = view.extra.get(start..end) {
                            out.push(scrut.0, EvalVal::Int(wide_value(bits, width)));
                        }
                    }
                }
            } else if let Some((a, b)) = two_const_range(view, scrut.index()) {
                let mut seen_a = false;
                let mut seen_b = false;
                for (words, _) in o.cases(scrut) {
                    let cv = wide_value(words, width);
                    if cv == a {
                        seen_a = true;
                    }
                    if cv == b {
                        seen_b = true;
                    }
                }
                if seen_a && !seen_b {
                    out.push(scrut.0, EvalVal::Int(b));
                } else if !seen_a && seen_b {
                    out.push(scrut.0, EvalVal::Int(a));
                }
            }
        }
        FactOp::Freeze | FactOp::Not | FactOp::Xor | FactOp::Icmp | FactOp::Trunc | FactOp::And
        | FactOp::Select | FactOp::Shl | FactOp::Extend | FactOp::Other => {}
    }
}

/// Walks up to 6 dominators from `cur`, collecting branch facts from every unique-incoming-edge
/// block that dominates `cur`. Sound because every path from entry (and from each refined SSA
/// value's definition) to `cur` must traverse each such unique incoming edge.
fn collect_dom_edge_facts<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    mut cur: u32,
    global_vals: &[EvalVal],
    out: &mut EdgeFacts,
) {
    for _ in 0..6 {
        if cur == 0 || cur == NONE || out.is_full() {
            break;
        }
        if at(&cfg.plain_only, to_idx(cur), false) {
            let in_edges = cfg.incoming_of(cur);
            if let [sole] = in_edges {
                if sole.pred != cur && at(&cfg.unique_pred, to_idx(cur), NONE) == sole.pred {
                    derive_edge_facts(view, *sole, global_vals, out);
                }
            }
        }
        let parent = at(&cfg.inner.idom, to_idx(cur), NONE);
        if parent == NONE || parent == cur {
            break;
        }
        cur = parent;
    }
}

/// Abstractly evaluates a pure / value-producing instruction `inst` using `lookup`.
fn eval_pure_inst(view: &View<'_>, inst: usize, lookup: impl Fn(u32) -> EvalVal) -> EvalVal {
    let op = view.op(inst);
    let ty = Ty(at(view.tys, inst, 0));
    let flagless = at(view.flags, inst, 0) == 0;
    match op {
        Op::Iconst | Op::IconstWide => match unsigned_const(view, inst) {
            Some(v) => EvalVal::Int(v),
            None => EvalVal::Unknown,
        },
        Op::Null => EvalVal::PtrNull,
        Op::SlotAddr | Op::DataAddr | Op::FuncAddr | Op::TlsAddr => EvalVal::PtrNonNull,
        Op::Freeze => lookup(view.operands(inst).value().0),
        Op::PtrAddr | Op::Expose => match lookup(view.operands(inst).value().0) {
            EvalVal::PtrNull => EvalVal::Int(0),
            EvalVal::PtrNonNull => EvalVal::IntNonZero,
            EvalVal::Unknown | EvalVal::Int(_) | EvalVal::IntNonZero => EvalVal::Unknown,
        },
        Op::FromExposed if ty == Ty::PTR => match lookup(view.operands(inst).value().0) {
            EvalVal::Int(0) => EvalVal::PtrNull,
            EvalVal::Int(_) | EvalVal::IntNonZero => EvalVal::PtrNonNull,
            EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull => EvalVal::Unknown,
        },
        Op::PtrWithAddr if ty == Ty::PTR => {
            let mut o = view.operands(inst);
            let _base = o.value();
            match lookup(o.value().0) {
                EvalVal::Int(0) => EvalVal::PtrNull,
                EvalVal::Int(_) | EvalVal::IntNonZero => EvalVal::PtrNonNull,
                EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull => EvalVal::Unknown,
            }
        }
        Op::PtrAdd if ty == Ty::PTR => {
            let mut o = view.operands(inst);
            let base = lookup(o.value().0);
            let by = lookup(o.value().0);
            let flags = view.flags(inst);
            if base == EvalVal::PtrNonNull
                && (flags.contains(Flags::INBOUNDS) || flags.contains(Flags::NUW) || by == EvalVal::Int(0))
            {
                EvalVal::PtrNonNull
            } else if base == EvalVal::PtrNull && by == EvalVal::Int(0) {
                EvalVal::PtrNull
            } else {
                EvalVal::Unknown
            }
        }
        Op::Icmp if flagless => {
            let mut o = view.operands(inst);
            let cond = o.int_cond();
            let a_v = o.value().0;
            let b_v = o.value().0;
            let op_ty = Ty(at(view.tys, to_idx(a_v), 0));
            eval_icmp(cond, op_ty, view.head.ptr_bits, lookup(a_v), lookup(b_v))
        }
        Op::Zext | Op::Sext | Op::Trunc if flagless => {
            let a_v = view.operands(inst).value().0;
            let from_ty = Ty(at(view.tys, to_idx(a_v), 0));
            eval_int_convert(op, from_ty, ty, view.head.ptr_bits, lookup(a_v))
        }
        Op::Bitcast if flagless && ty.is_scalar() && ty.is_int() => {
            let a_v = view.operands(inst).value().0;
            let from_ty = Ty(at(view.tys, to_idx(a_v), 0));
            if from_ty.is_scalar() && from_ty.is_int() {
                lookup(a_v)
            } else {
                EvalVal::Unknown
            }
        }
        Op::Neg | Op::Not if flagless && ty.is_scalar() && ty.is_int() => {
            let width = ty.bits(view.head.ptr_bits);
            let a_v = view.operands(inst).value().0;
            match lookup(a_v) {
                EvalVal::Int(a) => unary(op, a, width).map_or(EvalVal::Unknown, EvalVal::Int),
                EvalVal::IntNonZero if op == Op::Not && width == 1 => EvalVal::Int(0),
                EvalVal::IntNonZero if op == Op::Neg => {
                    if width == 1 {
                        EvalVal::Int(1)
                    } else {
                        EvalVal::IntNonZero
                    }
                }
                EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull | EvalVal::IntNonZero => EvalVal::Unknown,
            }
        }
        Op::Or if ty.is_scalar() && ty.is_int() => {
            let width = ty.bits(view.head.ptr_bits);
            let all_ones = mask(width);
            let mut o = view.operands(inst);
            let a_v = o.value().0;
            let b_v = o.value().0;
            match (lookup(a_v), lookup(b_v)) {
                (EvalVal::Int(a), EvalVal::Int(b)) => EvalVal::Int(a | b),
                (EvalVal::Int(v), _) | (_, EvalVal::Int(v)) if v == all_ones => EvalVal::Int(all_ones),
                (EvalVal::Int(0), x) | (x, EvalVal::Int(0)) => x,
                (EvalVal::IntNonZero, _) | (_, EvalVal::IntNonZero) => {
                    if width == 1 {
                        EvalVal::Int(1)
                    } else {
                        EvalVal::IntNonZero
                    }
                }
                (EvalVal::Int(_), _) | (_, EvalVal::Int(_)) => EvalVal::IntNonZero,
                (EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull,
                 EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull) => EvalVal::Unknown,
            }
        }
        Op::And if flagless && ty.is_scalar() && ty.is_int() => {
            let width = ty.bits(view.head.ptr_bits);
            let all_ones = mask(width);
            let mut o = view.operands(inst);
            let a_v = o.value().0;
            let b_v = o.value().0;
            match (lookup(a_v), lookup(b_v)) {
                (EvalVal::Int(a), EvalVal::Int(b)) => EvalVal::Int(a & b),
                (EvalVal::Int(0), _) | (_, EvalVal::Int(0)) => EvalVal::Int(0),
                (EvalVal::Int(v), x) | (x, EvalVal::Int(v)) if v == all_ones => x,
                (EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull | EvalVal::IntNonZero, _)
                | (EvalVal::Int(_), EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull | EvalVal::IntNonZero) => EvalVal::Unknown,
            }
        }
        Op::Xor if flagless && ty.is_scalar() && ty.is_int() => {
            let width = ty.bits(view.head.ptr_bits);
            let mut o = view.operands(inst);
            let a_v = o.value().0;
            let b_v = o.value().0;
            match (lookup(a_v), lookup(b_v)) {
                (EvalVal::Int(a), EvalVal::Int(b)) => EvalVal::Int(a ^ b),
                (EvalVal::Int(0), x) | (x, EvalVal::Int(0)) => x,
                (EvalVal::IntNonZero, EvalVal::Int(b)) | (EvalVal::Int(b), EvalVal::IntNonZero)
                    if width == 1 =>
                {
                    EvalVal::Int(1 ^ b)
                }
                (EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull | EvalVal::IntNonZero, _)
                | (EvalVal::Int(_), EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull | EvalVal::IntNonZero) => EvalVal::Unknown,
            }
        }
        Op::Add | Op::Sub | Op::Mul | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umin
        | Op::Umax | Op::Smin | Op::Smax
            if flagless && ty.is_scalar() && ty.is_int() =>
        {
            let mut o = view.operands(inst);
            let a_v = o.value().0;
            let b_v = o.value().0;
            match (lookup(a_v), lookup(b_v)) {
                (EvalVal::Int(a), EvalVal::Int(b)) => match binary(op, a, b, ty.bits(view.head.ptr_bits)) {
                    Ok(res) => EvalVal::Int(res),
                    Err(_) => EvalVal::Unknown,
                },
                (EvalVal::Int(0), x) | (x, EvalVal::Int(0)) if op == Op::Add => x,
                (x, EvalVal::Int(0)) if op == Op::Sub => x,
                (EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull | EvalVal::IntNonZero, _)
                | (EvalVal::Int(_), EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull | EvalVal::IntNonZero) => EvalVal::Unknown,
            }
        }
        Op::Select => {
            let mut o = view.operands(inst);
            let c_v = o.value().0;
            let a_v = o.value().0;
            let b_v = o.value().0;
            match lookup(c_v) {
                EvalVal::Int(c) => lookup(if c != 0 { a_v } else { b_v }),
                EvalVal::IntNonZero => lookup(a_v),
                EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull => {
                    let la = lookup(a_v);
                    let lb = lookup(b_v);
                    let is_nonzero = |x: EvalVal| matches!(x, EvalVal::IntNonZero) || matches!(x, EvalVal::Int(v) if v != 0);
                    if la == lb {
                        la
                    } else if ty.is_scalar() && ty.is_int() && is_nonzero(la) && is_nonzero(lb) {
                        if ty == Ty::I1 { EvalVal::Int(1) } else { EvalVal::IntNonZero }
                    } else {
                        EvalVal::Unknown
                    }
                }
            }
        }
        Op::Param | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Uninit | Op::Add | Op::Sub | Op::Mul
        | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not
        | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat
        | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax
        | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
        | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp
        | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp
        | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum
        | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt
        | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd
        | Op::Assume | Op::PtrAdd | Op::FromExposed | Op::PtrWithAddr | Op::SlotLive | Op::SlotDead
        | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad
        | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract | Op::Insert
        | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr
        | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax
        | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad
        | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic
        | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Jump
        | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect
        | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled
        | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard
        | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore
        | Op::Br | Op::Switch => EvalVal::Unknown,
    }
}

/// Evaluates `Op::Br` or `Op::Switch` terminator `term` under `lookup`, returning its resolved
/// target ordinal when statically decided.
fn eval_terminator_static(view: &View<'_>, term: usize, lookup: impl Fn(u32) -> EvalVal) -> Option<u32> {
    match fact_op(view.op(term)) {
        FactOp::Br => {
            let cond = view.operands(term).value().0;
            match lookup(cond) {
                EvalVal::Int(v) => Some(if v != 0 { 0u32 } else { 1u32 }),
                EvalVal::IntNonZero => Some(0u32),
                EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull => None,
            }
        }
        FactOp::Switch => {
            let mut o = view.operands(term);
            let scrutinee = o.value();
            let width = Ty(at(view.tys, scrutinee.index(), 0)).bits(view.head.ptr_bits);
            let _default = o.target();
            match lookup(scrutinee.0) {
                EvalVal::Int(v) => Some(switch_ordinal_for_const(view, term, v)),
                EvalVal::IntNonZero if width == 1 => Some(switch_ordinal_for_const(view, term, 1)),
                EvalVal::IntNonZero => {
                    let all_zero = o.cases(scrutinee).all(|(words, _)| wide_value(words, width) == 0);
                    if all_zero { Some(0) } else { None }
                }
                EvalVal::Unknown | EvalVal::PtrNull | EvalVal::PtrNonNull => None,
            }
        }
        FactOp::Freeze | FactOp::Not | FactOp::Xor | FactOp::Icmp | FactOp::Trunc | FactOp::And
        | FactOp::Select | FactOp::Shl | FactOp::Extend | FactOp::Other => None,
    }
}

fn is_nonneg_int(view: &View<'_>, inst: usize) -> bool {
    if inst >= view.len() {
        return false;
    }
    // Verified Zext strictly widens its operand, so the result's sign bit is clear.
    view.op(inst) == Op::Zext || signed_const(view, inst).is_some_and(|c| c >= 0)
}

/// The bound must be fixed across backedges. INBOUNDS permits negative
/// offsets, so inequality alone needs an independent forward-order proof.
fn fixed_forward_end<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    hdr: u32,
    end: usize,
    off: usize,
    unsigned_less: bool,
) -> bool {
    let owner = at(&cfg.owner, end, NONE);
    owner != hdr && cfg.is_dom(hdr, owner)
        && Ty(at(view.tys, off, 0)).bits(view.head.ptr_bits) == view.head.ptr_bits
        && (unsigned_less || view.flags(end).contains(Flags::NUW) || is_nonneg_int(view, off))
}

/// Prove divisibility in the unsigned pointer-width domain. The caller
/// separately proves forward ordering and invariance of the bound.
fn offset_is_step_multiple(
    view: &View<'_>,
    off: usize,
    step: i128,
    step_u128: u128,
) -> bool {
    if step <= 0 || step_u128 == 0 {
        return false;
    }
    if step == 1 {
        return true;
    }
    let ptr_bits = view.head.ptr_bits;
    let mut stack = [(0usize, 0u8); 16];
    let mut sp = 1usize;
    set_at(&mut stack, 0, (off, 4u8));

    // Bounded iterative DFS (max depth 4 -> at most 31 nodes visited, max stack depth 5).
    for _ in 0..32 {
        if sp == 0 {
            return true;
        }
        sp -= 1;
        let (cur, depth) = at(&stack, sp, (usize::MAX, 0));
        if cur >= view.len() {
            return false;
        }
        if let Some(c) = signed_const(view, cur) {
            if c < 0 {
                return false;
            }
            if c % step != 0 {
                return false;
            }
            continue;
        }
        if depth == 0 {
            return false;
        }
        let flags = view.flags(cur);
        match view.op(cur) {
            Op::Freeze | Op::Zext | Op::Sext if flags == Flags::NONE => {
                if sp >= stack.len() {
                    return false;
                }
                let inner = to_idx(view.operands(cur).value().0);
                if view.op(cur) == Op::Sext && !step_u128.is_power_of_two() && !is_nonneg_int(view, inner) {
                    return false;
                }
                set_at(&mut stack, sp, (inner, depth - 1));
                sp += 1;
            }
            Op::Shl => {
                let mut o = view.operands(cur);
                let _v = o.value();
                let sh_idx = to_idx(o.value().0);
                let ok = signed_const(view, sh_idx).is_some_and(|sh| {
                    sh >= 0
                        && sh < i128::from(Ty(at(view.tys, cur, 0)).bits(ptr_bits))
                        && u32::try_from(sh)
                            .ok()
                            .and_then(|sh_u32| 1u128.checked_shl(sh_u32))
                            .is_some_and(|stride| (stride % step_u128) == 0)
                });
                if !ok {
                    return false;
                }
            }
            Op::Mul => {
                let mut o = view.operands(cur);
                let a = to_idx(o.value().0);
                let b = to_idx(o.value().0);
                let multiple = |idx: usize| signed_const(view, idx).is_some_and(|m| m > 0 && m % step == 0);
                let other = if multiple(a) {
                    b
                } else if multiple(b) {
                    a
                } else {
                    return false;
                };
                // Wrapping can change the residue modulo step. NSW alone also permits
                // negative products, whose unsigned value is not a multiple of a non-power-of-two
                // step even under an unsigned `<` guard with `PtrAdd[NUW]`.
                if !(flags.contains(Flags::NUW)
                    || (flags.contains(Flags::NSW) && is_nonneg_int(view, other)))
                {
                    return false;
                }
            }
            Op::And => {
                if !step_u128.is_power_of_two() {
                    return false;
                }
                let mut o = view.operands(cur);
                let a = to_idx(o.value().0);
                let b = to_idx(o.value().0);
                let low_mask = step_u128 - 1;
                let a_ok = unsigned_const(view, a).is_some_and(|m| (m & low_mask) == 0);
                let b_ok = unsigned_const(view, b).is_some_and(|m| (m & low_mask) == 0);
                if !(a_ok || b_ok) {
                    return false;
                }
            }
            Op::Add | Op::Sub => {
                let mut o = view.operands(cur);
                let a = to_idx(o.value().0);
                let b = to_idx(o.value().0);
                if view.op(cur) == Op::Sub {
                    if let (Some(ca), Some(cb)) = (signed_const(view, a), signed_const(view, b)) {
                        if ca < cb {
                            return false;
                        }
                    }
                }
                let preserves_div = step_u128.is_power_of_two() || flags.contains(Flags::NUW);
                if !preserves_div || sp + 2 > stack.len() {
                    return false;
                }
                set_at(&mut stack, sp, (b, depth - 1));
                set_at(&mut stack, sp + 1, (a, depth - 1));
                sp += 2;
            }
            Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst
            | Op::Null | Op::Uninit | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::Or
            | Op::Xor | Op::Not | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi
            | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin
            | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow | Op::SaddOverflow
            | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Clz
            | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Select
            | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi
            | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv
            | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign
            | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest
            | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze | Op::Assume | Op::PtrAdd
            | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
            | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Load
            | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad
            | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract
            | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul
            | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax
            | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin
            | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather
            | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm
            | Op::Project | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Jump
            | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume
            | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr
            | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
            | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery
            | Op::DynAlloca | Op::StackSave | Op::StackRestore => return false,
        }
    }
    sp == 0
}

/// Result of recognizing a branch edge `(term_inst, ordinal)` as guarding `ptr_v != end_v` or
/// `ptr_v < end_v` (unsigned).
#[derive(Clone, Copy, Debug)]
struct PtrEndGuard {
    end_v: u32,
    is_ult: bool,
}

/// Decode the comparison implied by this edge through boolean negation and freeze.
fn branch_icmp(view: &View<'_>, term_inst: usize, ordinal: u32) -> Option<(IntCond, u32, u32)> {
    if term_inst >= view.len() || view.op(term_inst) != Op::Br || ordinal > 1 {
        return None;
    }
    let mut cond_v = view.operands(term_inst).value().0;
    let mut taken_true = ordinal == 0;
    for _ in 0..4 {
        let idx = to_idx(cond_v);
        if idx >= view.len() {
            return None;
        }
        let flagless = at(view.flags, idx, 0) == 0;
        match fact_op(view.op(idx)) {
            FactOp::Freeze => {
                cond_v = view.operands(idx).value().0;
            }
            FactOp::Not if flagless && Ty(at(view.tys, idx, 0)) == Ty::I1 => {
                cond_v = view.operands(idx).value().0;
                taken_true = !taken_true;
            }
            FactOp::Br | FactOp::Switch | FactOp::Not | FactOp::Xor | FactOp::Icmp | FactOp::Trunc
            | FactOp::And | FactOp::Select | FactOp::Shl | FactOp::Extend | FactOp::Other => break,
        }
    }
    let cond_idx = to_idx(cond_v);
    if cond_idx >= view.len() || view.op(cond_idx) != Op::Icmp || at(view.flags, cond_idx, 0) != 0 {
        return None;
    }
    let mut co = view.operands(cond_idx);
    let raw_cond = co.int_cond();
    let eff = if taken_true { raw_cond } else { raw_cond.invert() };
    let lhs = co.value().0;
    let rhs = co.value().0;
    Some((eff, lhs, rhs))
}

/// Checks whether taking branch `ordinal` out of `Op::Br` terminator `term_inst` guarantees
/// `ptr_v != end_v` or `ptr_v < end_v` (unsigned), returning `Some(PtrEndGuard)`.
fn match_ptr_end_guard(
    view: &View<'_>,
    term_inst: usize,
    ordinal: u32,
    ptr_v: u32,
) -> Option<PtrEndGuard> {
    let (eff, raw_lhs, raw_rhs) = branch_icmp(view, term_inst, ordinal)?;
    let cmp_ty = Ty(at(view.tys, to_idx(raw_lhs), 0));
    let ptr_int_cmp = cmp_ty.is_scalar()
        && cmp_ty.is_int()
        && cmp_ty.bits(view.head.ptr_bits) == view.head.ptr_bits;
    if cmp_ty != Ty::PTR && !ptr_int_cmp {
        return None;
    }
    let strip_ptr_addr = |v: u32| -> u32 {
        let idx = to_idx(v);
        if cmp_ty != Ty::PTR && idx < view.len() && view.op(idx) == Op::PtrAddr {
            view.operands(idx).value().0
        } else {
            v
        }
    };
    let lhs = strip_ptr_addr(raw_lhs);
    let rhs = strip_ptr_addr(raw_rhs);
    let (end_v, p_on_left) = if lhs == ptr_v {
        (rhs, true)
    } else if rhs == ptr_v {
        (lhs, false)
    } else {
        return None;
    };
    let cmp = if p_on_left { eff } else { eff.swap() };
    match cmp {
        IntCond::Ne => Some(PtrEndGuard { end_v, is_ult: false }),
        IntCond::Ult => Some(PtrEndGuard { end_v, is_ult: true }),
        IntCond::Eq | IntCond::Ule | IntCond::Ugt | IntCond::Uge | IntCond::Slt | IntCond::Sle
        | IntCond::Sgt | IntCond::Sge => None,
    }
}

/// Checks whether taking branch `ordinal` out of `Op::Br` terminator `term_inst` guarantees
/// `end_off != 0` (directly on `end_off`, or on `x` when `end_off = Shl[NUW|NSW](x, sh)` with
/// `0 <= sh < ptr_bits`), implying `entry_base != PtrAdd[INBOUNDS|NUW](entry_base, end_off)`.
fn match_nonzero_len_guard(
    view: &View<'_>,
    term_inst: usize,
    ordinal: u32,
    end_off: usize,
) -> bool {
    if end_off >= view.len() {
        return false;
    }
    let Some((eff, lhs, rhs)) = branch_icmp(view, term_inst, ordinal) else {
        return false;
    };
    let cmp_ty = Ty(at(view.tys, to_idx(lhs), 0));
    if !cmp_ty.is_scalar() || !cmp_ty.is_int() {
        return false;
    }

    let nonzero_var = match eff {
        IntCond::Ne => {
            if unsigned_const(view, to_idx(rhs)) == Some(0) {
                Some(lhs)
            } else if unsigned_const(view, to_idx(lhs)) == Some(0) {
                Some(rhs)
            } else {
                None
            }
        }
        IntCond::Ugt | IntCond::Sgt if unsigned_const(view, to_idx(rhs)) == Some(0) => Some(lhs),
        IntCond::Ult | IntCond::Slt if unsigned_const(view, to_idx(lhs)) == Some(0) => Some(rhs),
        IntCond::Eq | IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge | IntCond::Slt
        | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
    };
    let Some(nz_v) = nonzero_var else {
        return false;
    };
    let mut cur = end_off;
    let ptr_bits = view.head.ptr_bits;
    for _ in 0..4 {
        if cur >= view.len() {
            return false;
        }
        if to_u32(cur) == nz_v {
            // The comparison and the end offset can observe different bits
            // of Uninit, even when one use is underneath a Freeze.
            return view.op(cur) != Op::Uninit;
        }
        let flags = view.flags(cur);
        match fact_op(view.op(cur)) {
            FactOp::Freeze | FactOp::Extend if flags == Flags::NONE => {
                cur = to_idx(view.operands(cur).value().0);
            }
            FactOp::Shl if flags.contains(Flags::NUW) || flags.contains(Flags::NSW) => {
                let mut o = view.operands(cur);
                let inner = to_idx(o.value().0);
                let sh_idx = to_idx(o.value().0);
                if signed_const(view, sh_idx).is_some_and(|sh| sh >= 0 && sh < i128::from(ptr_bits)) {
                    cur = inner;
                } else {
                    return false;
                }
            }
            FactOp::Br | FactOp::Switch | FactOp::Freeze | FactOp::Not | FactOp::Xor | FactOp::Icmp
            | FactOp::Trunc | FactOp::And | FactOp::Select | FactOp::Shl | FactOp::Extend | FactOp::Other => return false,
        }
    }
    false
}

/// Checks whether backedge `edge` (`edge.pred -> hdr`) passing `arg` is guarded by `arg != end_v`
/// or `arg < end_v` (unsigned), either directly on `edge` or on a unique-incoming-edge dominator
/// strictly dominated by `hdr`.
fn find_backedge_ptr_end_guard<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    edge: InEdge,
    arg: u32,
    hdr: u32,
) -> Option<PtrEndGuard> {
    let pred_term = view.terminator(Block(edge.pred));
    if let Some(guard) = match_ptr_end_guard(view, pred_term, edge.ordinal, arg) {
        return Some(guard);
    }
    let mut cur = edge.pred;
    for _ in 0..8 {
        if cur == hdr || cur == 0 || cur == NONE {
            break;
        }
        if at(&cfg.plain_only, to_idx(cur), false) {
            if let [sole] = cfg.incoming_of(cur) {
                if sole.pred != cur && at(&cfg.unique_pred, to_idx(cur), NONE) == sole.pred {
                    let term = view.terminator(Block(sole.pred));
                    if let Some(guard) = match_ptr_end_guard(view, term, sole.ordinal, arg) {
                        return Some(guard);
                    }
                }
            }
        }
        let parent = at(&cfg.inner.idom, to_idx(cur), NONE);
        if parent == NONE || parent == cur {
            break;
        }
        cur = parent;
    }
    None
}

/// Checks whether entry edge `edge` (`edge.pred -> hdr`) is guarded (directly or via a dominating
/// unique-incoming-edge ancestor) by `entry_base != end_v`, `entry_base < end_v` (unsigned), or
/// `end_off != 0`. Returns `Some(is_ult)` when guarded.
fn find_entry_ptr_end_guard<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    edge: InEdge,
    entry_base: u32,
    end_v: u32,
    end_off: usize,
) -> Option<bool> {
    let check = |term: usize, ord: u32| -> Option<bool> {
        if let Some(g) = match_ptr_end_guard(view, term, ord, entry_base) {
            if g.end_v == end_v {
                return Some(g.is_ult);
            }
        }
        if match_nonzero_len_guard(view, term, ord, end_off) {
            return Some(false);
        }
        None
    };

    let pred_term = view.terminator(Block(edge.pred));
    if let Some(is_ult) = check(pred_term, edge.ordinal) {
        return Some(is_ult);
    }
    let mut cur = edge.pred;
    for _ in 0..8 {
        if cur == 0 || cur == NONE {
            break;
        }
        if at(&cfg.plain_only, to_idx(cur), false) {
            if let [sole] = cfg.incoming_of(cur) {
                if sole.pred != cur && at(&cfg.unique_pred, to_idx(cur), NONE) == sole.pred {
                    let term = view.terminator(Block(sole.pred));
                    if let Some(is_ult) = check(term, sole.ordinal) {
                        return Some(is_ult);
                    }
                }
            }
        }
        let parent = at(&cfg.inner.idom, to_idx(cur), NONE);
        if parent == NONE || parent == cur {
            break;
        }
        cur = parent;
    }
    None
}

/// Returns whether `arg` is provably `PtrNonNull` along incoming edge `edge`, either globally in
/// `vals` or via dominating branch guards (`p != null` / `ptr_addr(p) >u 0`) along `edge.pred`.
fn is_edge_arg_nonnull<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    vals: &[EvalVal],
    edge: InEdge,
    arg: u32,
) -> bool {
    if at(vals, to_idx(arg), EvalVal::Unknown) == EvalVal::PtrNonNull {
        return true;
    }
    let mut facts = EdgeFacts::empty();
    derive_edge_facts(view, edge, vals, &mut facts);
    collect_dom_edge_facts(view, cfg, edge.pred, vals, &mut facts);
    facts.lookup(arg, vals) == EvalVal::PtrNonNull
}

/// A positive constant step applied to a plain loop-header parameter.
#[derive(Clone, Copy)]
struct LoopPtrStep {
    inst: u32,
    inst_block: u32,
    base: u32,
    step: i128,
    step_u128: u128,
    hdr: u32,
    param_k: usize,
}

/// Top-tested loop case: `hdr(p, ...)` ends in `Op::Br(p != end | p < end, body_blk, exit)` and
/// `inst = PtrAdd(p, step)` is dominated by `body_blk`.
fn is_top_tested_loop_bounded_nonnull_ptr_add<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    vals: &[EvalVal],
    induction: LoopPtrStep,
) -> bool {
    let LoopPtrStep { inst, inst_block, base, step, step_u128, hdr, param_k } = induction;
    let hdr_term = view.terminator(Block(hdr));
    if view.op(hdr_term) != Op::Br {
        return false;
    }
    let mut to = view.operands(hdr_term);
    let _cond_v = to.value();
    let then_blk = to.target().block.0;
    let else_blk = to.target().block.0;
    if then_blk == else_blk {
        return false;
    }
    let (body_blk, guard) = if let Some(g) = match_ptr_end_guard(view, hdr_term, 0, base) {
        (then_blk, g)
    } else if let Some(g) = match_ptr_end_guard(view, hdr_term, 1, base) {
        (else_blk, g)
    } else {
        return false;
    };
    if body_blk == hdr || at(&cfg.unique_pred, to_idx(body_blk), NONE) != hdr {
        return false;
    }
    if !cfg.is_dom(inst_block, body_blk) {
        return false;
    }

    let edges = cfg.incoming_of(hdr);
    if edges.is_empty() {
        return false;
    }
    let mut entry_base: Option<u32> = None;
    let mut has_self_inst_edge = false;
    for edge in edges {
        if param_k >= edge.args_len {
            return false;
        }
        let arg = at(view.extra, edge.args_start + param_k, NONE);
        if cfg.is_dom(edge.pred, hdr) {
            if arg == base {
                continue;
            }
            let arg_idx = to_idx(arg);
            if arg_idx >= view.len() || view.op(arg_idx) != Op::PtrAdd {
                return false;
            }
            if !cfg.is_dom(at(&cfg.owner, arg_idx, NONE), body_blk) {
                return false;
            }
            let mut ao = view.operands(arg_idx);
            let a_base = ao.value().0;
            let a_by = to_idx(ao.value().0);
            if a_base != base || signed_const(view, a_by) != Some(step) {
                return false;
            }
            if arg == inst {
                has_self_inst_edge = true;
            }
        } else {
            if !is_edge_arg_nonnull(view, cfg, vals, *edge, arg) {
                return false;
            }
            match entry_base {
                None => entry_base = Some(arg),
                Some(prev) if prev == arg => {}
                Some(_) => return false,
            }
        }
    }
    let Some(entry_base) = entry_base else {
        return false;
    };
    if !has_self_inst_edge {
        return false;
    }

    let end_idx = to_idx(guard.end_v);
    if end_idx >= view.len() || view.op(end_idx) != Op::PtrAdd {
        return false;
    }
    let end_flags = view.flags(end_idx);
    if !end_flags.contains(Flags::INBOUNDS) && !end_flags.contains(Flags::NUW) {
        return false;
    }
    let mut eo = view.operands(end_idx);
    let end_base = eo.value().0;
    let end_off = to_idx(eo.value().0);
    if end_base != entry_base || !fixed_forward_end(view, cfg, hdr, end_idx, end_off, guard.is_ult) {
        return false;
    }
    offset_is_step_multiple(view, end_off, step, step_u128)
}

/// Bottom-tested (rotated) loop case: every entry edge to `hdr(p, ...)` passes the same
/// `PtrNonNull` `entry_base` and is guarded by `entry_base != end` / `entry_base < end` (or
/// statically positive `end_off`), and every incrementing backedge passes `arg = PtrAdd(p, step)`
/// guarded by `arg != end` / `arg < end` (with `end = PtrAdd[INBOUNDS|NUW](entry_base, end_off)`
/// where `end_off` is a non-negative multiple of `step`). Thus every execution of `hdr(p)` has
/// `p in [entry_base, end)` aligned to `step`, so `inst = PtrAdd(p, step)` is in `(entry_base, end]`
/// and cannot wrap through address 0.
fn is_bottom_tested_loop_bounded_nonnull_ptr_add<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    vals: &[EvalVal],
    induction: LoopPtrStep,
) -> bool {
    let LoopPtrStep { inst, inst_block, base, step, step_u128, hdr, param_k } = induction;
    if !cfg.is_dom(inst_block, hdr) {
        return false;
    }
    let edges = cfg.incoming_of(hdr);
    if edges.is_empty() {
        return false;
    }

    let mut entry_base: Option<u32> = None;
    let mut end_v: Option<u32> = None;
    let mut all_ult = true;
    let mut has_self_inst_edge = false;

    for edge in edges {
        if param_k >= edge.args_len {
            return false;
        }
        let arg = at(view.extra, edge.args_start + param_k, NONE);
        if cfg.is_dom(edge.pred, hdr) {
            if arg == base {
                continue;
            }
            let arg_idx = to_idx(arg);
            if arg_idx >= view.len() || view.op(arg_idx) != Op::PtrAdd {
                return false;
            }
            if !cfg.is_dom(at(&cfg.owner, arg_idx, NONE), hdr) {
                return false;
            }
            let mut ao = view.operands(arg_idx);
            let a_base = ao.value().0;
            let a_by = to_idx(ao.value().0);
            if a_base != base || signed_const(view, a_by) != Some(step) {
                return false;
            }
            let Some(guard) = find_backedge_ptr_end_guard(view, cfg, *edge, arg, hdr) else {
                return false;
            };
            match end_v {
                None => end_v = Some(guard.end_v),
                Some(prev) if prev == guard.end_v => {}
                Some(_) => return false,
            }
            if !guard.is_ult {
                all_ult = false;
            }
            if arg == inst {
                has_self_inst_edge = true;
            }
        } else {
            if !is_edge_arg_nonnull(view, cfg, vals, *edge, arg) {
                return false;
            }
            match entry_base {
                None => entry_base = Some(arg),
                Some(prev) if prev == arg => {}
                Some(_) => return false,
            }
        }
    }

    let (Some(entry_base), Some(end_v)) = (entry_base, end_v) else {
        return false;
    };
    if !has_self_inst_edge {
        return false;
    }

    let end_idx = to_idx(end_v);
    if end_idx >= view.len() || view.op(end_idx) != Op::PtrAdd {
        return false;
    }
    let end_flags = view.flags(end_idx);
    if !end_flags.contains(Flags::INBOUNDS) && !end_flags.contains(Flags::NUW) {
        return false;
    }
    let mut eo = view.operands(end_idx);
    let end_base = eo.value().0;
    let end_off = to_idx(eo.value().0);
    if end_base != entry_base {
        return false;
    }

    // Verify every entry edge guarantees `entry_base < end_v` (non-empty range) before entering `hdr`.
    let statically_nonempty = signed_const(view, end_off).is_some_and(|c| c > 0);
    if !statically_nonempty {
        for edge in edges {
            if cfg.is_dom(edge.pred, hdr) {
                continue;
            }
            let Some(entry_ult) = find_entry_ptr_end_guard(view, cfg, *edge, entry_base, end_v, end_off) else {
                return false;
            };
            if !entry_ult {
                all_ult = false;
            }
        }
    }

    fixed_forward_end(view, cfg, hdr, end_idx, end_off, all_ult)
        && offset_is_step_multiple(view, end_off, step, step_u128)
}

/// Checks whether `inst = PtrAdd(base, by)` (even without `INBOUNDS`/`NUW`) is the induction step
/// of a top-tested or rotated (bottom-tested) loop header `hdr(p, ...)` whose entry arg
/// `entry_base` is `PtrNonNull`, bounded by `end = PtrAdd[INBOUNDS | NUW](entry_base, byte_len)`
/// where `byte_len` is a non-negative multiple of `step > 0`. Under these conditions `p` stays
/// strictly in `[entry_base, end)` and `p + step <= end` inside the inbounds allocation, so `inst`
/// cannot wrap through address 0.
fn is_loop_bounded_nonnull_ptr_add<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    vals: &[EvalVal],
    inst: usize,
    inst_block: u32,
    base: usize,
    by: usize,
) -> bool {
    let Some(step) = signed_const(view, by) else {
        return false;
    };
    if step <= 0 || Ty(at(view.tys, by, 0)).bits(view.head.ptr_bits) > view.head.ptr_bits {
        return false;
    }
    let Ok(step_u128) = u128::try_from(step) else {
        return false;
    };
    if base >= view.len() || view.op(base) != Op::Param {
        return false;
    }
    let hdr = at(&cfg.owner, base, NONE);
    if hdr == NONE || hdr == 0 || !at(&cfg.plain_only, to_idx(hdr), false) {
        return false;
    }
    let hdr_params = view.params(Block(hdr));
    if base < hdr_params.start || base >= hdr_params.end {
        return false;
    }
    let induction = LoopPtrStep {
        inst: to_u32(inst),
        inst_block,
        base: to_u32(base),
        step,
        step_u128,
        hdr,
        param_k: base - hdr_params.start,
    };
    is_top_tested_loop_bounded_nonnull_ptr_add(view, cfg, vals, induction)
        || is_bottom_tested_loop_bounded_nonnull_ptr_add(view, cfg, vals, induction)
}

/// Return the signature only for calls and invokes that can produce a value.
fn value_call_sig(view: &View<'_>, inst: usize) -> Option<SigId> {
    use crate::op::CallKind;

    if inst >= view.len() {
        return None;
    }
    match view.op(inst).call_kind() {
        CallKind::DirectCall | CallKind::DirectInvoke => {
            let mut o = view.operands(inst);
            let _callee = o.reference();
            Some(o.sig())
        }
        CallKind::IndirectCall | CallKind::IndirectInvoke => {
            let mut o = view.operands(inst);
            let _callee = o.value();
            Some(o.sig())
        }
        CallKind::None | CallKind::DirectTailCall | CallKind::IndirectTailCall => None,
    }
}

fn eval_global_inst<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    vals: &[EvalVal],
    inst: usize,
    block: u32,
) -> EvalVal {
    use crate::op::{MemoryRole, PtrDerivation};

    let pure = || eval_pure_inst(view, inst, |v| at(vals, to_idx(v), EvalVal::Unknown));
    if Ty(at(view.tys, inst, 0)) != Ty::PTR {
        return pure();
    }
    let op = view.op(inst);
    if matches!(op.memory_role(), MemoryRole::Load | MemoryRole::AtomicLoad) {
        return match view.mem_attrs(inst) {
            Some(m) if (m.bits & MemAttrsRec::NONNULL) != 0 => EvalVal::PtrNonNull,
            Some(_) | None => EvalVal::Unknown,
        };
    }
    if op.pointer_derivation() == PtrDerivation::OffsetAdd {
        let mut o = view.operands(inst);
        let base = to_idx(o.value().0);
        let by = to_idx(o.value().0);
        let flags = view.flags(inst);
        let base_val = at(vals, base, EvalVal::Unknown);
        let zero_off = signed_const(view, by) == Some(0) || at(vals, by, EvalVal::Unknown) == EvalVal::Int(0);
        if base_val == EvalVal::PtrNonNull
            && (flags.contains(Flags::INBOUNDS)
                || flags.contains(Flags::NUW)
                || zero_off
                || is_loop_bounded_nonnull_ptr_add(view, cfg, vals, inst, block, base, by))
        {
            return EvalVal::PtrNonNull;
        }
        if base < view.len() && view.op(base) == Op::SlotAddr {
            let slot_id = to_idx(at(view.data, base, 0));
            let slot_size = view.slots.get(slot_id).map_or(0, |s| i128::from(s.size));
            return match signed_const(view, by) {
                Some(off) if off >= 0 && off <= slot_size => EvalVal::PtrNonNull,
                Some(_) | None => EvalVal::Unknown,
            };
        }
        if base_val == EvalVal::PtrNull && zero_off {
            return EvalVal::PtrNull;
        }
        return EvalVal::Unknown;
    }

    // A direct result must be the only return. A projection names its return slot.
    let (src, slot) = if op == Op::Project {
        let mut o = view.operands(inst);
        (to_idx(o.value().0), to_idx(o.imm()))
    } else {
        (inst, 0)
    };
    let Some(sig_id) = value_call_sig(view, src) else {
        return if op == Op::Project { EvalVal::Unknown } else { pure() };
    };
    let sig = view.sig(sig_id);
    if op != Op::Project && sig.rets.len() != 1 {
        return EvalVal::Unknown;
    }
    match sig.rets.get(slot).and_then(|r| view.facts(r)) {
        Some(facts) if is_nonnull_facts(facts) => EvalVal::PtrNonNull,
        Some(_) | None => EvalVal::Unknown,
    }
}

/// Computes sound global static facts (integer constants, `null`, and provably non-null pointers,
/// including loop-inductive `ptr_add` pointers from `slice::Iter::next`, plus `icmp`/`select`/
/// bitwise folding over those facts).
fn compute_global_vals<'a, A: Allocator + Copy>(view: &View<'_>, cfg: &Cfg<'_, A>, wave_alloc: blaze_own::Alloc<'a>) -> crate::GuardedVec<'a, EvalVal> {
    let len = view.len();
    let mut vals = crate::simplify::scratch_filled(len, EvalVal::Unknown, wave_alloc);

    // Entry parameters carrying `nonnull` or non-nullable `dereferenceable` facts.
    if view.blocks() > 0 {
        let entry_params = view.params(Block(0));
        let sig = view.sig(SigId(view.head.sig));
        for (k, inst) in entry_params.enumerate() {
            if Ty(at(view.tys, inst, 0)) != Ty::PTR {
                continue;
            }
            if let Some(param_rec) = sig.params.get(k) {
                if let Some(facts) = view.facts(param_rec) {
                    if is_nonnull_facts(facts) {
                        set_at(&mut vals, inst, EvalVal::PtrNonNull);
                    }
                }
            }
        }
    }

    // Optimistically seed non-entry `plain_only` `ptr` block parameters as `PtrNonNull`.
    for &b in cfg.inner.rpo.iter().skip(1) {
        if !at(&cfg.plain_only, to_idx(b), false) {
            continue;
        }
        if cfg.incoming_of(b).is_empty() {
            continue;
        }
        for inst in view.params(Block(b)) {
            if Ty(at(view.tys, inst, 0)) == Ty::PTR {
                set_at(&mut vals, inst, EvalVal::PtrNonNull);
            }
        }
    }

    let mut converged = false;
    for _ in 0..MAX_NONNULL_ROUNDS {
        let mut changed = false;

        // Phase A: evaluate body instructions in RPO using current param facts BEFORE demoting
        // params so loop back-edge values (`p_next = ptr_add p, 8`) are computed before `hdr(p)`
        // checks its incoming back-edge!
        for &b in cfg.inner.rpo.iter() {
            let params = view.params(Block(b));
            let range = view.block(Block(b));
            for inst in params.end..range.end {
                let next_val = eval_global_inst(view, cfg, &vals, inst, b);
                if next_val != at(&vals, inst, EvalVal::Unknown) {
                    set_at(&mut vals, inst, next_val);
                    changed = true;
                }
            }
        }

        // Phase B: verify optimistically seeded non-entry `ptr` block parameters against all
        // reachable incoming edges, monotonically demoting any param with a non-proven argument.
        for &b in cfg.inner.rpo.iter().skip(1) {
            if !at(&cfg.plain_only, to_idx(b), false) {
                continue;
            }
            let params = view.params(Block(b));
            let edges = cfg.incoming_of(b);
            for (k, inst) in (params.start..params.end).enumerate() {
                if at(&vals, inst, EvalVal::Unknown) != EvalVal::PtrNonNull {
                    continue;
                }
                let inst_u32 = to_u32(inst);
                let mut all_nonnull = !edges.is_empty();
                for edge in edges {
                    if k >= edge.args_len {
                        all_nonnull = false;
                        break;
                    }
                    let arg = at(view.extra, edge.args_start + k, NONE);
                    if arg == inst_u32 {
                        continue;
                    }
                    if !is_edge_arg_nonnull(view, cfg, &vals, *edge, arg) {
                        all_nonnull = false;
                        break;
                    }
                }
                if !all_nonnull {
                    set_at(&mut vals, inst, EvalVal::Unknown);
                    changed = true;
                }
            }
        }

        if !changed {
            converged = true;
            break;
        }
    }

    // If the optimistic fixed point did not converge within the bound, drop optimistic param facts
    // and any values that could depend on them, keeping only locally sound base facts.
    if !converged {
        for &b in cfg.inner.rpo.iter() {
            let params = view.params(Block(b));
            if b != 0 {
                for inst in params.start..params.end {
                    set_at(&mut vals, inst, EvalVal::Unknown);
                }
            }
            let range = view.block(Block(b));
            for inst in params.end..range.end {
                let keep = matches!(
                    view.op(inst),
                    Op::Iconst | Op::IconstWide | Op::Null | Op::SlotAddr | Op::DataAddr | Op::FuncAddr | Op::TlsAddr
                );
                if !keep {
                    set_at(&mut vals, inst, EvalVal::Unknown);
                }
            }
        }
    }

    vals
}

/// Whether `op` is strictly pure and non-trapping, safe to bypass when threading around a block `M`.
#[inline]
fn is_pure_thread_op(op: Op) -> bool {
    match op {
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Null | Op::Uninit | Op::Add
        | Op::Sub | Op::Mul | Op::Neg | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
        | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp
        | Op::Select | Op::Zext | Op::Sext | Op::Trunc | Op::Bitcast | Op::Freeze | Op::PtrAddr
        | Op::FromExposed | Op::PtrWithAddr | Op::PtrAdd | Op::SlotAddr | Op::DataAddr
        | Op::FuncAddr | Op::TlsAddr => true,
        Op::Param | Op::Vconst | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::Umulhi
        | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::UaddOverflow
        | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
        | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Fcmp
        | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Fadd
        | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
        | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil
        | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Assume | Op::Expose
        | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove
        | Op::Memset | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg
        | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
        | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
        | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd
        | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad
        | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect
        | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress
        | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable
        | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall
        | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast
        | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
        | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => false,
    }
}

/// A resolved target slice in `view.extra` for a terminator of block `M`.
#[derive(Clone, Copy, Debug)]
struct TargetSlice {
    block: u32,
    args_start: usize,
    args_len: usize,
}

/// Finds target `want_ordinal` inside terminator `term_inst` of `view`.
fn target_by_ordinal(view: &View<'_>, term_inst: usize, want_ordinal: u32) -> Option<TargetSlice> {
    let mut found = None;
    each(view, term_inst, |item| {
        if let Item::Edge(Edge { block, args: Some((args_start, args_len)), ordinal }) = item {
            if ordinal == want_ordinal {
                found = Some(TargetSlice { block, args_start, args_len });
            }
        }
    });
    found
}

/// Evaluates `b`'s `Op::Br` or `Op::Switch` terminator under `global_vals` and any dominating
/// single-edge branch facts, returning the resolved target ordinal if statically decided.
fn eval_block_terminator<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    b: u32,
    global_vals: &[EvalVal],
    local_buf: &mut blaze_own::cap::Vec<EvalVal>,
) -> Option<u32> using alloc: blaze_own::Alloc<'_>
{
    let range = view.block(Block(b));
    let params = view.params(Block(b));
    let term = range.end.checked_sub(1)?;
    if !matches!(view.op(term), Op::Br | Op::Switch) {
        return None;
    }

    // Fast path: terminator already decided directly by `global_vals`.
    if let Some(chosen) = eval_terminator_static(view, term, |v| at(global_vals, to_idx(v), EvalVal::Unknown)) {
        return Some(chosen);
    }

    // Collect dominating single-edge branch facts along `b`'s unique-predecessor dominator chain.
    let mut facts = EdgeFacts::empty();
    collect_dom_edge_facts(view, cfg, b, global_vals, &mut facts);
    if facts.is_empty() {
        return None;
    }

    let b_len = range.end.saturating_sub(range.start);
    local_buf.clear();
    local_buf.resize(b_len, EvalVal::Unknown);

    let param_count = params.end.saturating_sub(params.start);
    if b != 0 && at(&cfg.plain_only, to_idx(b), false) {
        let in_edges = cfg.incoming_of(b);
        if let [sole] = in_edges {
            if sole.pred != b && sole.args_len == param_count {
                for k in 0..param_count {
                    let arg = at(view.extra, sole.args_start + k, NONE);
                    set_at(local_buf, k, facts.lookup(arg, global_vals));
                }
            }
        }
    }

    let lookup = |v: u32, local: &[EvalVal]| -> EvalVal {
        let idx = to_idx(v);
        if idx >= range.start && idx < range.end {
            let lv = at(local, idx - range.start, EvalVal::Unknown);
            if lv != EvalVal::Unknown {
                return lv;
            }
        }
        facts.lookup(v, global_vals)
    };

    for inst in params.end..term {
        let val = eval_pure_inst(view, inst, |v| lookup(v, local_buf));
        let merged = if val != EvalVal::Unknown {
            val
        } else {
            at(global_vals, inst, EvalVal::Unknown)
        };
        set_at(local_buf, inst - range.start, merged);
    }

    eval_terminator_static(view, term, |v| lookup(v, local_buf))
}

/// Rewrites every terminator marked in `jump` into an unconditional `Op::Jump` and drops any
/// blocks made unreachable, returning verified LIR.
fn fold_terminators<A: Allocator + Copy>(
    view: View<'_>,
    jump: crate::GuardedVec<'_, u32>,
    alloc: A,
    wave_alloc: blaze_own::Alloc<'_>,
) -> Result<Func<A>, SimplifyError> {
    let blocks = view.blocks();
    let len = view.len();
    let reached = reachable(&view, &jump, wave_alloc);
    let mut stands = super::scratch_vec(len, wave_alloc);
    for v in 0..len {
        with alloc = wave_alloc { stands.push(to_u32(v)) };
    }
    let mut inst_kept = crate::simplify::scratch_filled(len, false, wave_alloc);
    for b in 0..blocks {
        if at(&reached, b, false) {
            for inst in view.block(Block(to_u32(b))) {
                set_at(&mut inst_kept, inst, true);
            }
        }
    }
    let edit = Edit {
        block_kept: reached,
        inst_kept,
        stands,
        constant: crate::simplify::scratch_filled(len, None, wave_alloc),
        jump,
        devirt: crate::simplify::scratch_filled(len, NONE, wave_alloc),
        merge_next: crate::simplify::scratch_filled(blocks, NONE, wave_alloc),
        fma_fuse: crate::simplify::scratch_filled(len, None, wave_alloc),
        flags_and: crate::simplify::scratch_filled(len, u8::MAX, wave_alloc),
    };
    rebuild(view, &edit, alloc)
}

/// A planned rewrite of a 2-valued `Op::Switch` terminator into `Op::Br` (or `Op::Jump` when
/// both resolved targets and argument lists are identical).
#[derive(Clone, Copy, Debug)]
struct SwitchRewrite {
    cond: u32,
    target_t: TargetSlice,
    target_f: TargetSlice,
    is_jump: bool,
}

/// If scalar integer instruction `inst` evaluates to `c_true` when `i1` value `cond` is true and
/// `c_false` when `cond` is false, returns `Some((cond, c_true, c_false))` with both constants
/// masked to `inst`'s bit width. Never relies on `Op::Uninit` being consistent across uses.
fn eval_two_valued_switch_scrutinee(
    view: &View<'_>,
    inst: usize,
) -> Option<(u32, u128, u128)> {
    const MAX_DEPTH: usize = 4;
    let ptr_bits = view.head.ptr_bits;
    let mut convs = [(Op::Freeze, 0u32, 0u32); MAX_DEPTH];
    let mut conv_len = 0usize;
    let mut cur = inst;
    let mut base: Option<(u32, u128, u128)> = None;

    for step in 0..=MAX_DEPTH {
        if cur >= view.len() {
            return None;
        }
        let op = view.op(cur);
        if op == Op::Uninit {
            return None;
        }
        let ty = Ty(at(view.tys, cur, 0));
        if !ty.is_scalar() || !ty.is_int() {
            return None;
        }
        let width = ty.bits(ptr_bits);
        let flagless = at(view.flags, cur, 0) == 0;

        if op == Op::Select {
            let mut o = view.operands(cur);
            let cond_u32 = o.value().0;
            let cond = to_idx(cond_u32);
            let t_v = to_idx(o.value().0);
            let f_v = to_idx(o.value().0);
            if cond >= view.len() || view.op(cond) == Op::Uninit || Ty(at(view.tys, cond, 0)) != Ty::I1 {
                return None;
            }
            let t_c = unsigned_const(view, t_v).or_else(|| {
                if t_v < view.len() && view.op(t_v) != Op::Uninit {
                    cond_implies_eq(view, cond, true, to_u32(t_v))
                } else {
                    None
                }
            });
            let f_c = unsigned_const(view, f_v).or_else(|| {
                if f_v < view.len() && view.op(f_v) != Op::Uninit {
                    cond_implies_eq(view, cond, false, to_u32(f_v))
                } else {
                    None
                }
            });
            let (ct, cf) = (t_c?, f_c?);
            let m = mask(width);
            base = Some((cond_u32, ct & m, cf & m));
            break;
        }

        if ty == Ty::I1 {
            base = Some((to_u32(cur), 1, 0));
            break;
        }

        if step == MAX_DEPTH {
            return None;
        }

        if op == Op::Freeze {
            cur = to_idx(view.operands(cur).value().0);
            continue;
        }
        let is_conversion = match op.int_extend_kind() {
            IntExtendKind::Zero | IntExtendKind::Sign => true,
            IntExtendKind::None => op == Op::Trunc,
        };
        if !flagless || !is_conversion {
            return None;
        }
        let inner = to_idx(view.operands(cur).value().0);
        if inner >= view.len() {
            return None;
        }
        let from_ty = Ty(at(view.tys, inner, 0));
        if !from_ty.is_scalar() || !from_ty.is_int() || conv_len >= convs.len() {
            return None;
        }
        set_at(&mut convs, conv_len, (op, from_ty.bits(ptr_bits), width));
        conv_len += 1;
        cur = inner;
    }

    let (cond_u32, mut ct, mut cf) = base?;
    for idx in (0..conv_len).rev() {
        let (op, from_bits, to_bits) = at(&convs, idx, (Op::Freeze, 0, 0));
        ct = convert(op, ct, from_bits, to_bits)?;
        cf = convert(op, cf, from_bits, to_bits)?;
    }
    Some((cond_u32, ct, cf))
}

/// Returns the target ordinal (`0` = default, `1 + k` = case `k`) selected by `Op::Switch`
/// terminator `term` when its scrutinee equals `val`.
fn switch_ordinal_for_const(view: &View<'_>, term: usize, val: u128) -> u32 {
    let mut o = view.operands(term);
    let scrut = o.value();
    let width = Ty(at(view.tys, scrut.index(), 0)).bits(view.head.ptr_bits);
    let _default = o.target();
    for (idx, (words, _)) in o.cases(scrut).enumerate() {
        if wide_value(words, width) == val {
            return 1 + to_u32(idx);
        }
    }
    0
}

#[inline]
fn targets_equal(view: &View<'_>, a: TargetSlice, b: TargetSlice) -> bool {
    if a.block != b.block || a.args_len != b.args_len {
        return false;
    }
    let sa = view.extra.get(a.args_start..a.args_start.saturating_add(a.args_len));
    let sb = view.extra.get(b.args_start..b.args_start.saturating_add(b.args_len));
    sa.is_some() && sa == sb
}

/// Checks whether `Op::Switch` terminator `term` switches on a 2-valued `Select` (or `i1` /
/// conversion of one) and returns its `Op::Br` / `Op::Jump` replacement plan.
fn plan_two_valued_switch_rewrite(view: &View<'_>, term: usize) -> Option<SwitchRewrite> {
    if term >= view.len() || view.op(term) != Op::Switch {
        return None;
    }
    let scrut = view.operands(term).value();
    let (cond, ct, cf) = eval_two_valued_switch_scrutinee(view, scrut.index())?;
    let ord_t = switch_ordinal_for_const(view, term, ct);
    let ord_f = switch_ordinal_for_const(view, term, cf);
    let target_t = target_by_ordinal(view, term, ord_t)?;
    let target_f = target_by_ordinal(view, term, ord_f)?;
    let is_jump = targets_equal(view, target_t, target_f);
    Some(SwitchRewrite { cond, target_t, target_f, is_jump })
}

fn push_target_slice<A: Allocator>(
    view: &View<'_>,
    target: TargetSlice,
    func: &mut Func<A>,
) {
    func.extra.push(target.block);
    func.extra.push(to_u32(target.args_len));
    if let Some(args) = view.extra.get(target.args_start..target.args_start.saturating_add(target.args_len)) {
        func.extra.extend_from_slice(args);
    }
}

/// Rewrites every `Op::Switch` listed in `rewrites` (sorted by instruction index) into
/// `Op::Br(Flags::NONE, cond, target_t, target_f)` or `Op::Jump(target_t)`, preserving all
/// instruction indices, block ranges, and target block arguments, returning verified LIR.
fn rewrite_two_valued_switches<A: Allocator + Copy>(
    view: &View<'_>,
    rewrites: &[(usize, SwitchRewrite)],
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let len = view.len();
    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();

    let mut rew_idx = 0usize;
    for inst in 0..len {
        let rew_match = rewrites.get(rew_idx).copied().filter(|&(r_inst, _)| r_inst == inst);
        if let Some((_, rew)) = rew_match {
            rew_idx += 1;
            let extra_start = to_u32(func.extra.len());
            if rew.is_jump {
                push_target_slice(view, rew.target_t, &mut func);
                func.ops.push(Op::Jump.to_byte());
            } else {
                func.extra.push(rew.cond);
                push_target_slice(view, rew.target_t, &mut func);
                push_target_slice(view, rew.target_f, &mut func);
                func.ops.push(Op::Br.to_byte());
            }
            func.flags.push(Flags::NONE.bits());
            func.tys.push(Ty::NONE.0);
            func.data.push(extra_start);
            func.attrs.push(0);
            func.locs.push(at(view.locs, inst, 0));
            continue;
        }

        let op = view.op(inst);
        let data = match op.info().layout {
            Layout::None | Layout::Data(_) => at(view.data, inst, 0),
            Layout::Extra(fields) => {
                let extra_start = to_u32(func.extra.len());
                let src_start = to_idx(at(view.data, inst, 0));
                let rest = view.extra.get(src_start..).unwrap_or(&[]);
                let Ok(taken) = crate::op::walk(
                    rest,
                    fields,
                    Ty(at(view.tys, inst, 0)),
                    view.tys,
                    &mut |_| Ok::<(), ()>(()),
                ) else {
                    return Err(SimplifyError::Refused {
                        inst,
                        what: "malformed extra operands in jump_thread",
                    });
                };
                if let Some(slice) = rest.get(..taken) {
                    func.extra.extend_from_slice(slice);
                }
                extra_start
            }
        };
        func.ops.push(at(view.ops, inst, 0));
        func.flags.push(at(view.flags, inst, 0));
        func.tys.push(at(view.tys, inst, 0));
        func.data.push(data);
        func.attrs.push(at(view.attrs, inst, 0));
        func.locs.push(at(view.locs, inst, 0));
    }

    if u32::try_from(func.extra.len()).is_err() {
        return Err(SimplifyError::Refused {
            inst: 0,
            what: "an output past LIR's extra column in jump_thread",
        });
    }
    if cfg!(debug_assertions) {
        verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    }
    Ok(func)
}

/// Evaluates `M`'s pure body and terminator for one incoming edge `edge`, returning the resolved
/// successor target if `M`'s control flow is statically decided for `edge`.
fn eval_block_for_edge<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    m_block: u32,
    edge: InEdge,
    global_vals: &[EvalVal],
    local_buf: &mut blaze_own::cap::Vec<EvalVal>,
) -> Option<TargetSlice> using alloc: blaze_own::Alloc<'_>
{
    let range = view.block(Block(m_block));
    let params = view.params(Block(m_block));
    let term = range.end.checked_sub(1)?;
    let term_op = view.op(term);

    // Pattern B: unconditional `Op::Jump` resolves immediately for every incoming plain edge.
    if term_op == Op::Jump {
        return target_by_ordinal(view, term, 0);
    }

    if !matches!(term_op, Op::Br | Op::Switch) {
        return None;
    }

    let m_len = range.end.saturating_sub(range.start);
    local_buf.clear();
    local_buf.resize(m_len, EvalVal::Unknown);

    // Derive facts along `edge` (`edge.pred -> m_block`) and its dominating unique-edge ancestors.
    let mut facts = EdgeFacts::empty();
    derive_edge_facts(view, edge, global_vals, &mut facts);
    collect_dom_edge_facts(view, cfg, edge.pred, global_vals, &mut facts);

    // Seed M's parameters from the incoming edge's arguments refined by `facts`.
    let param_count = params.end.saturating_sub(params.start);
    if edge.args_len != param_count {
        return None;
    }
    for k in 0..param_count {
        let arg = at(view.extra, edge.args_start + k, NONE);
        let mut val = facts.lookup(arg, global_vals);
        if val == EvalVal::Unknown && !facts.is_empty() {
            let a_idx = to_idx(arg);
            if a_idx < view.len() && is_pure_thread_op(view.op(a_idx)) {
                val = eval_pure_inst(view, a_idx, |v| facts.lookup(v, global_vals));
            }
        }
        set_at(local_buf, k, val);
    }

    let lookup = |v: u32, local: &[EvalVal]| -> EvalVal {
        let idx = to_idx(v);
        if idx >= range.start && idx < range.end {
            let lv = at(local, idx - range.start, EvalVal::Unknown);
            if lv != EvalVal::Unknown {
                return lv;
            }
            at(global_vals, idx, EvalVal::Unknown)
        } else {
            facts.lookup(v, global_vals)
        }
    };

    // Abstractly evaluate M's body instructions in order.
    for inst in params.end..term {
        let val = eval_pure_inst(view, inst, |v| lookup(v, local_buf));
        set_at(local_buf, inst - range.start, val);
    }

    let chosen = eval_terminator_static(view, term, |v| lookup(v, local_buf))?;
    target_by_ordinal(view, term, chosen)
}

// ---------------------------------------------------------------------------
// Per-block threading plan & round rewriter
// ---------------------------------------------------------------------------

/// Whether `inst` is a zero-operand pure constant instruction safe to hoist to the entry block
/// so threaded edges and external uses remain dominated without introducing a block parameter.
#[inline]
fn is_hoistable_const(view: &View<'_>, inst: usize) -> bool {
    let op = view.op(inst);
    matches!(op, Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Null | Op::SlotAddr)
        || (op == Op::Uninit && Ty(at(view.tys, inst, 0)).is_scalar())
}

/// One reachable incoming edge in the local post-threading quotient CFG `Q`.
#[derive(Clone, Copy, Debug)]
struct PostInEdge {
    pred: u32,
    is_threaded: bool,
}

/// Reusable round-level scratch buffers for building local `OldDom(m_block)` quotient CFGs
/// in `O(|OldDom(m_block)|)` without per-candidate `O(blocks)` allocations or clears.
struct PostScratch<'a> {
    /// Maps global block id -> local node id (`1..=d_len`) in `OldDom(m_block)`, or `NONE`.
    block_to_local: crate::GuardedVec<'a, u32>,
    /// `local_to_block[0] = NONE` (virtual `ROOT` contracting `V_reach(G) \ OldDom(m_block)`),
    /// `local_to_block[1] = m_block`, `local_to_block[2..]` = remaining blocks in `OldDom(m_block)`.
    local_to_block: crate::GuardedVec<'a, u32>,
    /// Reusable DFS stack for enumerating `OldDom(m_block)` from `cfg.inner.dom_children`.
    dom_stack: crate::GuardedVec<'a, u32>,
}

impl<'a> PostScratch<'a> {
    fn new(blocks: usize, wave_alloc: blaze_own::Alloc<'a>) -> Self {
        Self {
            block_to_local: crate::simplify::scratch_filled(blocks, NONE, wave_alloc),
            local_to_block: super::scratch_vec(0, wave_alloc),
            dom_stack: super::scratch_vec(0, wave_alloc),
        }
    }

    fn clear_locals(&mut self) {
        for &b in self.local_to_block.iter().skip(1) {
            set_at(&mut self.block_to_local, to_idx(b), NONE);
        }
        self.local_to_block.clear();
        self.dom_stack.clear();
    }
}

/// Local quotient post-threading CFG `Q` restricted to `D = OldDom(m_block)` plus a virtual root
/// node `0` contracting all reachable blocks outside `D` (`local_id 1` = `m_block`).
///
/// Because every block outside `D` remains reachable in `G'` without entering `D`, reachability,
/// immediate dominators inside `D`, and dominance frontiers restricted to `D` in `Q` are 100%
/// isomorphic to the full-function post-threading CFG `G'`, computed in `O(|D| + |E(D)| + |T|)`.
struct PostCfg<'a, A: Allocator> {
    cfg: CfgAnalysis<A>,
    in_start: crate::GuardedVec<'a, u32>,
    in_edges: crate::GuardedVec<'a, PostInEdge>,
}

impl<'a, A: Allocator + Copy> PostCfg<'a, A> {
    /// Builds `Q` on `D = OldDom(m_block)` (pre-populated in `scratch`), with `threaded` sorted by
    /// `(pred, ordinal)` for `O(log |threaded|)` lookup. Dominance frontiers are computed lazily
    /// only when a parameter of `m_block` actually requires SSA promotion.
    fn build_dom_subgraph(
        view: &View<'_>,
        cfg: &Cfg<'_, A>,
        m_block: u32,
        threaded: &[ThreadedEdge],
        scratch: &PostScratch<'_>,
        alloc: A,
        wave_alloc: blaze_own::Alloc<'a>,
    ) -> Option<Self> {
        let q_nodes = scratch.local_to_block.len();
        let offsets = q_nodes.checked_add(1)?;
        let mut succ_start = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(offsets) },
            move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
        );
        let mut succs = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<(u32, bool)>| with alloc = wave_alloc { v.free() },
        );

        // Local node 0 (`ROOT`): edges entering `D` from reachable blocks outside `D`.
        with alloc = wave_alloc { succ_start.push(0) };
        let mut root_reaches_m = false;
        for &ie in cfg.incoming_of(m_block) {
            if at(&scratch.block_to_local, to_idx(ie.pred), NONE) == NONE
                && threaded.binary_search_by_key(&(ie.pred, ie.ordinal), |e| (e.pred, e.ordinal)).is_err()
            {
                root_reaches_m = true;
                break;
            }
        }
        if !root_reaches_m {
            for &p in cfg.inner.preds(m_block) {
                if at(&scratch.block_to_local, to_idx(p), NONE) == NONE {
                    let op = view.op(view.terminator(Block(p)));
                    if !matches!(op, Op::Jump | Op::Br | Op::Switch) {
                        root_reaches_m = true;
                        break;
                    }
                }
            }
        }
        if root_reaches_m {
            with alloc = wave_alloc { succs.push((1u32, false)) };
        }
        for te in threaded.iter() {
            if at(&scratch.block_to_local, to_idx(te.pred), NONE) == NONE {
                let to_local = at(&scratch.block_to_local, to_idx(te.target.block), NONE);
                if to_local != NONE {
                    with alloc = wave_alloc { succs.push((to_local, true)) };
                }
            }
        }

        // Local nodes `1..q_nodes`: blocks inside `D = OldDom(m_block)`.
        for local_id in 1..q_nodes {
            let b_u32 = at(&scratch.local_to_block, local_id, NONE);
            with alloc = wave_alloc { succ_start.push(to_u32(succs.len())) };
            each(view, view.terminator(Block(b_u32)), |item| {
                if let Item::Edge(edge) = item {
                    if edge.block == m_block && edge.args.is_some() {
                        if let Some(te) = threaded
                            .binary_search_by_key(&(b_u32, edge.ordinal), |e| (e.pred, e.ordinal))
                            .map_or(None, |idx| threaded.get(idx)) {
                            let to_local = at(&scratch.block_to_local, to_idx(te.target.block), NONE);
                            if to_local != NONE {
                                with alloc = wave_alloc { succs.push((to_local, true)) };
                            }
                            return;
                        }
                    }
                    let to_local = at(&scratch.block_to_local, to_idx(edge.block), NONE);
                    if to_local != NONE {
                        with alloc = wave_alloc { succs.push((to_local, false)) };
                    }
                }
            });
        }
        with alloc = wave_alloc { succ_start.push(to_u32(succs.len())) };

        let post_cfg = CfgAnalysis::build_from_edges(
            q_nodes,
            0,
            |u_local, emit| {
                let ui = to_idx(u_local);
                let s_s = to_idx(at(&succ_start, ui, 0));
                let s_e = to_idx(at(&succ_start, ui + 1, 0));
                if let Some(slice) = succs.get(s_s..s_e) {
                    for &(to_local, _) in slice {
                        emit(to_local);
                    }
                }
            },
            alloc,
        );
        if !post_cfg.dom_settled {
            return None;
        }

        // Tagged reachable incoming edge CSR on `Q` (preserving parallel threaded + normal edges).
        let mut in_start = crate::simplify::scratch_filled(q_nodes + 1, 0u32, wave_alloc);
        let mut in_edges = super::scratch_vec(0, wave_alloc);
        let dummy = PostInEdge { pred: 0, is_threaded: false };
        if !build_csr::<PostInEdge, _>(&mut in_start, &mut in_edges, |v, n| with alloc = wave_alloc { v.resize(n, dummy) }, |emit| {
            for &pred in &post_cfg.rpo {
                let ui = to_idx(pred);
                let start = to_idx(at(&succ_start, ui, 0));
                let end = to_idx(at(&succ_start, ui + 1, 0));
                if let Some(slice) = succs.get(start..end) {
                    for &(target, is_threaded) in slice {
                        emit(to_idx(target), PostInEdge { pred, is_threaded });
                    }
                }
            }
        }) {
            return None;
        }

        Some(Self { cfg: post_cfg, in_start, in_edges })
    }

    #[inline]
    fn reachable(&self, local_id: u32) -> bool {
        self.cfg.is_reachable(local_id)
    }

    fn incoming_of(&self, local_id: u32) -> &[PostInEdge] {
        let idx = to_idx(local_id);
        let s = to_idx(at(&self.in_start, idx, 0));
        let e = to_idx(at(&self.in_start, idx + 1, 0));
        self.in_edges.get(s..e).unwrap_or(&[])
    }
}

/// Pruned iterated dominance frontier. Process definitions deepest first so a
/// subtree already visited belongs to a nearer definition. An edge leaving
/// that subtree can only introduce a definition at the same or a lower depth.
/// Depth buckets avoid sorting and each visited block's edges are scanned once.
struct LiveDefs<'a> {
    heads: crate::GuardedVec<'a, u32>,
    next: crate::GuardedVec<'a, u32>,
    owner: crate::GuardedVec<'a, u32>,
    stack: crate::GuardedVec<'a, u32>,
    phis: crate::GuardedVec<'a, u32>,
}

impl<'a> LiveDefs<'a> {
    fn new(nodes: usize, wave_alloc: blaze_own::Alloc<'a>) -> Self {
        Self {
            heads: crate::simplify::scratch_filled(nodes, NONE, wave_alloc),
            next: crate::simplify::scratch_filled(nodes, NONE, wave_alloc),
            owner: crate::simplify::scratch_filled(nodes, NONE, wave_alloc),
            stack: super::scratch_vec(0, wave_alloc),
            phis: super::scratch_vec(0, wave_alloc),
        }
    }

    fn seed<A: Allocator + Copy>(&mut self, cfg: &CfgAnalysis<A>, block: u32) {
        let depth = to_idx(cfg.dom_level(block));
        set_at(&mut self.next, to_idx(block), at(&self.heads, depth, NONE));
        set_at(&mut self.heads, depth, block);
        set_at(&mut self.owner, to_idx(block), block);
    }

    fn place<A: Allocator + Copy>(&mut self, post: &PostCfg<'_, A>, live: &[bool], needed: &[u32], m: u32, wave_alloc: blaze_own::Alloc<'_>) -> Option<()> {
        let cfg = &post.cfg;
        self.phis.clear();
        self.owner.fill(NONE);
        if post.reachable(m) {
            self.seed(cfg, m);
        }
        for &b in needed {
            if post.incoming_of(b).iter().any(|edge| edge.is_threaded) {
                self.seed(cfg, b);
                with alloc = wave_alloc { self.phis.push(b) };
            }
        }
        for depth in (0..self.heads.len()).rev() {
            loop {
                let def = at(&self.heads, depth, NONE);
                if def == NONE {
                    break;
                }
                set_at(&mut self.heads, depth, at(&self.next, to_idx(def), NONE));
                with alloc = wave_alloc { self.stack.push(def) };
                while let Some(b) = self.stack.pop() {
                    for &succ in cfg.succs(b) {
                        let idx = to_idx(succ);
                        if at(live, idx, false) && at(&self.owner, idx, NONE) == NONE
                            && !cfg.dominates(def, succ)
                        {
                            self.seed(cfg, succ);
                            with alloc = wave_alloc { self.phis.push(succ) };
                        }
                    }
                    for &child in cfg.dom_children(b) {
                        let idx = to_idx(child);
                        if at(live, idx, false) && at(&self.owner, idx, NONE) == NONE {
                            set_at(&mut self.owner, idx, def);
                            with alloc = wave_alloc { self.stack.push(child) };
                        }
                    }
                }
            }
        }
        for &b in needed {
            if !cfg.dominates(at(&self.owner, to_idx(b), NONE), b) {
                return None;
            }
        }
        Some(())
    }
}

#[derive(Clone, Copy, Debug)]
struct ThreadedEdge {
    pred: u32,
    ordinal: u32,
    m_block: u32,
    target: TargetSlice,
}

/// One parameter of `m_block` promoted to a new parameter of block `succ` (either a threaded
/// target of `M` or an iterated-dominance-frontier merge block such as a shared loop exit).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Promotion {
    succ: u32,
    m_param_inst: u32,
    m_param_idx: u32,
}

struct BlockPlan<'a> {
    m_block: u32,
    edges: crate::GuardedVec<'a, ThreadedEdge>,
    promotions: crate::GuardedVec<'a, Promotion>,
    hoisted: crate::GuardedVec<'a, u32>,
    renames: crate::GuardedVec<'a, Rename>,
}

/// A use of an original parameter that now reads a promoted definition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Rename {
    block: u32,
    param: u32,
    definition: u32,
}

struct ThreadAnalysis<'a, 'v, A: Allocator> {
    view: &'a View<'v>,
    cfg: &'a Cfg<'a, A>,
    cross: &'a CrossUses<'a>,
    global_vals: &'a [EvalVal],
}

/// Plans threading for candidate block `m_block`, checking pureness and reconstructing SSA via
/// iterated dominance frontiers on the local `OldDom(m_block)` quotient post-threading CFG for
/// externally used parameters of `M`.
///
/// When `allow_promotions` is `false` (another block already contributed edges to the current
/// round), any block that requires hoisting or cross-block SSA reconstruction is skipped
/// immediately without building `PostCfg`.
fn plan_block_threading<'a, A: Allocator + Copy>(
    analysis: &ThreadAnalysis<'_, '_, A>,
    m_block: u32,
    allow_promotions: bool,
    local_buf: &mut blaze_own::cap::Vec<EvalVal>,
    post_scratch: &mut PostScratch<'_>,
    cfg_alloc: A,
) -> Option<BlockPlan<'a>> using alloc: blaze_own::Alloc<'a>
{
    let (view, cfg, cross, global_vals) = (analysis.view, analysis.cfg, analysis.cross, analysis.global_vals);
    if m_block == 0 || !cfg.reachable(m_block) || view.block_kind(Block(m_block)).is_landing() {
        return None;
    }
    let range = view.block(Block(m_block));
    let params = view.params(Block(m_block));
    let term = range.end.checked_sub(1)?;
    let term_op = view.op(term);
    if !matches!(term_op, Op::Jump | Op::Br | Op::Switch) {
        return None;
    }
    let body_len = term.saturating_sub(params.end);
    if body_len > MAX_THREAD_BLOCK_INSTS {
        return None;
    }
    for inst in params.end..term {
        if !is_pure_thread_op(view.op(inst)) {
            return None;
        }
    }

    let in_edges = cfg.incoming_of(m_block);
    if in_edges.is_empty() {
        return None;
    }
    // Each incoming edge may scan the full switch twice (decision and
    // target lookup). Bound the smaller dimension to keep work linear in
    // the total edge count, still admitting large switches with few inputs.
    if term_op == Op::Switch && in_edges.len() > MAX_THREAD_BLOCK_INSTS {
        let mut operands = view.operands(term);
        let _scrutinee = operands.value();
        let _default = operands.target();
        if to_idx(operands.word()) > MAX_THREAD_BLOCK_INSTS {
            return None;
        }
    }

    let mut threaded = super::scratch_vec(0, alloc);
    let mut hoisted = super::scratch_vec(0, alloc);

    for &edge in in_edges {
        if edge.pred == m_block {
            continue;
        }
        let Some(target) = eval_block_for_edge(view, cfg, m_block, edge, global_vals, local_buf) else {
            continue;
        };
        if target.block == m_block {
            continue;
        }
        // Every value forwarded by `M -> S(s_args)` must be a param of `M`, defined outside `M`,
        // or a zero-operand pure constant of `M` hoistable to block 0.
        let mut args_ok = true;
        let mut local_hoist = blaze_own::LinearGuard::new(
            blaze_own::cap::Vec::new(),
            move |v: blaze_own::cap::Vec<u32>| with alloc = alloc { v.free() },
        );
        if let Some(s_args) = view.extra.get(target.args_start..target.args_start + target.args_len) {
            for &sv in s_args {
                let sv_idx = to_idx(sv);
                let is_m_param = sv_idx >= params.start && sv_idx < params.end;
                let outside_m = at(&cfg.owner, sv_idx, NONE) != m_block;
                if !is_m_param && !outside_m {
                    if is_hoistable_const(view, sv_idx) {
                        local_hoist.push(sv);
                    } else {
                        args_ok = false;
                        break;
                    }
                }
            }
        } else {
            args_ok = false;
        }
        if !args_ok {
            continue;
        }
        hoisted.extend_from_slice(&local_hoist);
        threaded.push(ThreadedEdge { pred: edge.pred, ordinal: edge.ordinal, m_block, target });
    }

    if threaded.is_empty() {
        return None;
    }

    // If forwarding arguments already require hoisting constants into entry block `0`, this block
    // must run in its own round (`allow_promotions == true`).
    if !allow_promotions && !hoisted.is_empty() {
        return None;
    }

    // Fast path 1: if no instruction or parameter of `M` is used outside `M`, zero SSA
    // reconstruction is needed.
    let mut any_ext = false;
    for inst in range.start..term {
        if !cross.of(inst).is_empty() {
            any_ext = true;
            break;
        }
    }
    // Fast path 2: every external use of `M` lies strictly inside `OldDom(M)`, so if NO threaded
    // edge targets a block inside `OldDom(M)`, no threaded edge can enter `Need(inst)` and zero
    // SSA reconstruction is needed.
    let any_threaded_into_dom =
        any_ext && threaded.iter().any(|te| cfg.is_dom(te.target.block, m_block));
    if !any_ext || !any_threaded_into_dom {
        hoisted.sort_unstable();
        hoisted.dedup();
        return Some(BlockPlan {
            m_block,
            edges: threaded,
            promotions: super::scratch_vec(0, alloc),
            hoisted,
            renames: super::scratch_vec(0, alloc),
        });
    }

    // Guard before building `PostCfg`: when earlier blocks already populated `round_edges`, defer
    // blocks with cross-block uses into `OldDom(M)` to the next round instead of building `PostCfg`
    // and discarding the result.
    if !allow_promotions {
        return None;
    }

    // A threaded entry into s bypasses M for every use in s's dominator
    // subtree. Index the union of these subtrees in DFS order, separately
    // for parameters (only targets that cannot accept a promoted value).
    let mut targets = super::scratch_vec(0, alloc);
    for te in threaded.iter() {
        if cfg.is_dom(te.target.block, m_block) && !cfg.is_dom(te.pred, m_block) {
            targets.push(te.target.block);
        }
    }
    targets.sort_unstable_by_key(|&s| cfg.inner.dom_tin(s));
    let mut roots = super::scratch_vec(0, alloc);
    for (is_param, defs) in [(false, params.end..term), (true, params.clone())] {
        roots.clear();
        for &s in targets.iter() {
            if is_param && s != 0 && s != m_block && at(&cfg.plain_only, to_idx(s), false)
                && !view.block_kind(Block(s)).is_landing()
            {
                continue;
            }
            if !roots.last().is_some_and(|&root| cfg.is_dom(s, root)) {
                roots.push(s);
            }
        }
        if roots.is_empty() {
            continue;
        }
        for inst in defs {
            if !is_param && is_hoistable_const(view, inst) {
                continue;
            }
            for &ub in cross.of(inst) {
                let tin = cfg.inner.dom_tin(ub);
                let n = roots.partition_point(|&root| cfg.inner.dom_tin(root) <= tin);
                if n > 0 && cfg.is_dom(ub, at(&roots, n - 1, NONE)) {
                    return None;
                }
            }
        }
    }

    // Populate `post_scratch` with `D = OldDom(m_block)` in `O(|D|)` and always clear `block_to_local`
    // in `O(|D|)` on exit regardless of whether planning succeeds or fails.
    post_scratch.local_to_block.clear();
    post_scratch.local_to_block.push(NONE);
    post_scratch.dom_stack.clear();
    post_scratch.dom_stack.push(m_block);
    while let Some(b) = post_scratch.dom_stack.pop() {
        let local_id = to_u32(post_scratch.local_to_block.len());
        set_at(&mut post_scratch.block_to_local, to_idx(b), local_id);
        post_scratch.local_to_block.push(b);
        for &child in cfg.inner.dom_children(b) {
            post_scratch.dom_stack.push(child);
        }
    }

    threaded.sort_unstable_by_key(|e| (e.pred, e.ordinal));
    let plan = plan_block_with_dom_post(
        analysis,
        m_block,
        threaded,
        hoisted,
        post_scratch,
        cfg_alloc,
        alloc,
    );
    post_scratch.clear_locals();
    plan
}

/// Completes SSA reconstruction for candidate `m_block` using the local quotient CFG `Q` over
/// `D = OldDom(m_block)` stored in `scratch`.
fn plan_block_with_dom_post<'a, A: Allocator + Copy>(
    analysis: &ThreadAnalysis<'_, '_, A>,
    m_block: u32,
    threaded: crate::GuardedVec<'a, ThreadedEdge>,
    mut hoisted: crate::GuardedVec<'a, u32>,
    scratch: &PostScratch<'_>,
    alloc: A,
    wave_alloc: blaze_own::Alloc<'a>,
) -> Option<BlockPlan<'a>> {
    let (view, cfg, cross) = (analysis.view, analysis.cfg, analysis.cross);
    let params = view.params(Block(m_block));
    let term = view.terminator(Block(m_block));
    let post = PostCfg::build_dom_subgraph(view, cfg, m_block, &threaded, scratch, alloc, wave_alloc)?;
    let q_nodes = scratch.local_to_block.len();
    let m_local: u32 = 1;

    let mut in_need = crate::simplify::scratch_filled(q_nodes, false, wave_alloc);
    let mut need_list = super::scratch_vec(0, wave_alloc);
    let mut renames = super::scratch_vec(0, wave_alloc);
    let mut promotions = super::scratch_vec(0, wave_alloc);

    // Helper closure for computing `Need(inst)` in local `Q` indices and checking whether any
    // reachable threaded edge enters `Need(inst)`.
    let collect_need = |ext_blocks: &[u32],
                        post: &PostCfg<'_, A>,
                        in_need: &mut [bool],
                        need_list: &mut blaze_own::cap::Vec<u32>|
     -> bool {
        for &b_local in need_list.iter() {
            set_at(in_need, to_idx(b_local), false);
        }
        need_list.clear();

        for &ub in ext_blocks {
            let u_local = at(&scratch.block_to_local, to_idx(ub), NONE);
            if u_local != NONE && post.reachable(u_local) && !at(in_need, to_idx(u_local), true) {
                set_at(in_need, to_idx(u_local), true);
                with alloc = wave_alloc { need_list.push(u_local) };
            }
        }
        if need_list.is_empty() {
            return false;
        }

        let mut has_threaded_entry = false;
        let mut head = 0usize;
        while head < need_list.len() {
            let cur_local = at(need_list, head, NONE);
            head += 1;
            for &ie in post.incoming_of(cur_local) {
                if ie.is_threaded {
                    has_threaded_entry = true;
                } else if ie.pred != m_local && ie.pred != 0 && post.reachable(ie.pred) {
                    let p_idx = to_idx(ie.pred);
                    if !at(in_need, p_idx, true) {
                        set_at(in_need, p_idx, true);
                        with alloc = wave_alloc { need_list.push(ie.pred) };
                    }
                }
            }
        }
        has_threaded_entry
    };

    // Pass 1: check non-param body instructions first so non-hoistable escapes bail out before
    // computing dominance frontiers.
    for inst in params.end..term {
        let ext_blocks = cross.of(inst);
        if ext_blocks.is_empty() {
            continue;
        }
        if !collect_need(ext_blocks, &post, &mut in_need, &mut need_list) {
            continue;
        }
        if is_hoistable_const(view, inst) {
            with alloc = wave_alloc { hoisted.push(to_u32(inst)) };
            continue;
        }
        return None;
    }

    // Pass 2: reconstruct SSA via iterated dominance frontiers on `Q` for externally used params.
    let mut defs = LiveDefs::new(q_nodes, wave_alloc);
    for inst in params.start..params.end {
        let ext_blocks = cross.of(inst);
        if ext_blocks.is_empty() {
            continue;
        }
        if !collect_need(ext_blocks, &post, &mut in_need, &mut need_list) {
            continue;
        }

        defs.place(&post, &in_need, &need_list, m_local, wave_alloc)?;
        let m_param_inst = to_u32(inst);
        let m_param_idx = to_u32(inst - params.start);
        // Record only real uses and new phi inputs. Emission never climbs
        // the dominator tree, even on deep chains with many repeated uses.
        let mut record = |local: u32| {
            let owner = at(&defs.owner, to_idx(local), NONE);
            if owner != NONE && owner != m_local {
                with alloc = wave_alloc { renames.push(Rename {
                    block: at(&scratch.local_to_block, to_idx(local), NONE),
                    param: m_param_inst,
                    definition: at(&scratch.local_to_block, to_idx(owner), NONE),
                }) };
            }
        };
        for &b in ext_blocks {
            record(at(&scratch.block_to_local, to_idx(b), NONE));
        }
        for &local in defs.phis.iter() {
            let succ = at(&scratch.local_to_block, to_idx(local), NONE);
            if succ == 0 || succ == m_block || !at(&cfg.plain_only, to_idx(succ), false)
                || view.block_kind(Block(succ)).is_landing()
            {
                return None;
            }
            for edge in post.incoming_of(local) {
                if !edge.is_threaded {
                    record(edge.pred);
                }
            }
            with alloc = wave_alloc { promotions.push(Promotion { succ, m_param_inst, m_param_idx }) };
        }
    }

    promotions.sort_unstable();
    promotions.dedup();
    renames.sort_unstable();
    renames.dedup();
    hoisted.sort_unstable();
    hoisted.dedup();
    Some(BlockPlan { m_block, edges: threaded, promotions, hoisted, renames })
}

struct Fixup {
    place: usize,
    in_data: bool,
}

#[derive(Default)]
struct Round<'a> {
    threaded: &'a [ThreadedEdge],
    promotions: &'a [Promotion],
    renames: &'a [Rename],
    hoisted: &'a [u32],
}

impl Round<'_> {
    fn resolve(&self, block: u32, param: u32, len: usize) -> u32 {
        let Ok(i) = self.renames.binary_search_by_key(&(block, param), |r| (r.block, r.param)) else {
            return param;
        };
        let Some(rename) = self.renames.get(i) else { return NONE };
        let def = rename.definition;
        match self.promotions.binary_search_by_key(&(def, param), |p| (p.succ, p.m_param_inst)) {
            Ok(index) => to_u32(len + index),
            // An inconsistent plan must fail the virtual value fixup.
            Err(_) => NONE,
        }
    }
}

/// Applies one round's non-interfering edges, promotions and hoisted constants.
fn apply_round<A: Allocator + Copy>(
    view: &View<'_>,
    round: &Round<'_>,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let promotions = round.promotions;
    let hoisted = round.hoisted;
    let len = view.len();
    let blocks = view.blocks();
    let total_virtual = len.saturating_add(promotions.len());
    if total_virtual >= to_idx(NONE) {
        return Err(SimplifyError::Refused { inst: 0, what: "more values than LIR numbers in jump_thread" });
    }

    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();
    func.ops.reserve(total_virtual);
    func.flags.reserve(total_virtual);
    func.tys.reserve(total_virtual);
    func.data.reserve(total_virtual);
    func.attrs.reserve(total_virtual);
    func.locs.reserve(total_virtual);

    // Virtual value map: `[0..len]` for original instructions, `[len..len + promotions.len()]` for promoted params.
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut full_map = crate::simplify::scratch_filled(total_virtual, NONE, wave_alloc);
    let mut fixups = super::scratch_vec(len, wave_alloc);

    for b in 0..blocks {
        let b_u32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b, 0));

        let range = view.block(Block(b_u32));
        let params = view.params(Block(b_u32));

        // 1. Original parameters of block `b`.
        for inst in params.start..params.end {
            let new_idx = to_u32(func.ops.len());
            func.ops.push(at(view.ops, inst, 0));
            func.flags.push(at(view.flags, inst, 0));
            func.tys.push(at(view.tys, inst, 0));
            func.data.push(at(view.data, inst, 0));
            func.attrs.push(at(view.attrs, inst, 0));
            func.locs.push(at(view.locs, inst, 0));
            set_at(&mut full_map, inst, new_idx);
        }

        // 2. Newly promoted parameters for block `b` (`promotions` is sorted by `succ`).
        if !promotions.is_empty() {
            let promo_start = promotions.partition_point(|pr| pr.succ < b_u32);
            for (promo_idx, promo) in promotions.iter().enumerate().skip(promo_start).take_while(|(_, pr)| pr.succ == b_u32) {
                let new_idx = to_u32(func.ops.len());
                let src_ty = at(view.tys, to_idx(promo.m_param_inst), 0);
                func.ops.push(Op::Param.to_byte());
                func.flags.push(0);
                func.tys.push(src_ty);
                func.data.push(0);
                func.attrs.push(0);
                func.locs.push(0);
                set_at(&mut full_map, len.saturating_add(promo_idx), new_idx);
            }
        }

        // 2b. Zero-operand constants hoisted from `M` into entry block `0`.
        if b == 0 {
            for &h_u32 in hoisted {
                let inst = to_idx(h_u32);
                let op = view.op(inst);
                let new_idx = func.ops.len();
                let data = match op.info().layout {
                    Layout::None => 0,
                    Layout::Data(_) => at(view.data, inst, 0),
                    Layout::Extra(_) => {
                        let extra_start = to_u32(func.extra.len());
                        let p = to_idx(at(view.data, inst, 0));
                        let w = to_idx(Ty(at(view.tys, inst, 0)).const_words());
                        for k in 0..w {
                            func.extra.push(at(view.extra, p + k, 0));
                        }
                        extra_start
                    }
                };
                func.ops.push(at(view.ops, inst, 0));
                func.flags.push(at(view.flags, inst, 0));
                func.tys.push(at(view.tys, inst, 0));
                func.data.push(data);
                func.attrs.push(at(view.attrs, inst, 0));
                func.locs.push(at(view.locs, inst, 0));
                set_at(&mut full_map, inst, to_u32(new_idx));
            }
        }

        // 3. Body instructions and terminator of block `b`.
        for inst in params.end..range.end {
            if !hoisted.is_empty() && hoisted.binary_search(&to_u32(inst)).is_ok() {
                continue;
            }
            let op = view.op(inst);
            let data = match op.info().layout {
                Layout::None => 0,
                Layout::Data(field) => {
                    let old_v = at(view.data, inst, 0);
                    if field == Field::Value {
                        with alloc = wave_alloc { fixups.push(Fixup { place: func.ops.len(), in_data: true }) };
                        round.resolve(b_u32, old_v, len)
                    } else {
                        old_v
                    }
                }
                Layout::Extra(fields) => {
                    let extra_start = to_u32(func.extra.len());
                    let mut p = to_idx(at(view.data, inst, 0));
                    let mut ordinal = 0u32;
                    let mut scrutinee = None;

                    for &field in fields {
                        match field {
                            Field::Value => {
                                let old_v = at(view.extra, p, 0);
                                scrutinee = Some(old_v);
                                with alloc = wave_alloc { fixups.push(Fixup { place: func.extra.len(), in_data: false }) };
                                func.extra.push(round.resolve(b_u32, old_v, len));
                                p += 1;
                            }
                            Field::Values => {
                                let n_u32 = at(view.extra, p, 0);
                                let n = to_idx(n_u32);
                                func.extra.push(n_u32);
                                p += 1;
                                for k in 0..n {
                                    let old_v = at(view.extra, p + k, 0);
                                    with alloc = wave_alloc { fixups.push(Fixup { place: func.extra.len(), in_data: false }) };
                                    func.extra.push(round.resolve(b_u32, old_v, len));
                                }
                                p += n;
                            }
                            Field::Target => {
                                p = emit_target(view, round, b_u32, ordinal, p, &mut func, &mut fixups, wave_alloc);
                                ordinal += 1;
                            }
                            Field::Cases => {
                                let width = scrutinee.map_or(0, |s| to_idx(Ty(at(view.tys, to_idx(s), 0)).const_words()));
                                let n_u32 = at(view.extra, p, 0);
                                let n = to_idx(n_u32);
                                func.extra.push(n_u32);
                                p += 1;
                                for _ in 0..n {
                                    for k in 0..width {
                                        func.extra.push(at(view.extra, p + k, 0));
                                    }
                                    p += width;
                                    p = emit_target(view, round, b_u32, ordinal, p, &mut func, &mut fixups, wave_alloc);
                                    ordinal += 1;
                                }
                            }
                            Field::Blocks | Field::Mask => {
                                let n_u32 = at(view.extra, p, 0);
                                let n = to_idx(n_u32);
                                func.extra.push(n_u32);
                                p += 1;
                                for k in 0..n {
                                    func.extra.push(at(view.extra, p + k, 0));
                                }
                                p += n;
                            }
                            Field::Const => {
                                let w = to_idx(Ty(at(view.tys, inst, 0)).const_words());
                                for k in 0..w {
                                    func.extra.push(at(view.extra, p + k, 0));
                                }
                                p += w;
                            }
                            Field::Block
                            | Field::Imm
                            | Field::Offset
                            | Field::IntCond
                            | Field::FloatCond
                            | Field::Rmw
                            | Field::Ref
                            | Field::Sig
                            | Field::Slot
                            | Field::Intrinsic
                            | Field::Asm => {
                                func.extra.push(at(view.extra, p, 0));
                                p += 1;
                            }
                        }
                    }
                    extra_start
                }
            };
            let new_idx = func.ops.len();
            func.ops.push(at(view.ops, inst, 0));
            func.flags.push(at(view.flags, inst, 0));
            func.tys.push(at(view.tys, inst, 0));
            func.data.push(data);
            func.attrs.push(at(view.attrs, inst, 0));
            func.locs.push(at(view.locs, inst, 0));
            set_at(&mut full_map, inst, to_u32(new_idx));
        }
    }

    // Resolve all virtual value IDs to final output instruction indices.
    for fix in fixups.iter() {
        let word = if fix.in_data {
            func.data.get_mut(fix.place)
        } else {
            func.extra.get_mut(fix.place)
        };
        let Some(slot) = word else {
            return Err(SimplifyError::Refused { inst: 0, what: "fixup out of bounds in jump_thread" });
        };
        let mapped = at(&full_map, to_idx(*slot), NONE);
        if mapped == NONE {
            return Err(SimplifyError::Refused {
                inst: 0,
                what: "a use of an unmapped value in jump_thread",
            });
        }
        *slot = mapped;
    }

    if u32::try_from(func.ops.len()).is_err() || u32::try_from(func.extra.len()).is_err() {
        return Err(SimplifyError::Refused { inst: 0, what: "an output past LIR's columns in jump_thread" });
    }
    if cfg!(debug_assertions) {
        verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    }
    Ok(func)
}

/// Emit one target and return the next input word. A parameter binds one
/// value per incoming argument, including when the same argument is later
/// forwarded both as an explicit operand and as a promoted SSA value.
fn emit_target<A: Allocator>(
    view: &View<'_>,
    round: &Round<'_>,
    pred: u32,
    ordinal: u32,
    start: usize,
    func: &mut Func<A>,
    fixups: &mut blaze_own::cap::Vec<Fixup>,
    wave_alloc: blaze_own::Alloc<'_>,
) -> usize {
    let original = TargetSlice {
        block: at(view.extra, start, NONE),
        args_start: start + 2,
        args_len: to_idx(at(view.extra, start + 1, 0)),
    };
    let found = match round.threaded.binary_search_by_key(&(pred, ordinal), |e| (e.pred, e.ordinal)) {
        Ok(i) => round.threaded.get(i),
        Err(_) => None,
    };
    let (target, params) = match found {
        Some(edge) => (edge.target, view.params(Block(edge.m_block))),
        None => (original, 0..0),
    };
    let first = round.promotions.partition_point(|pr| pr.succ < target.block);
    let tail = round.promotions.get(first..).unwrap_or(&[]);
    let promos = tail.get(..tail.partition_point(|pr| pr.succ == target.block)).unwrap_or(&[]);
    func.extra.push(target.block);
    func.extra.push(to_u32(target.args_len + promos.len()));
    let incoming = |k: usize| at(view.extra, original.args_start + k, NONE);
    for k in 0..target.args_len {
        let value = at(view.extra, target.args_start + k, NONE);
        let idx = to_idx(value);
        if view.op(idx) == Op::Uninit {
            // One freeze per argument position, never one per Uninit instruction.
            // The operand can be forward-numbered. The result is already an output ID.
            with alloc = wave_alloc { fixups.push(Fixup { place: func.ops.len(), in_data: true }) };
            let ty = Ty(at(view.tys, idx, 0));
            let frozen = super::dce::push_raw_inst(func, Op::Freeze, Flags::NONE, ty, value);
            func.extra.push(frozen);
        } else {
            let arg = if params.contains(&idx) { incoming(idx - params.start) } else { value };
            with alloc = wave_alloc { fixups.push(Fixup { place: func.extra.len(), in_data: false }) };
            func.extra.push(round.resolve(pred, arg, view.len()));
        }
    }
    for promo in promos {
        let arg = if found.is_some() { incoming(to_idx(promo.m_param_idx)) } else { promo.m_param_inst };
        with alloc = wave_alloc { fixups.push(Fixup { place: func.extra.len(), in_data: false }) };
        func.extra.push(round.resolve(pred, arg, view.len()));
    }
    original.args_start + original.args_len
}

/// Bind unspecified bits before any pass can substitute a parameter, including
/// the single-predecessor coalescer. No later rewrite creates fresh Uninit values.
fn has_uninit_args(view: &View<'_>) -> bool {
    if !view.ops.contains(&Op::Uninit.to_byte()) {
        return false;
    }
    (0..view.blocks()).any(|b| {
        let mut found = false;
        each(view, view.terminator(Block(to_u32(b))), |item| {
            if let Item::Edge(Edge { args: Some((start, len)), .. }) = item {
                found |= view.extra.get(start..).and_then(|tail| tail.get(..len))
                    .map_or(true, |args| args.iter().any(|&v| view.op(to_idx(v)) == Op::Uninit));
            }
        });
        found
    })
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

/// Threads phi-discriminant branches (`br`/`switch` on integer tags or niche `null`/non-null
/// pointers), collapses trivial forwarding blocks, and merges single-predecessor `jump` chains
/// over `view` in `alloc`, returning verified LIR.
pub fn thread_jumps<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    if view.blocks() == 0 {
        return Err(SimplifyError::Refused { inst: 0, what: "a function with no blocks" });
    }
    // A dominating branch can constrain a poll parameter only until Suspend
    // rebinds it. Thread the split coroutine once those definitions are explicit.
    if view.ops.contains(&Op::Suspend.to_byte()) {
        verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
        return Ok(view.to_func_in(alloc));
    }
    let oversized = view.blocks() > MAX_THREAD_BLOCKS || view.len() > MAX_THREAD_INSTS;
    let mut cur = if has_uninit_args(&view) {
        apply_round(&view, &Round::default(), alloc)?
    } else if oversized {
        return coalesce_cfg(view, alloc);
    } else {
        view.to_func_in(alloc)
    };
    if oversized || cur.ops.len() > MAX_THREAD_INSTS {
        return coalesce_cfg(cur.view(), alloc);
    }
    let mut any_coalesced = false;

    for _round in 0..MAX_ROUNDS {
        let v = cur.view();
        let blocks = v.blocks();
        let cfg = Cfg::build(&v, alloc, wave_alloc)?;
        let global_vals = compute_global_vals(&v, &cfg, wave_alloc);
        let mut local_buf = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<EvalVal>| with alloc = wave_alloc { v.free() },
        );

        // Phase 1: direct terminator folding for any reachable block whose `Br` or `Switch`
        // outcome is statically decided by `global_vals` or dominating single-edge branch facts.
        let mut fold_jumps = crate::simplify::scratch_filled(v.len(), NONE, wave_alloc);
        let mut any_fold = false;
        for &b in cfg.inner.rpo.iter() {
            let term = v.terminator(Block(b));
            if !matches!(v.op(term), Op::Br | Op::Switch) {
                continue;
            }
            let chosen = with alloc = wave_alloc {
                eval_block_terminator(&v, &cfg, b, &global_vals, &mut local_buf)
            };
            if let Some(chosen) = chosen {
                set_at(&mut fold_jumps, term, chosen);
                any_fold = true;
            }
        }
        if any_fold {
            let folded = fold_terminators(v, fold_jumps, alloc, wave_alloc)?;
            let cleaned = dead(folded.view(), alloc)?;
            cur = coalesce_cfg(cleaned.view(), alloc)?;
            any_coalesced = true;
            continue;
        }

        // Phase 1b: lower reachable `Op::Switch` on a 2-valued `Select` (or `i1` / conversion of
        // one) directly into `Op::Br(Flags::NONE, cond, target_t, target_f)` (or `Op::Jump` when
        // both resolved targets and argument lists match), immediately cleaning up dead `Select`s
        // and unreachable trap blocks.
        let mut switch_rewrites = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<(usize, SwitchRewrite)>| with alloc = wave_alloc { v.free() },
        );
        for &b in cfg.inner.rpo.iter() {
            let term = v.terminator(Block(b));
            if v.op(term) != Op::Switch {
                continue;
            }
            if let Some(rew) = plan_two_valued_switch_rewrite(&v, term) {
                with alloc = wave_alloc { switch_rewrites.push((term, rew)) };
            }
        }
        if !switch_rewrites.is_empty() {
            switch_rewrites.sort_unstable_by_key(|&(inst, _)| inst);
            let lowered = rewrite_two_valued_switches(&v, &switch_rewrites, alloc)?;
            let cleaned = dead(lowered.view(), alloc)?;
            cur = coalesce_cfg(cleaned.view(), alloc)?;
            any_coalesced = true;
            continue;
        }

        // Phase 2: phi-discriminant & forwarding-block edge threading (Patterns A & B).
        let cross = CrossUses::build(&v, &cfg, wave_alloc);
        let mut post_scratch = PostScratch::new(blocks, wave_alloc);
        let mut round_edges = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<ThreadedEdge>| with alloc = wave_alloc { v.free() },
        );
        let mut round_promos = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<Promotion>| with alloc = wave_alloc { v.free() },
        );
        let mut round_hoisted = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
        );
        let mut round_renames = super::scratch_vec(0, wave_alloc);
        let analysis = ThreadAnalysis { view: &v, cfg: &cfg, cross: &cross, global_vals: &global_vals };
        let mut claimed_m = crate::simplify::scratch_filled(blocks, false, wave_alloc);
        let mut claimed_ep = crate::simplify::scratch_filled(blocks, false, wave_alloc);

        // Bottom-up walk so nested multi-level Switch chains (B0 -> B1 -> Body) thread inner B1
        // before outer B0, collapsing cross-block payload uses cleanly in consecutive rounds.
        for m in (1..blocks).rev() {
            if at(&claimed_m, m, false) || at(&claimed_ep, m, false) {
                continue;
            }
            let allow_promotions = round_edges.is_empty();
            let cfg_alloc = alloc;
            let plan = with alloc = wave_alloc { plan_block_threading(
                &analysis,
                to_u32(m),
                allow_promotions,
                &mut local_buf,
                &mut post_scratch,
                cfg_alloc,
            ) };
            let Some(plan) = plan else {
                continue;
            };
            if !plan.promotions.is_empty() || !plan.hoisted.is_empty() {
                if !round_edges.is_empty() {
                    // Defer promotion/hoist-bearing block to next round so scopes stay disjoint.
                    continue;
                }
                with alloc = wave_alloc { round_edges.extend_from_slice(&plan.edges) };
                with alloc = wave_alloc { round_promos.extend_from_slice(&plan.promotions) };
                with alloc = wave_alloc { round_hoisted.extend_from_slice(&plan.hoisted) };
                round_renames = plan.renames;
                break;
            }
            // Zero-promotion threading: ensure none of this block's endpoints collide with an
            // already-accepted `M` in the same round.
            let mut conflict = false;
            for edge in plan.edges.iter() {
                if at(&claimed_m, to_idx(edge.pred), false) || at(&claimed_m, to_idx(edge.target.block), false) {
                    conflict = true;
                    break;
                }
            }
            if conflict {
                continue;
            }
            set_at(&mut claimed_m, to_idx(plan.m_block), true);
            for edge in plan.edges.iter() {
                set_at(&mut claimed_ep, to_idx(edge.pred), true);
                set_at(&mut claimed_ep, to_idx(edge.target.block), true);
            }
            with alloc = wave_alloc { round_edges.extend_from_slice(&plan.edges) };
        }

        if round_edges.is_empty() {
            if !any_coalesced {
                cur = coalesce_cfg(cur.view(), alloc)?;
            }
            break;
        }

        round_edges.sort_unstable_by_key(|e| (e.pred, e.ordinal));
        let round = Round {
            threaded: &round_edges,
            promotions: &round_promos,
            renames: &round_renames,
            hoisted: &round_hoisted,
        };
        let threaded_func = apply_round(&v, &round, alloc)?;
        cur = coalesce_cfg(threaded_func.view(), alloc)?;
        any_coalesced = true;
    }

    verify::verify_in(cur.view(), cur.allocator()).map_err(SimplifyError::Verify)?;
    Ok(cur)
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::{Block, Flags, IntCond, Op, ParamFactsRec, Ty, View, thread_jumps, verify};
    use crate::{
        BlockKind, Builder, Full,
        builder::{Facts, MemAttrs, Param, Variadic},
        eval::{Outcome, Val, run_in},
        func::{Conv, SlotKind},
        print,
        simplify::{dead, propagate, scalar_replace},
        tests::must_ok_msg,
    };

    const FUEL: u64 = 200_000;

    fn count_op(view: View<'_>, target: Op) -> usize {
        (0..view.len()).filter(|&inst| view.op(inst) == target).count()
    }

    #[test]
    fn forwarding_binds_one_uninit_choice_per_incoming_argument() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, middle, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let bits = b.uninit(Ty::I64);
        b.jump((middle, &[bits, bits]));
        b.begin(middle);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        b.jump((exit, &[x, x, y]));
        b.begin(exit);
        let a = b.param(Ty::I64);
        let c = b.param(Ty::I64);
        let d = b.param(Ty::I64);
        let pair = b.binary(Op::Xor, Flags::NONE, a, c);
        let result = b.binary(Op::Add, Flags::NONE, pair, d);
        b.ret(&[result]);

        let input = must_ok_msg(b.finish_checked(), "valid forwarding chain");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread forwarding chain");
        let v = out.view();
        assert_eq!(count_op(v, Op::Freeze), 2);
        let Some(xor) = (0..v.len()).find(|&i| v.op(i) == Op::Xor) else {
            panic!("forwarded pair");
        };
        let mut operands = v.operands(xor);
        let first = operands.value();
        assert_eq!(first, operands.value());
        assert_eq!(v.op(first.index()), Op::Freeze);
        let Some(add) = (0..v.len()).find(|&i| v.op(i) == Op::Add) else {
            panic!("independent argument");
        };
        let mut operands = v.operands(add);
        let _pair = operands.value();
        let second = operands.value();
        assert_ne!(first, second);
        assert_eq!(v.op(second.index()), Op::Freeze);
    }

    /// Full end-to-end inlined `Range::into_iter` + `Range::next` loop collapse test:
    /// starts with stack-allocated `Range<usize>` (16B) + `Memcpy` into `iter_slot` +
    /// `sret Option<usize>` (16B, partially written on `None` arm!) + `Switch` on tag,
    /// runs `scalar_replace -> propagate -> thread_jumps -> propagate -> dead`, verifies:
    /// - 0 `StackSlot`s, 0 `Switch`es, 0 memory ops
    /// - exact 2-block canonical counted loop (`entry -> Header(acc, i) -> Body -> Header / Exit`)
    /// - exact evaluator equivalence across `n in [0, 1, 2, 5, 10, 50]`.
    #[test]
    fn inlined_range_next_collapses_to_canonical_counted_loop() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let [entry, header, some_arm, none_arm, join, unreach, body, exit] =
            [(); 8].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let range_slot = b.slot(16, 3, SlotKind::Temp);
        let iter_slot = b.slot(16, 3, SlotKind::Temp);
        let opt_slot = b.slot(16, 3, SlotKind::Temp);
        let p_range = b.slot_addr(range_slot);
        let p_iter = b.slot_addr(iter_slot);
        let zero = b.iconst(Ty::I64, 0);
        b.store(Flags::NONE, zero, p_range, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, n, p_range, 8, MemAttrs::aligned(3));
        let len16 = b.iconst(Ty::I64, 16);
        b.bulk(Op::Memcpy, Flags::NONE, p_iter, p_range, len16, MemAttrs::aligned(3));
        b.jump((header, &[zero]));

        b.begin(header);
        let acc = b.param(Ty::I64);
        let p_it = b.slot_addr(iter_slot);
        let cur = b.load(Ty::I64, Flags::NONE, p_it, 0, MemAttrs::aligned(3));
        let end = b.load(Ty::I64, Flags::NONE, p_it, 8, MemAttrs::aligned(3));
        let has_next = b.icmp(IntCond::Ult, cur, end);
        b.br(Flags::NONE, has_next, (some_arm, &[]), (none_arm, &[]));

        b.begin(some_arm);
        let one = b.iconst(Ty::I64, 1);
        let next_i = b.binary(Op::Add, Flags::NONE, cur, one);
        let p_it2 = b.slot_addr(iter_slot);
        b.store(Flags::NONE, next_i, p_it2, 0, MemAttrs::aligned(3));
        let p_opt = b.slot_addr(opt_slot);
        b.store(Flags::NONE, one, p_opt, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, cur, p_opt, 8, MemAttrs::aligned(3));
        b.jump((join, &[]));

        b.begin(none_arm);
        let p_opt2 = b.slot_addr(opt_slot);
        let tag_none = b.iconst(Ty::I64, 0);
        // Partially written Option::None: payload at +8 is NOT written!
        b.store(Flags::NONE, tag_none, p_opt2, 0, MemAttrs::aligned(3));
        b.jump((join, &[]));

        b.begin(join);
        let p_opt3 = b.slot_addr(opt_slot);
        let tag = b.load(Ty::I64, Flags::NONE, p_opt3, 0, MemAttrs::aligned(3));
        b.switch(tag, (unreach, &[]), &[(0, (exit, &[])), (1, (body, &[]))]);

        b.begin(unreach);
        b.unreachable();

        b.begin(body);
        let p_opt4 = b.slot_addr(opt_slot);
        let val = b.load(Ty::I64, Flags::NONE, p_opt4, 8, MemAttrs::aligned(3));
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, val);
        b.jump((header, &[acc_next]));

        b.begin(exit);
        b.ret(&[acc]);

        let input = must_ok_msg(b.finish_checked(), "valid input LIR");

        let s1 = must_ok_msg(scalar_replace(input.view(), alloc), "sroa");
        let s2 = must_ok_msg(propagate(s1.view(), alloc), "propagate 1");
        let s3 = must_ok_msg(thread_jumps(s2.view(), alloc), "thread_jumps");
        let s4 = must_ok_msg(propagate(s3.view(), alloc), "propagate 2");
        let out = must_ok_msg(dead(s4.view(), alloc), "dead");
        must_ok_msg(verify(out.view()), "final output verifies");

        let v = out.view();
        assert_eq!(out.slots.len(), 0, "expected 0 stack slots:\n{}", print(v));
        assert_eq!(count_op(v, Op::Switch), 0, "expected 0 switches:\n{}", print(v));
        assert_eq!(count_op(v, Op::Load), 0, "expected 0 loads:\n{}", print(v));
        assert_eq!(count_op(v, Op::Store), 0, "expected 0 stores:\n{}", print(v));
        assert_eq!(count_op(v, Op::Memcpy), 0, "expected 0 memcpys:\n{}", print(v));
        assert_eq!(count_op(v, Op::Br), 1, "expected exactly 1 loop branch:\n{}", print(v));
        // Exact 4-block canonical counted loop CFG: entry -> header <-> body, header -> exit.
        assert_eq!(v.blocks(), 4, "expected 4 blocks (entry, header, body, exit):\n{}", print(v));

        for n_val in [0u128, 1, 2, 5, 10, 50] {
            let expected = n_val * n_val.saturating_sub(1) / 2;
            let before = must_ok_msg(run_in(input.view(), &[Val::Int(n_val)], FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &[Val::Int(n_val)], FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for n={n_val}");
            assert!(
                matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(expected)]),
                "unexpected result for n={n_val}: {after:?}"
            );
        }
    }

    /// Full end-to-end inlined `slice::Iter::next` loop collapse test (niche pointer `Option<&T>`):
    /// `iter_slot` holds `{ ptr: ptr, end: ptr }` and `opt_slot` holds niche `Option<&i64>`
    /// (`null` = `None`, non-null = `Some(elem_ptr)`). Runs the full pipeline and verifies:
    /// - BOTH `iter_slot` and `opt_slot` promote 100% (only the backing slice `data_slot` remains)
    /// - 0 `Op::Null` instructions remain
    /// - exact 4-block canonical loop (`entry -> header <-> body, header -> exit`)
    /// - exact evaluator equivalence across `len in [0, 1, 2, 3, 4]`.
    #[test]
    fn inlined_slice_iter_next_collapses_niche_option_loop() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let [entry, header, some_arm, none_arm, join, body, exit] =
            [(); 7].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let len = b.param(Ty::I64);
        let data_slot = b.slot(32, 3, SlotKind::Temp);
        let iter_slot = b.slot(16, 3, SlotKind::Temp);
        let opt_slot = b.slot(8, 3, SlotKind::Temp);
        let base = b.slot_addr(data_slot);
        for (idx, val) in [10u128, 20, 30, 40].into_iter().enumerate() {
            let c = b.iconst(Ty::I64, val);
            b.store(Flags::NONE, c, base, must_ok_msg(i32::try_from(idx * 8), "store offset fits i32"), MemAttrs::aligned(3));
        }
        let eight_e = b.iconst(Ty::I64, 8);
        let byte_len = b.binary(Op::Mul, Flags::NONE, len, eight_e);
        let end_ptr = b.ptr_add(Flags::INBOUNDS, base, byte_len);
        let p_iter = b.slot_addr(iter_slot);
        b.store(Flags::NONE, base, p_iter, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, end_ptr, p_iter, 8, MemAttrs::aligned(3));
        let zero = b.iconst(Ty::I64, 0);
        b.jump((header, &[zero]));

        b.begin(header);
        let acc = b.param(Ty::I64);
        let p_it = b.slot_addr(iter_slot);
        let cur = b.load(Ty::PTR, Flags::NONE, p_it, 0, MemAttrs::aligned(3));
        let end = b.load(Ty::PTR, Flags::NONE, p_it, 8, MemAttrs::aligned(3));
        let done = b.icmp(IntCond::Eq, cur, end);
        b.br(Flags::NONE, done, (none_arm, &[]), (some_arm, &[]));

        b.begin(some_arm);
        let eight = b.iconst(Ty::I64, 8);
        let next_ptr = b.ptr_add(Flags::INBOUNDS, cur, eight);
        let p_it2 = b.slot_addr(iter_slot);
        b.store(Flags::NONE, next_ptr, p_it2, 0, MemAttrs::aligned(3));
        let p_opt = b.slot_addr(opt_slot);
        b.store(Flags::NONE, cur, p_opt, 0, MemAttrs::aligned(3));
        b.jump((join, &[]));

        b.begin(none_arm);
        let p_opt2 = b.slot_addr(opt_slot);
        let null_p = b.null();
        b.store(Flags::NONE, null_p, p_opt2, 0, MemAttrs::aligned(3));
        b.jump((join, &[]));

        b.begin(join);
        let p_opt3 = b.slot_addr(opt_slot);
        let opt_ptr = b.load(Ty::PTR, Flags::NONE, p_opt3, 0, MemAttrs::aligned(3));
        let null_cmp = b.null();
        let is_none = b.icmp(IntCond::Eq, opt_ptr, null_cmp);
        b.br(Flags::NONE, is_none, (exit, &[]), (body, &[]));

        b.begin(body);
        let p_opt4 = b.slot_addr(opt_slot);
        let elem_ptr = b.load(Ty::PTR, Flags::NONE, p_opt4, 0, MemAttrs::aligned(3));
        let elem = b.load(Ty::I64, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(3));
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, elem);
        b.jump((header, &[acc_next]));

        b.begin(exit);
        b.ret(&[acc]);

        let input = must_ok_msg(b.finish_checked(), "valid slice iter input");

        let s1 = must_ok_msg(scalar_replace(input.view(), alloc), "sroa");
        let s2 = must_ok_msg(propagate(s1.view(), alloc), "propagate 1");
        let s3 = must_ok_msg(thread_jumps(s2.view(), alloc), "thread_jumps");
        let s4 = must_ok_msg(propagate(s3.view(), alloc), "propagate 2");
        let out = must_ok_msg(dead(s4.view(), alloc), "dead");
        must_ok_msg(verify(out.view()), "final output verifies");

        let v = out.view();
        assert_eq!(out.slots.len(), 1, "only data_slot should remain:\n{}", print(v));
        assert_eq!(count_op(v, Op::Null), 0, "expected 0 null niche checks left:\n{}", print(v));
        assert_eq!(count_op(v, Op::Br), 1, "expected 1 loop branch:\n{}", print(v));
        assert_eq!(v.blocks(), 4, "expected 4 blocks (entry, header, body, exit):\n{}", print(v));

        for (len_val, expected) in [(0u128, 0u128), (1, 10), (2, 30), (3, 60), (4, 100)] {
            let before = must_ok_msg(run_in(input.view(), &[Val::Int(len_val)], FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &[Val::Int(len_val)], FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for len={len_val}");
            assert!(
                matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(expected)]),
                "unexpected result for len={len_val}: {after:?}"
            );
        }
    }

    /// Tests external `nonnull` slice pointer parameter (`&[i64]`) through niche `Option<&i64>`
    /// loop collapse, confirming 0 stack slots and 0 null niche checks remain.
    #[test]
    fn nonnull_param_slice_iter_collapses_to_canonical_loop() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let mut ptr_param = Param::of(Ty::PTR);
        ptr_param.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
        let sig = b.sig(Conv::C, Variadic::No, &[ptr_param, Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let [entry, header, some_arm, none_arm, join, body, exit] =
            [(); 7].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let start_p = b.param(Ty::PTR);
        let end_p = b.param(Ty::PTR);
        let iter_slot = b.slot(16, 3, SlotKind::Temp);
        let opt_slot = b.slot(8, 3, SlotKind::Temp);
        let p_iter = b.slot_addr(iter_slot);
        b.store(Flags::NONE, start_p, p_iter, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, end_p, p_iter, 8, MemAttrs::aligned(3));
        let zero = b.iconst(Ty::I64, 0);
        b.jump((header, &[zero]));

        b.begin(header);
        let acc = b.param(Ty::I64);
        let p_it = b.slot_addr(iter_slot);
        let cur = b.load(Ty::PTR, Flags::NONE, p_it, 0, MemAttrs::aligned(3));
        let end = b.load(Ty::PTR, Flags::NONE, p_it, 8, MemAttrs::aligned(3));
        let done = b.icmp(IntCond::Eq, cur, end);
        b.br(Flags::NONE, done, (none_arm, &[]), (some_arm, &[]));

        b.begin(some_arm);
        let eight = b.iconst(Ty::I64, 8);
        let next_ptr = b.ptr_add(Flags::INBOUNDS, cur, eight);
        let p_it2 = b.slot_addr(iter_slot);
        b.store(Flags::NONE, next_ptr, p_it2, 0, MemAttrs::aligned(3));
        let p_opt = b.slot_addr(opt_slot);
        b.store(Flags::NONE, cur, p_opt, 0, MemAttrs::aligned(3));
        b.jump((join, &[]));

        b.begin(none_arm);
        let p_opt2 = b.slot_addr(opt_slot);
        let null_p = b.null();
        b.store(Flags::NONE, null_p, p_opt2, 0, MemAttrs::aligned(3));
        b.jump((join, &[]));

        b.begin(join);
        let p_opt3 = b.slot_addr(opt_slot);
        let opt_ptr = b.load(Ty::PTR, Flags::NONE, p_opt3, 0, MemAttrs::aligned(3));
        let null_cmp = b.null();
        let is_some = b.icmp(IntCond::Ne, opt_ptr, null_cmp);
        b.br(Flags::NONE, is_some, (body, &[]), (exit, &[]));

        b.begin(body);
        let p_opt4 = b.slot_addr(opt_slot);
        let elem_ptr = b.load(Ty::PTR, Flags::NONE, p_opt4, 0, MemAttrs::aligned(3));
        let elem = b.load(Ty::I64, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(3));
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, elem);
        b.jump((header, &[acc_next]));

        b.begin(exit);
        b.ret(&[acc]);

        let input = must_ok_msg(b.finish_checked(), "valid nonnull slice iter input");
        let s1 = must_ok_msg(scalar_replace(input.view(), alloc), "sroa");
        let s2 = must_ok_msg(propagate(s1.view(), alloc), "propagate 1");
        let s3 = must_ok_msg(thread_jumps(s2.view(), alloc), "thread_jumps");
        let s4 = must_ok_msg(propagate(s3.view(), alloc), "propagate 2");
        let out = must_ok_msg(dead(s4.view(), alloc), "dead");
        must_ok_msg(verify(out.view()), "final output verifies");

        let v = out.view();
        assert_eq!(out.slots.len(), 0, "expected 0 slots:\n{}", print(v));
        assert_eq!(count_op(v, Op::Null), 0, "expected 0 nulls:\n{}", print(v));
        assert_eq!(count_op(v, Op::Br), 1, "expected 1 branch:\n{}", print(v));
        assert_eq!(v.blocks(), 4, "expected 4 blocks:\n{}", print(v));
    }

    /// Tests Pattern A (`icmp` + `br` on integer phi), Pattern B (chained forwarding blocks),
    /// and Pattern C (single-predecessor merge) standalone via `thread_jumps`.
    #[test]
    fn threads_icmp_br_forwarding_chain_and_single_pred_merge() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let [entry, left, right, fwd, join, take_a, take_b, tail] =
            [(); 8].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let c = b.icmp(IntCond::Sgt, x, z);
        b.br(Flags::NONE, c, (left, &[]), (right, &[]));

        b.begin(left);
        let one = b.iconst(Ty::I64, 1);
        b.jump((fwd, &[one, x]));

        b.begin(right);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((fwd, &[zero, y]));

        // Trivial forwarding block (Pattern B).
        b.begin(fwd);
        let f_tag = b.param(Ty::I64);
        let f_val = b.param(Ty::I64);
        b.jump((join, &[f_tag, f_val]));

        // Phi-discriminant join block (Pattern A).
        b.begin(join);
        let tag = b.param(Ty::I64);
        let val = b.param(Ty::I64);
        let zero_cmp = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, tag, zero_cmp);
        b.br(Flags::NONE, is_zero, (take_b, &[]), (take_a, &[]));

        b.begin(take_a);
        let ten = b.iconst(Ty::I64, 10);
        let a_res = b.binary(Op::Add, Flags::NONE, val, ten);
        b.jump((tail, &[a_res]));

        b.begin(take_b);
        let twenty = b.iconst(Ty::I64, 20);
        let b_res = b.binary(Op::Add, Flags::NONE, val, twenty);
        b.jump((tail, &[b_res]));

        b.begin(tail);
        let out_val = b.param(Ty::I64);
        b.ret(&[out_val]);

        let input = must_ok_msg(b.finish_checked(), "valid input");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
        must_ok_msg(verify(out.view()), "output verifies");

        assert_eq!(count_op(out.view(), Op::Br), 1, "join branch must be threaded away:\n{}", print(out.view()));
        assert_eq!(out.view().blocks(), 4, "expected entry, left+take_a, right+take_b, tail:\n{}", print(out.view()));

        for args in [[5u128, 7], [0, 7]] {
            let vals = args.map(Val::Int);
            let before = must_ok_msg(run_in(input.view(), &vals, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(out.view(), &vals, FUEL, alloc), "eval output");
            assert_eq!(before, after, "mismatch for {args:?}");
        }
    }

    /// Exact Rust `slice::Iter::next` niche `Option<&T>` discriminant pattern:
    /// `d = ptr_addr(opt_ptr)` -> `is_le0 = icmp ule d, 0` -> `tag = select is_le0, d, 1` ->
    /// `trunc i1 tag` -> `br`. Verifies `thread_jumps` collapses to 1 branch, 0 `Select`,
    /// 0 `PtrAddr`, and exact evaluator equivalence via `run_in`.
    #[test]
    fn threads_niche_ptr_to_int_select_ule_zero_loop() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let mut ptr_param = Param::of(Ty::PTR);
        ptr_param.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[ptr_param, Param::of(Ty::I64)],
            &[Param::of(Ty::I64), Param::of(Ty::PTR)],
        );
        b.set_signature(sig);

        let [entry, header, some_arm, none_arm, merge, body, exit] =
            [(); 7].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let start_ptr = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let init_last = b.null();
        b.jump((header, &[zero, zero, init_last]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let last_ptr = b.param(Ty::PTR);
        let has_next = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, has_next, (some_arm, &[]), (none_arm, &[]));

        b.begin(some_arm);
        b.jump((merge, &[start_ptr]));

        b.begin(none_arm);
        let null_p = b.null();
        b.jump((merge, &[null_p]));

        b.begin(merge);
        let opt_ptr = b.param(Ty::PTR);
        let d = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, opt_ptr);
        let z0 = b.iconst(Ty::I64, 0);
        let is_le0 = b.icmp(IntCond::Ule, d, z0);
        let c1 = b.iconst(Ty::I64, 1);
        let tag = b.select(Flags::NONE, is_le0, d, c1);
        let is_some = b.convert(Op::Trunc, Flags::NONE, Ty::I1, tag);
        b.br(Flags::NONE, is_some, (body, &[]), (exit, &[]));

        b.begin(body);
        let one = b.iconst(Ty::I64, 1);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, i);
        b.jump((header, &[i_next, acc_next, opt_ptr]));

        b.begin(exit);
        b.ret(&[acc, last_ptr]);

        let input = must_ok_msg(b.finish_checked(), "valid niche ptr_addr/select input");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
        must_ok_msg(verify(out.view()), "output verifies");

        let v = out.view();
        assert_eq!(count_op(v, Op::Br), 1, "expected 1 loop branch:\n{}", print(v));
        assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects:\n{}", print(v));
        assert_eq!(count_op(v, Op::PtrAddr), 0, "expected 0 ptr_addrs:\n{}", print(v));
        assert_eq!(v.blocks(), 4, "expected 4 blocks (entry, header, body, exit):\n{}", print(v));

        let p0 = Val::Ptr { slot: Val::NO_SLOT, offset: 0x1000 };
        let p_null = Val::Ptr { slot: Val::NO_SLOT, offset: 0 };
        for n_val in [0u128, 1, 2, 5, 10] {
            let expected_sum = n_val * n_val.saturating_sub(1) / 2;
            let expected_ptr = if n_val == 0 { p_null } else { p0 };
            let args = [p0, Val::Int(n_val)];
            let before = must_ok_msg(run_in(input.view(), &args, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &args, FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for n={n_val}");
            assert!(
                matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(expected_sum), expected_ptr]),
                "unexpected result for n={n_val}: {after:?}"
            );
        }
    }

    /// Nested 2-layer `Switch` chain with cross-block payload uses:
    /// `B0(tag1, pay1, next_iv) -> {B_some1, B_none1} -> B1(tag2, pay2) -> {Exit, Body(uses pay1 & pay2)}`,
    /// including a `Switch` default arm passing `tag2` to `Trap2`.
    /// Verifies `thread_jumps` collapses BOTH `Switch`es completely in one call via bottom-up threading.
    #[test]
    fn threads_nested_double_switch_with_cross_block_payload() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let [entry, header, p_some, p_none, b0, trap1, b_some1, b_none1, b1, trap2, body, exit] =
            [(); 12].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let has_next = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, has_next, (p_some, &[]), (p_none, &[]));

        b.begin(p_some);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((b0, &[one, i, i_next]));

        b.begin(p_none);
        b.jump((b0, &[zero, zero, i]));

        b.begin(b0);
        let tag1 = b.param(Ty::I64);
        let pay1 = b.param(Ty::I64);
        let next_iv = b.param(Ty::I64);
        b.switch(tag1, (trap1, &[]), &[(0, (b_none1, &[])), (1, (b_some1, &[]))]);

        b.begin(trap1);
        b.trap(1);

        b.begin(b_some1);
        let ten = b.iconst(Ty::I64, 10);
        let pay1_scaled = b.binary(Op::Add, Flags::NONE, pay1, ten);
        b.jump((b1, &[one, pay1_scaled]));

        b.begin(b_none1);
        b.jump((b1, &[zero, acc]));

        b.begin(b1);
        let tag2 = b.param(Ty::I64);
        let pay2 = b.param(Ty::I64);
        b.switch(tag2, (trap2, &[tag2]), &[(0, (exit, &[])), (1, (body, &[]))]);

        b.begin(trap2);
        let _bad_tag = b.param(Ty::I64);
        b.trap(2);

        b.begin(body);
        // Uses BOTH `pay1` (param of `b0`) and `pay2` (param of `b1`), plus `next_iv` (param of `b0`).
        let both = b.binary(Op::Add, Flags::NONE, pay1, pay2);
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, both);
        b.jump((header, &[next_iv, acc_next]));

        b.begin(exit);
        b.ret(&[acc]);

        let input = must_ok_msg(b.finish_checked(), "valid nested double switch input");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
        must_ok_msg(verify(out.view()), "output verifies");

        let v = out.view();
        assert_eq!(count_op(v, Op::Switch), 0, "expected BOTH switches collapsed:\n{}", print(v));
        assert_eq!(count_op(v, Op::Trap), 0, "expected BOTH traps eliminated:\n{}", print(v));
        assert_eq!(count_op(v, Op::Br), 1, "expected 1 loop branch:\n{}", print(v));
        assert_eq!(v.blocks(), 4, "expected 4 blocks (entry, header, body, exit):\n{}", print(v));

        for n_val in [0u128, 1, 2, 5, 10] {
            let expected = n_val * (n_val + 9);
            let before = must_ok_msg(run_in(input.view(), &[Val::Int(n_val)], FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &[Val::Int(n_val)], FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for n={n_val}");
            assert!(
                matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(expected)]),
                "unexpected result for n={n_val}: {after:?}"
            );
        }
    }

    #[test]
    fn stride_three_null_check_needs_a_nonwrapping_length() {
        let alloc = blaze_own::testing::heap().alloc();
        // With wrapping multiplication, 0x5555_5555_5555_5556 * 3 gives 2.
        // With signed multiplication, -1 * 3 puts the end before the base.
        for (flags, end_flags, len_ty, expected_branches) in [
            (Flags::NONE, Flags::NUW, Ty::I64, 2),
            (Flags::NSW, Flags::NUW, Ty::I64, 2),
            (Flags::NUW, Flags::NUW, Ty::I64, 1),
            (Flags::NSW, Flags::NUW, Ty::I32, 1),
            // Even a NUW product can be a negative signed byte offset.
            (Flags::NUW, Flags::INBOUNDS, Ty::I64, 2),
        ] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let mut ptr = Param::of(Ty::PTR);
            ptr.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
            let sig = b.sig(Conv::C, Variadic::No, &[ptr, Param::of(len_ty)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, hdr, body, hit_null, exit] = [(); 5].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let base = b.param(Ty::PTR);
            let n = b.param(len_ty);
            let step = b.iconst(Ty::I64, 3);
            let bytes = if len_ty == Ty::I32 {
                let wide = b.convert(Op::Zext, Flags::NONE, Ty::I64, n);
                b.binary(Op::Mul, flags, step, wide)
            } else {
                b.binary(Op::Mul, flags, n, step)
            };
            let end = b.ptr_add(end_flags, base, bytes);
            b.jump((hdr, &[base]));

            b.begin(hdr);
            let p = b.param(Ty::PTR);
            let more = b.icmp(IntCond::Ne, p, end);
            b.br(Flags::NONE, more, (body, &[]), (exit, &[]));

            b.begin(body);
            let q = b.ptr_add(Flags::NONE, p, step);
            let null = b.null();
            let is_null = b.icmp(IntCond::Eq, q, null);
            b.br(Flags::NONE, is_null, (hit_null, &[]), (hdr, &[q]));

            b.begin(hit_null);
            let one = b.iconst(Ty::I64, 1);
            b.ret(&[one]);
            b.begin(exit);
            let zero = b.iconst(Ty::I64, 0);
            b.ret(&[zero]);

            let input = must_ok_msg(b.finish_checked(), "valid stride-three loop");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            let v = out.view();
            must_ok_msg(verify(v), "output verifies");
            assert_eq!(count_op(v, Op::Br), expected_branches, "{flags:?} {len_ty:?}:\n{}", print(v));
            assert_eq!(count_op(v, Op::Return), expected_branches);
        }
    }

    /// Exact live `for &x in slice` loop pattern with `NonNull` double niche checks + trap:
    /// `addr = ptr_addr(p); c0 = icmp ule addr, 0; tag = select c0, addr, 1;
    ///  br icmp(eq, tag, 0), exit, chk1; chk1: br icmp(ne, tag, 1), trap, body2`.
    /// Verifies BOTH `PtrAdd[INBOUNDS]` and loop-bounded `PtrAdd(Flags::NONE)` eliminate both
    /// niche branches, the trap block, `Select`, and `PtrAddr`, collapsing to a 4-block loop with
    /// a single exit (`icmp ne p, end`), plus evaluator equivalence via `run_in`.
    #[test]
    fn folds_slice_iter_nonnull_double_niche_branch_and_trap() {
        let alloc = blaze_own::testing::heap().alloc();

        for step_flags in [Flags::INBOUNDS, Flags::NONE] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let mut ptr_param = Param::of(Ty::PTR);
            ptr_param.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
            let sig = b.sig(Conv::C, Variadic::No, &[ptr_param, Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);

            let [entry, hdr, body, chk1, trap_blk, body2, exit] =
                [(); 7].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let x0 = b.param(Ty::PTR);
            let x1 = b.param(Ty::I64);
            let sh3 = b.iconst(Ty::I64, 3);
            let byte_len = b.binary(Op::Shl, Flags::NONE, x1, sh3);
            let end = b.ptr_add(Flags::INBOUNDS.union(Flags::NUW), x0, byte_len);
            let zero = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[x0, zero]));

            b.begin(hdr);
            let p = b.param(Ty::PTR);
            let acc = b.param(Ty::I64);
            let has_next = b.icmp(IntCond::Ne, p, end);
            b.br(Flags::NONE, has_next, (body, &[]), (exit, &[acc]));

            b.begin(body);
            let eight = b.iconst(Ty::I64, 8);
            let p_next = b.ptr_add(step_flags, p, eight);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c0 = b.icmp(IntCond::Ule, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c0, addr, c1);
            let is_none = b.icmp(IntCond::Eq, tag, z0);
            b.br(Flags::NONE, is_none, (exit, &[acc]), (chk1, &[]));

            b.begin(chk1);
            let not_one = b.icmp(IntCond::Ne, tag, c1);
            b.br(Flags::NONE, not_one, (trap_blk, &[]), (body2, &[]));

            b.begin(trap_blk);
            b.trap(1);

            b.begin(body2);
            let elem = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, elem);
            b.jump((hdr, &[p_next, acc_next]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);

            let input = must_ok_msg(b.finish_checked(), "valid slice iter niche branch input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(count_op(v, Op::Trap), 0, "expected 0 traps ({step_flags:?}):\n{}", print(v));
            assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects ({step_flags:?}):\n{}", print(v));
            assert_eq!(count_op(v, Op::PtrAddr), 0, "expected 0 ptr_addrs ({step_flags:?}):\n{}", print(v));
            assert_eq!(count_op(v, Op::Br), 1, "expected single loop exit branch ({step_flags:?}):\n{}", print(v));
            assert_eq!(v.blocks(), 4, "expected 4 blocks (entry, hdr, body, exit) ({step_flags:?}):\n{}", print(v));
        }

        // Runtime-evaluated equivalence check on the same double-niche-branch + trap pattern.
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let mut ptr_param = Param::of(Ty::PTR);
        ptr_param.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
        let sig = b.sig(Conv::C, Variadic::No, &[ptr_param, Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let [entry, hdr, body, chk1, trap_blk, body2, exit] =
            [(); 7].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let x0 = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((hdr, &[x0, zero, zero]));

        b.begin(hdr);
        let p = b.param(Ty::PTR);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let has_next = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, has_next, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let z0 = b.iconst(Ty::I64, 0);
        let p_next = b.ptr_add(Flags::INBOUNDS, p, z0);
        let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
        let c0 = b.icmp(IntCond::Ule, addr, z0);
        let c1 = b.iconst(Ty::I64, 1);
        let tag = b.select(Flags::NONE, c0, addr, c1);
        let is_none = b.icmp(IntCond::Eq, tag, z0);
        b.br(Flags::NONE, is_none, (exit, &[acc]), (chk1, &[]));

        b.begin(chk1);
        let not_one = b.icmp(IntCond::Ne, tag, c1);
        b.br(Flags::NONE, not_one, (trap_blk, &[]), (body2, &[]));

        b.begin(trap_blk);
        b.trap(1);

        b.begin(body2);
        let i_next = b.binary(Op::Add, Flags::NONE, i, c1);
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, i);
        b.jump((hdr, &[p_next, i_next, acc_next]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        let input = must_ok_msg(b.finish_checked(), "valid eval double-niche input");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
        must_ok_msg(verify(out.view()), "output verifies");

        let v = out.view();
        assert_eq!(count_op(v, Op::Trap), 0, "expected 0 traps:\n{}", print(v));
        assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects:\n{}", print(v));
        assert_eq!(count_op(v, Op::PtrAddr), 0, "expected 0 ptr_addrs:\n{}", print(v));
        assert_eq!(count_op(v, Op::Br), 1, "expected 1 loop branch:\n{}", print(v));
        assert_eq!(v.blocks(), 4, "expected 4 blocks:\n{}", print(v));

        let p0 = Val::Ptr { slot: Val::NO_SLOT, offset: 0x1000 };
        for n_val in [0u128, 1, 2, 5, 10] {
            let expected = n_val * n_val.saturating_sub(1) / 2;
            let args = [p0, Val::Int(n_val)];
            let before = must_ok_msg(run_in(input.view(), &args, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &args, FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for n={n_val}");
            assert!(
                matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(expected)]),
                "unexpected result for n={n_val}: {after:?}"
            );
        }
    }

    /// Tests `Op::Switch` on the `NonNull` niche tag (`select (icmp ule ptr_addr(p), 0), addr, 1`),
    /// verifying direct switch folding removes the switch, trap block, `Select`, and `PtrAddr`
    /// while preserving exact runtime semantics.
    #[test]
    fn folds_slice_iter_nonnull_switch_niche_tag() {
        let alloc = blaze_own::testing::heap().alloc();

        // Real slice::Iter loop with `PtrAdd[INBOUNDS](p, 8)` + `Load` + `Switch` on niche tag.
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let mut ptr_param = Param::of(Ty::PTR);
            ptr_param.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
            let sig = b.sig(Conv::C, Variadic::No, &[ptr_param, Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);

            let [entry, hdr, body, trap_blk, body2, exit] =
                [(); 6].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let x0 = b.param(Ty::PTR);
            let x1 = b.param(Ty::I64);
            let sh3 = b.iconst(Ty::I64, 3);
            let byte_len = b.binary(Op::Shl, Flags::NONE, x1, sh3);
            let end = b.ptr_add(Flags::INBOUNDS, x0, byte_len);
            let zero = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[x0, zero]));

            b.begin(hdr);
            let p = b.param(Ty::PTR);
            let acc = b.param(Ty::I64);
            let has_next = b.icmp(IntCond::Ne, p, end);
            b.br(Flags::NONE, has_next, (body, &[]), (exit, &[acc]));

            b.begin(body);
            let eight = b.iconst(Ty::I64, 8);
            let p_next = b.ptr_add(Flags::INBOUNDS, p, eight);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c0 = b.icmp(IntCond::Ule, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c0, addr, c1);
            b.switch(tag, (trap_blk, &[]), &[(0, (exit, &[acc])), (1, (body2, &[]))]);

            b.begin(trap_blk);
            b.trap(2);

            b.begin(body2);
            let elem = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, elem);
            b.jump((hdr, &[p_next, acc_next]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);

            let input = must_ok_msg(b.finish_checked(), "valid slice iter switch input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(count_op(v, Op::Switch), 0, "expected 0 switches:\n{}", print(v));
            assert_eq!(count_op(v, Op::Trap), 0, "expected 0 traps:\n{}", print(v));
            assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects:\n{}", print(v));
            assert_eq!(count_op(v, Op::PtrAddr), 0, "expected 0 ptr_addrs:\n{}", print(v));
            assert_eq!(count_op(v, Op::Br), 1, "expected 1 loop branch:\n{}", print(v));
            assert_eq!(v.blocks(), 4, "expected 4 blocks:\n{}", print(v));
        }

        // Runtime-evaluated equivalence check for `Op::Switch` on niche tag.
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let mut ptr_param = Param::of(Ty::PTR);
        ptr_param.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
        let sig = b.sig(Conv::C, Variadic::No, &[ptr_param, Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let [entry, hdr, body, trap_blk, body2, exit] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let x0 = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((hdr, &[x0, zero, zero]));

        b.begin(hdr);
        let p = b.param(Ty::PTR);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let has_next = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, has_next, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let z0 = b.iconst(Ty::I64, 0);
        let p_next = b.ptr_add(Flags::INBOUNDS, p, z0);
        let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
        let c0 = b.icmp(IntCond::Ule, addr, z0);
        let c1 = b.iconst(Ty::I64, 1);
        let tag = b.select(Flags::NONE, c0, addr, c1);
        b.switch(tag, (trap_blk, &[]), &[(0, (exit, &[acc])), (1, (body2, &[]))]);

        b.begin(trap_blk);
        b.trap(2);

        b.begin(body2);
        let i_next = b.binary(Op::Add, Flags::NONE, i, c1);
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, i);
        b.jump((hdr, &[p_next, i_next, acc_next]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        let input = must_ok_msg(b.finish_checked(), "valid eval switch niche input");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
        must_ok_msg(verify(out.view()), "output verifies");

        let v = out.view();
        assert_eq!(count_op(v, Op::Switch), 0, "expected 0 switches:\n{}", print(v));
        assert_eq!(count_op(v, Op::Trap), 0, "expected 0 traps:\n{}", print(v));
        assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects:\n{}", print(v));
        assert_eq!(count_op(v, Op::PtrAddr), 0, "expected 0 ptr_addrs:\n{}", print(v));
        assert_eq!(count_op(v, Op::Br), 1, "expected 1 loop branch:\n{}", print(v));
        assert_eq!(v.blocks(), 4, "expected 4 blocks:\n{}", print(v));

        let p0 = Val::Ptr { slot: Val::NO_SLOT, offset: 0x1000 };
        for n_val in [0u128, 1, 2, 5, 10] {
            let expected = n_val * n_val.saturating_sub(1) / 2;
            let args = [p0, Val::Int(n_val)];
            let before = must_ok_msg(run_in(input.view(), &args, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &args, FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for n={n_val}");
            assert!(
                matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(expected)]),
                "unexpected result for n={n_val}: {after:?}"
            );
        }
    }

    /// Soundness controls:
    /// 1. When the entry pointer does NOT carry `ParamFactsRec::NONNULL`, the `tag == 0` exit
    ///    branch MUST be preserved (and runtime behavior on `null` and wrap-to-zero matches
    ///    identically), while the impossible `tag != 1 -> trap` arm still folds cleanly because
    ///    `select (icmp ule addr, 0), addr, 1` is provably in `{0, 1}`.
    /// 2. When `end = ptr_add inbounds x0, -8` has a negative offset and `p_next = ptr_add p, 8`
    ///    lacks `INBOUNDS`, loop-bounded non-null propagation MUST refuse to assume `p_next` is
    ///    non-null so `tag == 0` is preserved.
    #[test]
    fn preserves_niche_zero_branch_for_nullable_raw_ptr() {
        let alloc = blaze_own::testing::heap().alloc();

        // Control 1: nullable raw pointer (no `ParamFactsRec::NONNULL`).
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);

            let [entry, hdr, body, chk1, trap_blk, body2, exit] =
                [(); 7].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let x0 = b.param(Ty::PTR);
            let x1 = b.param(Ty::I64);
            let sh3 = b.iconst(Ty::I64, 3);
            let byte_len = b.binary(Op::Shl, Flags::NONE, x1, sh3);
            let end = b.ptr_add(Flags::NONE, x0, byte_len);
            let zero = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[x0, zero]));

            b.begin(hdr);
            let p = b.param(Ty::PTR);
            let acc = b.param(Ty::I64);
            let has_next = b.icmp(IntCond::Ne, p, end);
            b.br(Flags::NONE, has_next, (body, &[]), (exit, &[acc]));

            b.begin(body);
            let eight = b.iconst(Ty::I64, 8);
            let p_next = b.ptr_add(Flags::NONE, p, eight);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c0 = b.icmp(IntCond::Ule, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c0, addr, c1);
            let is_none = b.icmp(IntCond::Eq, tag, z0);
            b.br(Flags::NONE, is_none, (exit, &[acc]), (chk1, &[]));

            b.begin(chk1);
            let not_one = b.icmp(IntCond::Ne, tag, c1);
            b.br(Flags::NONE, not_one, (trap_blk, &[]), (body2, &[]));

            b.begin(trap_blk);
            b.trap(1);

            b.begin(body2);
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, c1);
            b.jump((hdr, &[p_next, acc_next]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);

            let input = must_ok_msg(b.finish_checked(), "valid nullable raw ptr input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(
                count_op(v, Op::Br),
                2,
                "nullable ptr MUST keep `tag == 0` exit branch:\n{}",
                print(v)
            );
            assert_eq!(
                count_op(v, Op::Trap),
                0,
                "impossible `tag != 1 -> trap` arm should still fold via two-valued select:\n{}",
                print(v)
            );

            for (offset, n_val, expected) in [
                (0i128, 4u128, 0u128),      // null entry exits immediately with 0
                (0x1000, 0, 0),             // empty range exits at header
                (0x1000, 4, 4),             // normal non-null slice counts all 4
                (-8, 4, 1),                 // wraps through 0 on iteration 2 -> exits with 1
            ] {
                let args = [Val::Ptr { slot: Val::NO_SLOT, offset }, Val::Int(n_val)];
                let before = must_ok_msg(run_in(input.view(), &args, FUEL, alloc), "eval input");
                let after = must_ok_msg(run_in(v, &args, FUEL, alloc), "eval output");
                assert_eq!(before, after, "semantics diverged for offset={offset}, n={n_val}");
                assert!(
                    matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(expected)]),
                    "unexpected result for offset={offset}, n={n_val}: {after:?}"
                );
            }
        }

        // Control 2: negative `end` offset with non-INBOUNDS `p_next` MUST NOT assume non-null.
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let mut ptr_param = Param::of(Ty::PTR);
            ptr_param.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
            let sig = b.sig(Conv::C, Variadic::No, &[ptr_param], &[Param::of(Ty::I64)]);
            b.set_signature(sig);

            let [entry, hdr, body, chk1, trap_blk, body2, exit] =
                [(); 7].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let x0 = b.param(Ty::PTR);
            let neg8 = b.iconst(Ty::I64, u128::from(u64::from_ne_bytes((-8i64).to_ne_bytes())));
            let end = b.ptr_add(Flags::INBOUNDS, x0, neg8);
            let zero = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[x0, zero]));

            b.begin(hdr);
            let p = b.param(Ty::PTR);
            let acc = b.param(Ty::I64);
            let has_next = b.icmp(IntCond::Ne, p, end);
            b.br(Flags::NONE, has_next, (body, &[]), (exit, &[acc]));

            b.begin(body);
            let eight = b.iconst(Ty::I64, 8);
            let p_next = b.ptr_add(Flags::NONE, p, eight);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c0 = b.icmp(IntCond::Ule, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c0, addr, c1);
            let is_none = b.icmp(IntCond::Eq, tag, z0);
            b.br(Flags::NONE, is_none, (exit, &[acc]), (chk1, &[]));

            b.begin(chk1);
            let not_one = b.icmp(IntCond::Ne, tag, c1);
            b.br(Flags::NONE, not_one, (trap_blk, &[]), (body2, &[]));

            b.begin(trap_blk);
            b.trap(1);

            b.begin(body2);
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, c1);
            b.jump((hdr, &[p_next, acc_next]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);

            let input = must_ok_msg(b.finish_checked(), "valid negative-end control input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(
                count_op(v, Op::Br),
                2,
                "negative end offset with flagless ptr_add MUST keep `tag == 0` branch:\n{}",
                print(v)
            );
            assert_eq!(count_op(v, Op::Trap), 0, "trap still folds via two-valued select:\n{}", print(v));
        }
    }

    /// Exact `Option<u64>` merge diamond inside a loop (mirroring `decode_exec_leaf_single` +
    /// `RevBitSlack8::reload_window_slack8`):
    /// - `p_some -> merge(1, win, next_cur, rem_bits)`
    /// - `p_none -> merge(0, 0, cur, bits)`
    /// - `merge(tag, win, m_cur, m_bits)`: `is_some = icmp eq tag, 1; br is_some, body, loop_exit(acc, m_bits)`
    /// - `body` uses `win, m_cur, m_bits` directly and exits to `loop_exit` or loops to `header`
    /// - `loop_exit` (multi-predecessor post-dominator of `merge`) uses `m_cur` directly via SSA dominance.
    /// Verifies `merge` and its tag branch are completely eliminated, `p_some` merges into `body`,
    /// `verify` passes, and `run_in` matches bit-for-bit across immediate-None, full-Some, and
    /// mid-loop-None trajectories.
    #[test]
    fn threads_option_merge_diamond_with_post_merge_exit_uses() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let [entry, header, chk_bits, p_some, p_none, merge, body, loop_exit] =
            [(); 8].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let init_cur = b.param(Ty::I64);
        let limit = b.param(Ty::I64);
        let init_bits = b.param(Ty::I64);
        let rem0 = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let c3 = b.iconst(Ty::I64, 3);
        let c7 = b.iconst(Ty::I64, 7);
        let c10 = b.iconst(Ty::I64, 10);
        let c64 = b.iconst(Ty::I64, 64);
        b.jump((header, &[init_cur, init_bits, zero, rem0]));

        b.begin(header);
        let cur = b.param(Ty::I64);
        let bits = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let rem = b.param(Ty::I64);
        let low = b.icmp(IntCond::Ult, cur, limit);
        b.br(Flags::NONE, low, (p_none, &[]), (chk_bits, &[]));

        b.begin(chk_bits);
        let bad_bits = b.icmp(IntCond::Uge, bits, c64);
        b.br(Flags::NONE, bad_bits, (p_none, &[]), (p_some, &[]));

        b.begin(p_some);
        let adv = b.binary(Op::Lshr, Flags::NONE, bits, c3);
        let next_cur = b.binary(Op::Sub, Flags::NONE, cur, adv);
        let rem_bits = b.binary(Op::And, Flags::NONE, bits, c7);
        let win = b.binary(Op::Add, Flags::NONE, next_cur, rem_bits);
        b.jump((merge, &[one, win, next_cur, rem_bits]));

        b.begin(p_none);
        b.jump((merge, &[zero, zero, cur, bits]));

        b.begin(merge);
        let tag = b.param(Ty::I64);
        let m_win = b.param(Ty::I64);
        let m_cur = b.param(Ty::I64);
        let m_bits = b.param(Ty::I64);
        let is_some = b.icmp(IntCond::Eq, tag, one);
        b.br(Flags::NONE, is_some, (body, &[]), (loop_exit, &[acc, m_bits]));

        b.begin(body);
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, m_win);
        let bits_after = b.binary(Op::Add, Flags::NONE, m_bits, c10);
        let rem_next = b.binary(Op::Sub, Flags::NONE, rem, one);
        let done = b.icmp(IntCond::Eq, rem_next, zero);
        b.br(
            Flags::NONE,
            done,
            (loop_exit, &[acc_next, bits_after]),
            (header, &[m_cur, bits_after, acc_next, rem_next]),
        );

        b.begin(loop_exit);
        let out_acc = b.param(Ty::I64);
        let out_bits = b.param(Ty::I64);
        // Uses `m_cur` directly via SSA dominance from `merge` across BOTH `merge -> loop_exit`
        // and `body -> loop_exit`.
        b.ret(&[out_acc, m_cur, out_bits]);

        let input = must_ok_msg(b.finish_checked(), "valid option merge diamond input");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
        must_ok_msg(verify(out.view()), "output verifies");

        let v = out.view();
        assert_eq!(
            count_op(v, Op::Br),
            3,
            "Option tag branch in merge block must be completely threaded away:\n{}",
            print(v)
        );
        assert_eq!(
            v.blocks(),
            5,
            "expected 5 blocks (entry, header, chk_bits, p_some+body, loop_exit):\n{}",
            print(v)
        );

        for (args, expected) in [
            ([5u128, 10, 0, 4], [0u128, 5, 0]),
            ([100, 10, 64, 4], [0, 100, 64]),
            ([100, 10, 8, 3], [300, 97, 14]),
            ([11, 10, 16, 5], [9, 9, 10]),
        ] {
            let vals = args.map(Val::Int);
            let before = must_ok_msg(run_in(input.view(), &vals, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &vals, FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for {args:?}");
            assert!(
                matches!(after, Outcome::Returned(ref got) if got[..] == expected.map(Val::Int)),
                "unexpected result for {args:?}: {after:?}"
            );
        }
    }

    /// Tests a merge diamond whose `state` param is used in blocks strictly dominated by a
    /// post-merge block reachable from BOTH `arm_a` and `arm_b`, while `merge` also passes a
    /// local `iconst 0` as an edge argument to `arm_b`.
    #[test]
    fn threads_merge_with_shared_post_merge_and_hoisted_const() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let [entry, p_some, p_none, merge, arm_a, arm_b, post_merge, sub_a, sub_b] =
            [(); 9].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let cond = b.param(Ty::I64);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let c = b.icmp(IntCond::Ne, cond, z);
        b.br(Flags::NONE, c, (p_some, &[]), (p_none, &[]));

        b.begin(p_some);
        let one = b.iconst(Ty::I64, 1);
        let sx = b.binary(Op::Add, Flags::NONE, x, one);
        b.jump((merge, &[one, x, sx]));

        b.begin(p_none);
        let z0 = b.iconst(Ty::I64, 0);
        let sy = b.binary(Op::Add, Flags::NONE, y, y);
        b.jump((merge, &[z0, z0, sy]));

        b.begin(merge);
        let tag = b.param(Ty::I64);
        let pay = b.param(Ty::I64);
        let state = b.param(Ty::I64);
        let m_zero = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, tag, m_zero);
        b.br(Flags::NONE, is_zero, (arm_b, &[m_zero]), (arm_a, &[]));

        b.begin(arm_a);
        let ten = b.iconst(Ty::I64, 10);
        let va = b.binary(Op::Add, Flags::NONE, pay, ten);
        b.jump((post_merge, &[va]));

        b.begin(arm_b);
        let b0 = b.param(Ty::I64);
        let twenty = b.iconst(Ty::I64, 20);
        let vb = b.binary(Op::Add, Flags::NONE, b0, twenty);
        b.jump((post_merge, &[vb]));

        b.begin(post_merge);
        let pv = b.param(Ty::I64);
        let nz = b.icmp(IntCond::Ne, pv, z);
        b.br(Flags::NONE, nz, (sub_a, &[]), (sub_b, &[]));

        b.begin(sub_a);
        let ra = b.binary(Op::Add, Flags::NONE, pv, state);
        b.ret(&[ra]);

        b.begin(sub_b);
        b.ret(&[state]);

        let input = must_ok_msg(b.finish_checked(), "valid shared post-merge input");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
        must_ok_msg(verify(out.view()), "output verifies");

        let v = out.view();
        assert_eq!(
            count_op(v, Op::Br),
            2,
            "merge branch must be threaded away leaving entry and post_merge branches:\n{}",
            print(v)
        );

        for (args, expected) in [([1u128, 5, 7], 21u128), ([0, 5, 7], 34)] {
            let vals = args.map(Val::Int);
            let before = must_ok_msg(run_in(input.view(), &vals, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &vals, FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for {args:?}");
            assert!(
                matches!(after, Outcome::Returned(ref got) if got[..] == [Val::Int(expected)]),
                "unexpected result for {args:?}: {after:?}"
            );
        }
    }

    /// Partial threading with a live `merge` block (`p_some` and `p_none` thread while `p_dyn`
    /// remains on `merge`) and a shared `post_merge` block using `merge`'s `state` param directly.
    #[test]
    fn partial_threading_with_post_merge_preserves_semantics() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let [entry, p_some, p_none, p_dyn, merge, arm_a, arm_b, post_merge] =
            [(); 8].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let sel = b.param(Ty::I64);
        let dyn_tag = b.param(Ty::I64);
        let x = b.param(Ty::I64);
        b.switch(sel, (p_dyn, &[]), &[(0, (p_none, &[])), (1, (p_some, &[]))]);

        b.begin(p_some);
        let c1 = b.iconst(Ty::I64, 1);
        let s1 = b.binary(Op::Add, Flags::NONE, x, c1);
        b.jump((merge, &[c1, s1]));

        b.begin(p_none);
        let c0 = b.iconst(Ty::I64, 0);
        let c2 = b.iconst(Ty::I64, 2);
        let s0 = b.binary(Op::Add, Flags::NONE, x, c2);
        b.jump((merge, &[c0, s0]));

        b.begin(p_dyn);
        let c3 = b.iconst(Ty::I64, 3);
        let sd = b.binary(Op::Add, Flags::NONE, x, c3);
        b.jump((merge, &[dyn_tag, sd]));

        b.begin(merge);
        let tag = b.param(Ty::I64);
        let state = b.param(Ty::I64);
        let z0 = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, tag, z0);
        b.br(Flags::NONE, is_zero, (arm_b, &[]), (arm_a, &[]));

        b.begin(arm_a);
        let c10 = b.iconst(Ty::I64, 10);
        b.jump((post_merge, &[c10]));

        b.begin(arm_b);
        let c20 = b.iconst(Ty::I64, 20);
        b.jump((post_merge, &[c20]));

        b.begin(post_merge);
        let base = b.param(Ty::I64);
        let res = b.binary(Op::Add, Flags::NONE, base, state);
        b.ret(&[res]);

        let input = must_ok_msg(b.finish_checked(), "valid partial threading input");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
        must_ok_msg(verify(out.view()), "output verifies");

        let v = out.view();
        for (args, expected) in [
            ([1u128, 0, 100], 111u128),
            ([0, 0, 100], 122),
            ([2, 0, 100], 123),
            ([2, 1, 100], 113),
        ] {
            let vals = args.map(Val::Int);
            let before = must_ok_msg(run_in(input.view(), &vals, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &vals, FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for {args:?}");
            assert!(
                matches!(after, Outcome::Returned(ref got) if got[..] == [Val::Int(expected)]),
                "unexpected result for {args:?}: {after:?}"
            );
        }
    }

    /// Loop-header bypass control: `entry -> merge(dyn_tag, 0, 0)` stays unthreaded while the
    /// backedge `back -> merge(1, i_next, acc_next)` threads straight to `body`. Even though
    /// `merge` STILL dominates `body` in `G'`, `body` MUST receive promoted parameters for `i`
    /// and `acc` so iterations `>= 2` read the updated backedge values instead of `0`.
    #[test]
    fn loop_header_self_bypass_threads_soundly() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let [entry, merge, body, back, exit] = [(); 5].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let start_tag = b.param(Ty::I64);
        let n = b.param(Ty::I64);
        let z0 = b.iconst(Ty::I64, 0);
        b.jump((merge, &[start_tag, z0, z0]));

        b.begin(merge);
        let tag = b.param(Ty::I64);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let go = b.icmp(IntCond::Ne, tag, z);
        b.br(Flags::NONE, go, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let c1 = b.iconst(Ty::I64, 1);
        let i_next = b.binary(Op::Add, Flags::NONE, i, c1);
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, i_next);
        let done = b.icmp(IntCond::Uge, i_next, n);
        b.br(Flags::NONE, done, (exit, &[acc_next]), (back, &[i_next, acc_next]));

        b.begin(back);
        let bi = b.param(Ty::I64);
        let bacc = b.param(Ty::I64);
        let one = b.iconst(Ty::I64, 1);
        b.jump((merge, &[one, bi, bacc]));

        b.begin(exit);
        let out_acc = b.param(Ty::I64);
        b.ret(&[out_acc]);

        let input = must_ok_msg(b.finish_checked(), "valid loop header bypass input");
        let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
        must_ok_msg(verify(out.view()), "output verifies");

        let v = out.view();
        for (args, expected) in [([0u128, 5], 0u128), ([1, 1], 1), ([1, 5], 15)] {
            let vals = args.map(Val::Int);
            let before = must_ok_msg(run_in(input.view(), &vals, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(v, &vals, FUEL, alloc), "eval output");
            assert_eq!(before, after, "semantics diverged for {args:?}");
            assert!(
                matches!(after, Outcome::Returned(ref got) if got[..] == [Val::Int(expected)]),
                "unexpected result for {args:?}: {after:?}"
            );
        }
    }

    /// Bottom-tested (rotated) `slice::IterMut` / `slice::fill` loop on `&mut [u16]`:
    /// entry guard `p0 < end`, header `hdr(p)` containing `p_next = PtrAdd(p, 2)` and
    /// `Switch(Select(Ule(PtrAddr(p), 0), addr, 1), trap, [0=>exit, 1=>body])`, and latch `body`
    /// testing `p_next < end -> hdr(p_next) else exit`. Verifies:
    /// 1. Direct rotated loop with both `Flags::INBOUNDS` and `Flags::NONE` eliminates `Switch`,
    ///    `Trap`, `Select`, and `PtrAddr`.
    /// 2. Sub-slice rotated loop with a dedicated preheader and `Op::Sub` of two `Shl` offsets
    ///    eliminates `Switch`, `Trap`, `Select`, `PtrAddr` and preserves exact fill semantics.
    /// 3. Soundness control: without an entry guard, non-null propagation refuses to fold `p`,
    ///    preserving the null check (`PtrAddr == 1`, `Br == 2`) while lowering `Switch -> Br`.
    #[test]
    fn folds_rotated_slice_iter_nonnull_switch_niche_tag() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Direct rotated `slice::fill` loop on `&mut [u16]` (step = 2).
        for step_flags in [Flags::INBOUNDS, Flags::NONE] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let mut ptr_param = Param::of(Ty::PTR);
            ptr_param.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[ptr_param, Param::of(Ty::I64), Param::of(Ty::I16)],
                &[],
            );
            b.set_signature(sig);

            let [entry, hdr, trap_blk, body, exit] = [(); 5].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let p0 = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let fill_val = b.param(Ty::I16);
            let sh1 = b.iconst(Ty::I64, 1);
            let byte_len = b.binary(Op::Shl, Flags::NONE, len, sh1);
            let end = b.ptr_add(Flags::INBOUNDS, p0, byte_len);
            let has_any = b.icmp(IntCond::Ult, p0, end);
            b.br(Flags::NONE, has_any, (hdr, &[p0]), (exit, &[]));

            b.begin(hdr);
            let p = b.param(Ty::PTR);
            let two = b.iconst(Ty::I64, 2);
            let p_next = b.ptr_add(step_flags, p, two);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c0 = b.icmp(IntCond::Ule, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c0, addr, c1);
            b.switch(tag, (trap_blk, &[]), &[(0, (exit, &[])), (1, (body, &[]))]);

            b.begin(trap_blk);
            b.trap(1);

            b.begin(body);
            b.store(Flags::NONE, fill_val, p, 0, MemAttrs::aligned(1));
            let cont = b.icmp(IntCond::Ult, p_next, end);
            b.br(Flags::NONE, cont, (hdr, &[p_next]), (exit, &[]));

            b.begin(exit);
            b.ret(&[]);

            let input = must_ok_msg(b.finish_checked(), "valid rotated slice fill input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(count_op(v, Op::Switch), 0, "expected 0 switches ({step_flags:?}):\n{}", print(v));
            assert_eq!(count_op(v, Op::Trap), 0, "expected 0 traps ({step_flags:?}):\n{}", print(v));
            assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects ({step_flags:?}):\n{}", print(v));
            assert_eq!(count_op(v, Op::PtrAddr), 0, "expected 0 ptr_addrs ({step_flags:?}):\n{}", print(v));
            assert_eq!(count_op(v, Op::Br), 2, "expected entry + latch branches ({step_flags:?}):\n{}", print(v));
            assert_eq!(v.blocks(), 3, "expected 3 blocks (entry, hdr+body, exit) ({step_flags:?}):\n{}", print(v));
        }

        // 2. Rotated sub-slice fill `&mut buf[start..end]` with a preheader and `Op::Sub` of two
        //    `Shl` byte offsets, evaluated via `run_in` on a real stack slot `[u16; 8]`.
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I16)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);

            let [entry, preheader, hdr, trap_blk, body, exit] =
                [(); 6].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let start_i = b.param(Ty::I64);
            let end_i = b.param(Ty::I64);
            let fill_val = b.param(Ty::I16);
            let data_slot = b.slot(16, 1, SlotKind::Temp);
            let base = b.slot_addr(data_slot);
            let zero16 = b.iconst(Ty::I16, 0);
            for lane in 0..8i32 {
                b.store(Flags::NONE, zero16, base, lane * 2, MemAttrs::aligned(1));
            }
            let sh1 = b.iconst(Ty::I64, 1);
            let start_bytes = b.binary(Op::Shl, Flags::NONE, start_i, sh1);
            let end_bytes = b.binary(Op::Shl, Flags::NONE, end_i, sh1);
            let sub_bytes = b.binary(Op::Sub, Flags::NONE, end_bytes, start_bytes);
            let p0 = b.ptr_add(Flags::INBOUNDS, base, start_bytes);
            let end = b.ptr_add(Flags::INBOUNDS, p0, sub_bytes);
            let has_any = b.icmp(IntCond::Ult, p0, end);
            b.br(Flags::NONE, has_any, (preheader, &[]), (exit, &[]));

            b.begin(preheader);
            b.jump((hdr, &[p0]));

            b.begin(hdr);
            let p = b.param(Ty::PTR);
            let two = b.iconst(Ty::I64, 2);
            let p_next = b.ptr_add(Flags::NONE, p, two);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c0 = b.icmp(IntCond::Ule, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c0, addr, c1);
            b.switch(tag, (trap_blk, &[]), &[(0, (exit, &[])), (1, (body, &[]))]);

            b.begin(trap_blk);
            b.trap(2);

            b.begin(body);
            b.store(Flags::NONE, fill_val, p, 0, MemAttrs::aligned(1));
            let cont = b.icmp(IntCond::Ult, p_next, end);
            b.br(Flags::NONE, cont, (hdr, &[p_next]), (exit, &[]));

            b.begin(exit);
            let mut sum = b.iconst(Ty::I64, 0);
            for lane in 0..8i32 {
                let elem = b.load(Ty::I16, Flags::NONE, base, lane * 2, MemAttrs::aligned(1));
                let ext = b.convert(Op::Zext, Flags::NONE, Ty::I64, elem);
                sum = b.binary(Op::Add, Flags::NONE, sum, ext);
            }
            b.ret(&[sum]);

            let input = must_ok_msg(b.finish_checked(), "valid rotated sub-slice fill input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(count_op(v, Op::Switch), 0, "expected 0 switches:\n{}", print(v));
            assert_eq!(count_op(v, Op::Trap), 0, "expected 0 traps:\n{}", print(v));
            assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects:\n{}", print(v));
            assert_eq!(count_op(v, Op::PtrAddr), 0, "expected 0 ptr_addrs:\n{}", print(v));

            for (start_v, end_v, val) in [(0u128, 0u128, 7u128), (2, 2, 7), (0, 1, 7), (1, 5, 11), (0, 8, 3)] {
                let expected = (end_v - start_v) * val;
                let args = [Val::Int(start_v), Val::Int(end_v), Val::Int(val)];
                // Input uses `PtrAddr` on a stack slot (refused by the abstract evaluator);
                // after folding away the niche `PtrAddr`/`Switch`, the optimized loop runs
                // directly on the slot and must produce the exact filled sum.
                let after = must_ok_msg(run_in(v, &args, FUEL, alloc), "eval output");
                assert!(
                    matches!(after, Outcome::Returned(ref got) if got[..] == [Val::Int(expected)]),
                    "unexpected result for [{start_v}..{end_v}] = {val}: {after:?}"
                );
            }
        }

        // 3. Soundness control: missing entry guard with dynamic `byte_len` and flagless `PtrAdd`
        //    MUST NOT assume `p_next` is non-null (preserves `PtrAddr` null check while lowering
        //    the 2-valued `Switch` to `Op::Br`).
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let mut ptr_param = Param::of(Ty::PTR);
            ptr_param.facts = Facts { bits: ParamFactsRec::NONNULL, ..Facts::default() };
            let sig = b.sig(Conv::C, Variadic::No, &[ptr_param, Param::of(Ty::I64)], &[]);
            b.set_signature(sig);

            let [entry, hdr, trap_blk, body, exit] = [(); 5].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let p0 = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let sh1 = b.iconst(Ty::I64, 1);
            let byte_len = b.binary(Op::Shl, Flags::NONE, len, sh1);
            let end = b.ptr_add(Flags::INBOUNDS, p0, byte_len);
            b.jump((hdr, &[p0]));

            b.begin(hdr);
            let p = b.param(Ty::PTR);
            let two = b.iconst(Ty::I64, 2);
            let p_next = b.ptr_add(Flags::NONE, p, two);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c0 = b.icmp(IntCond::Ule, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c0, addr, c1);
            b.switch(tag, (trap_blk, &[]), &[(0, (exit, &[])), (1, (body, &[]))]);

            b.begin(trap_blk);
            b.trap(1);

            b.begin(body);
            let cont = b.icmp(IntCond::Ne, p_next, end);
            b.br(Flags::NONE, cont, (hdr, &[p_next]), (exit, &[]));

            b.begin(exit);
            b.ret(&[]);

            let input = must_ok_msg(b.finish_checked(), "valid unguarded rotated control input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(count_op(v, Op::Switch), 0, "2-valued switch should still lower to br:\n{}", print(v));
            assert_eq!(count_op(v, Op::Trap), 0, "unreachable trap should be cleaned up:\n{}", print(v));
            assert_eq!(count_op(v, Op::Select), 0, "dead select should be cleaned up:\n{}", print(v));
            assert_eq!(
                count_op(v, Op::PtrAddr),
                1,
                "unguarded rotated loop MUST preserve null check:\n{}",
                print(v)
            );
            assert_eq!(
                count_op(v, Op::Br),
                2,
                "expected null-check branch + latch branch:\n{}",
                print(v)
            );
        }
    }

    /// Lowers 2-valued `Op::Switch` on niche `Op::Select` directly into `Op::Br` (or `Op::Jump`
    /// when both arms share the same target and block arguments) even for a nullable `ptr` with
    /// NO `ParamFactsRec::NONNULL` fact, eliminating `Switch`, `Trap`, and `Select` while
    /// preserving block arguments and exact `p == null` / `p != null` semantics.
    #[test]
    fn lowers_two_valued_niche_select_switch_to_br() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Primary niche form: `Select(Icmp(Ule, PtrAddr(p), 0), addr, 1)` -> `Switch` with
        //    block arguments on `none_blk` and `some_blk`.
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);

            let [entry, trap_blk, none_blk, some_blk] =
                [(); 4].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let p = b.param(Ty::PTR);
            let none_val = b.param(Ty::I64);
            let some_val = b.param(Ty::I64);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c0 = b.icmp(IntCond::Ule, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c0, addr, c1);
            b.switch(
                tag,
                (trap_blk, &[]),
                &[(0, (none_blk, &[none_val])), (1, (some_blk, &[some_val]))],
            );

            b.begin(trap_blk);
            b.trap(1);

            b.begin(none_blk);
            let nv = b.param(Ty::I64);
            b.ret(&[nv]);

            b.begin(some_blk);
            let sv = b.param(Ty::I64);
            let ten = b.iconst(Ty::I64, 10);
            let res = b.binary(Op::Add, Flags::NONE, sv, ten);
            b.ret(&[res]);

            let input = must_ok_msg(b.finish_checked(), "valid nullable niche switch input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(count_op(v, Op::Switch), 0, "expected 0 switches:\n{}", print(v));
            assert_eq!(count_op(v, Op::Trap), 0, "expected 0 traps:\n{}", print(v));
            assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects:\n{}", print(v));
            assert_eq!(count_op(v, Op::Br), 1, "expected 1 lowered branch:\n{}", print(v));

            for (offset, expected) in [(0i128, 7u128), (0x1000, 52u128)] {
                let args = [Val::Ptr { slot: Val::NO_SLOT, offset }, Val::Int(7), Val::Int(42)];
                let before = must_ok_msg(run_in(input.view(), &args, FUEL, alloc), "eval input");
                let after = must_ok_msg(run_in(v, &args, FUEL, alloc), "eval output");
                assert_eq!(before, after, "semantics diverged for offset={offset}");
                assert!(
                    matches!(after, Outcome::Returned(ref got) if got[..] == [Val::Int(expected)]),
                    "unexpected result for offset={offset}: {after:?}"
                );
            }
        }

        // 2. Reversed `Ugt` / false-arm `addr` form with default-arm fallback:
        //    `Select(Icmp(Ugt, PtrAddr(p), 0), 1, addr)` -> `Switch(tag, default=some_blk, [0=>none_blk])`.
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);

            let [entry, none_blk, some_blk] = [(); 3].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let p = b.param(Ty::PTR);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c_nz = b.icmp(IntCond::Ugt, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c_nz, c1, addr);
            b.switch(tag, (some_blk, &[]), &[(0, (none_blk, &[]))]);

            b.begin(none_blk);
            let r0 = b.iconst(Ty::I64, 100);
            b.ret(&[r0]);

            b.begin(some_blk);
            let r1 = b.iconst(Ty::I64, 200);
            b.ret(&[r1]);

            let input = must_ok_msg(b.finish_checked(), "valid reversed niche switch input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(count_op(v, Op::Switch), 0, "expected 0 switches:\n{}", print(v));
            assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects:\n{}", print(v));
            assert_eq!(count_op(v, Op::Br), 1, "expected 1 branch:\n{}", print(v));

            for (offset, expected) in [(0i128, 100u128), (0x2000, 200u128)] {
                let args = [Val::Ptr { slot: Val::NO_SLOT, offset }];
                let before = must_ok_msg(run_in(input.view(), &args, FUEL, alloc), "eval input");
                let after = must_ok_msg(run_in(v, &args, FUEL, alloc), "eval output");
                assert_eq!(before, after, "semantics diverged for offset={offset}");
                assert!(
                    matches!(after, Outcome::Returned(ref got) if got[..] == [Val::Int(expected)]),
                    "unexpected result for offset={offset}: {after:?}"
                );
            }
        }

        // 3. Same-target collapse: both resolved cases match `(join, &[x])`, so `Op::Switch`
        //    lowers straight to `Op::Jump` and coalesces into a single block.
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);

            let [entry, trap_blk, join] = [(); 3].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let p = b.param(Ty::PTR);
            let x = b.param(Ty::I64);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
            let z0 = b.iconst(Ty::I64, 0);
            let c0 = b.icmp(IntCond::Ule, addr, z0);
            let c1 = b.iconst(Ty::I64, 1);
            let tag = b.select(Flags::NONE, c0, addr, c1);
            b.switch(tag, (trap_blk, &[]), &[(0, (join, &[x])), (1, (join, &[x]))]);

            b.begin(trap_blk);
            b.trap(1);

            b.begin(join);
            let out_x = b.param(Ty::I64);
            b.ret(&[out_x]);

            let input = must_ok_msg(b.finish_checked(), "valid same-target niche switch input");
            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps");
            must_ok_msg(verify(out.view()), "output verifies");

            let v = out.view();
            assert_eq!(count_op(v, Op::Switch), 0, "expected 0 switches:\n{}", print(v));
            assert_eq!(count_op(v, Op::Trap), 0, "expected 0 traps:\n{}", print(v));
            assert_eq!(count_op(v, Op::Select), 0, "expected 0 selects:\n{}", print(v));
            assert_eq!(count_op(v, Op::Br), 0, "expected 0 branches:\n{}", print(v));
            assert_eq!(count_op(v, Op::PtrAddr), 0, "expected 0 ptr_addrs:\n{}", print(v));
            assert_eq!(v.blocks(), 1, "expected single coalesced block:\n{}", print(v));

            for offset in [0i128, 0x1000] {
                let args = [Val::Ptr { slot: Val::NO_SLOT, offset }, Val::Int(99)];
                let before = must_ok_msg(run_in(input.view(), &args, FUEL, alloc), "eval input");
                let after = must_ok_msg(run_in(v, &args, FUEL, alloc), "eval output");
                assert_eq!(before, after, "semantics diverged for offset={offset}");
                assert!(
                    matches!(after, Outcome::Returned(ref got) if got[..] == [Val::Int(99)]),
                    "unexpected result for offset={offset}: {after:?}"
                );
            }
        }
    }

    #[test]
    fn mega_function_5000_blocks_chain_and_tree_hit_bound_cleanly() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. 5,000-block single-predecessor jump chain (> MAX_THREAD_BLOCKS = 4096):
        //    hits the mega-function bound and collapses cleanly to 1 block via `coalesce_cfg`.
        {
            const CHAIN_BLOCKS: usize = 5000;
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);

            let wave_allocator = blaze_own::Erased::new(alloc);
            let wave_alloc = wave_allocator.handle();
            let mut blks = crate::simplify::scratch_vec(CHAIN_BLOCKS, wave_alloc);
            for _ in 0..CHAIN_BLOCKS {
                with alloc = wave_alloc { blks.push(b.create_block(BlockKind::Normal)) };
            }

            for i in 0..CHAIN_BLOCKS {
                b.begin(blks[i]);
                let x = b.param(Ty::I64);
                if i + 1 < CHAIN_BLOCKS {
                    b.jump((blks[i + 1], &[x]));
                } else {
                    b.ret(&[x]);
                }
            }

            let input = must_ok_msg(b.finish_checked(), "valid 5,000-block chain");
            assert_eq!(input.view().blocks(), CHAIN_BLOCKS);

            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps on 5,000-block chain");
            must_ok_msg(verify(out.view()), "coalesced chain verifies");
            assert_eq!(out.view().blocks(), 1, "5,000-block chain must coalesce to 1 block");

            let args = [Val::Int(12345)];
            let after = must_ok_msg(run_in(out.view(), &args, FUEL, alloc), "eval coalesced chain");
            assert!(
                matches!(after, Outcome::Returned(ref got) if got[..] == [Val::Int(12345)]),
                "unexpected chain return: {after:?}"
            );
        }

        // 2. 5,001-block balanced binary decision tree (2,500 internal `br` blocks + 2,501 leaf
        //    `ret` blocks, > MAX_THREAD_BLOCKS = 4096): hits the mega-function bound cleanly
        //    without hanging and preserves exact semantics.
        {
            const INTERNAL_NODES: usize = 2500;
            const TOTAL_NODES: usize = INTERNAL_NODES * 2 + 1;
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);

            let wave_allocator = blaze_own::Erased::new(alloc);
            let wave_alloc = wave_allocator.handle();
            let mut blks = crate::simplify::scratch_vec(TOTAL_NODES, wave_alloc);
            for _ in 0..TOTAL_NODES {
                with alloc = wave_alloc { blks.push(b.create_block(BlockKind::Normal)) };
            }

            let mut x_root = None;
            for i in 0..TOTAL_NODES {
                b.begin(blks[i]);
                let x = if i == 0 {
                    let p = b.param(Ty::I64);
                    x_root = Some(p);
                    p
                } else {
                    let Some(root) = x_root else {
                        panic!("entry param created first");
                    };
                    root
                };
                if i < INTERNAL_NODES {
                    let left = blks[2 * i + 1];
                    let right = blks[2 * i + 2];
                    let shift = must_ok_msg(u32::try_from(i % 63), "mod 63 fits u32");
                    let bit = u128::from(1u64 << shift);
                    let mask_c = b.iconst(Ty::I64, bit);
                    let masked = b.binary(Op::And, Flags::NONE, x, mask_c);
                    let zero = b.iconst(Ty::I64, 0);
                    let cond = b.icmp(IntCond::Ne, masked, zero);
                    b.br(Flags::NONE, cond, (left, &[]), (right, &[]));
                } else {
                    let val = b.iconst(Ty::I64, must_ok_msg(u128::try_from(i), "i fits u128"));
                    b.ret(&[val]);
                }
            }

            let input = must_ok_msg(b.finish_checked(), "valid 5,001-block decision tree");
            assert_eq!(input.view().blocks(), TOTAL_NODES);

            let out = must_ok_msg(thread_jumps(input.view(), alloc), "thread_jumps on 5,001-block tree");
            must_ok_msg(verify(out.view()), "mega-tree output verifies");
            assert_eq!(out.view().blocks(), TOTAL_NODES);

            for sample in [0u128, 1, 0x5555_5555, 0x1234_5678_9abc_def0] {
                let args = [Val::Int(sample)];
                let before = must_ok_msg(run_in(input.view(), &args, FUEL, alloc), "eval input tree");
                let after = must_ok_msg(run_in(out.view(), &args, FUEL, alloc), "eval output tree");
                assert_eq!(before, after, "tree semantics diverged for sample={sample:#x}");
            }
        }
    }

    const PROMO_STAGES: usize = 20;
    const ZERO_PROMO_STAGES: usize = 20;

    #[test]
    fn threads_large_cfg_with_cross_block_uses_and_deferred_promotions() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        let wave_allocator_fwds = blaze_own::Erased::new(alloc);
        let wave_alloc_fwds = wave_allocator_fwds.handle();
        let mut fwds = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_fwds { blaze_own::cap::Vec::with_capacity(PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_fwds { v.free() },
        );
        let wave_allocator_checks = blaze_own::Erased::new(alloc);
        let wave_alloc_checks = wave_allocator_checks.handle();
        let mut checks = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_checks { blaze_own::cap::Vec::with_capacity(PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_checks { v.free() },
        );
        let wave_allocator_somes = blaze_own::Erased::new(alloc);
        let wave_alloc_somes = wave_allocator_somes.handle();
        let mut somes = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_somes { blaze_own::cap::Vec::with_capacity(PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_somes { v.free() },
        );
        let wave_allocator_nones = blaze_own::Erased::new(alloc);
        let wave_alloc_nones = wave_allocator_nones.handle();
        let mut nones = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_nones { blaze_own::cap::Vec::with_capacity(PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_nones { v.free() },
        );
        let wave_allocator_merges = blaze_own::Erased::new(alloc);
        let wave_alloc_merges = wave_allocator_merges.handle();
        let mut merges = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_merges { blaze_own::cap::Vec::with_capacity(PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_merges { v.free() },
        );
        let wave_allocator_traps = blaze_own::Erased::new(alloc);
        let wave_alloc_traps = wave_allocator_traps.handle();
        let mut traps = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_traps { blaze_own::cap::Vec::with_capacity(PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_traps { v.free() },
        );
        let wave_allocator_bodies = blaze_own::Erased::new(alloc);
        let wave_alloc_bodies = wave_allocator_bodies.handle();
        let mut bodies = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_bodies { blaze_own::cap::Vec::with_capacity(PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_bodies { v.free() },
        );
        for _ in 0..PROMO_STAGES {
            with alloc = wave_alloc_fwds { fwds.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_checks { checks.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_somes { somes.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_nones { nones.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_merges { merges.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_traps { traps.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_bodies { bodies.push(b.create_block(BlockKind::Normal)) };
        }

        let wave_allocator_z_checks = blaze_own::Erased::new(alloc);
        let wave_alloc_z_checks = wave_allocator_z_checks.handle();
        let mut z_checks = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_z_checks { blaze_own::cap::Vec::with_capacity(ZERO_PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_z_checks { v.free() },
        );
        let wave_allocator_z_somes = blaze_own::Erased::new(alloc);
        let wave_alloc_z_somes = wave_allocator_z_somes.handle();
        let mut z_somes = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_z_somes { blaze_own::cap::Vec::with_capacity(ZERO_PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_z_somes { v.free() },
        );
        let wave_allocator_z_nones = blaze_own::Erased::new(alloc);
        let wave_alloc_z_nones = wave_allocator_z_nones.handle();
        let mut z_nones = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_z_nones { blaze_own::cap::Vec::with_capacity(ZERO_PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_z_nones { v.free() },
        );
        let wave_allocator_z_merges = blaze_own::Erased::new(alloc);
        let wave_alloc_z_merges = wave_allocator_z_merges.handle();
        let mut z_merges = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_z_merges { blaze_own::cap::Vec::with_capacity(ZERO_PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_z_merges { v.free() },
        );
        let wave_allocator_z_traps = blaze_own::Erased::new(alloc);
        let wave_alloc_z_traps = wave_allocator_z_traps.handle();
        let mut z_traps = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_z_traps { blaze_own::cap::Vec::with_capacity(ZERO_PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_z_traps { v.free() },
        );
        let wave_allocator_z_bodies = blaze_own::Erased::new(alloc);
        let wave_alloc_z_bodies = wave_allocator_z_bodies.handle();
        let mut z_bodies = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_z_bodies { blaze_own::cap::Vec::with_capacity(ZERO_PROMO_STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_z_bodies { v.free() },
        );
        for _ in 0..ZERO_PROMO_STAGES {
            with alloc = wave_alloc_z_checks { z_checks.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_z_somes { z_somes.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_z_nones { z_nones.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_z_merges { z_merges.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_z_traps { z_traps.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_z_bodies { z_bodies.push(b.create_block(BlockKind::Normal)) };
        }

        b.begin(entry);
        let x = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((fwds[0], &[]));

        let mut acc = zero;
        for i in 0..PROMO_STAGES {
            b.begin(fwds[i]);
            let bumped = b.binary(Op::Add, Flags::NONE, acc, one);
            b.jump((checks[i], &[]));

            b.begin(checks[i]);
            let sh = b.iconst(Ty::I64, u128::try_from(i).unwrap_or(0));
            let shifted = b.binary(Op::Lshr, Flags::NONE, x, sh);
            let bit = b.binary(Op::And, Flags::NONE, shifted, one);
            let cond = b.icmp(IntCond::Ne, bit, zero);
            b.br(Flags::NONE, cond, (somes[i], &[]), (nones[i], &[]));

            b.begin(somes[i]);
            b.jump((merges[i], &[one, bumped]));

            b.begin(nones[i]);
            b.jump((merges[i], &[zero, zero]));

            b.begin(merges[i]);
            let tag = b.param(Ty::I64);
            let payload = b.param(Ty::I64);
            b.switch(tag, (traps[i], &[]), &[(0, (exit, &[bumped])), (1, (bodies[i], &[]))]);

            b.begin(traps[i]);
            b.trap(1);

            b.begin(bodies[i]);
            acc = b.binary(Op::Add, Flags::NONE, payload, one);
            if i + 1 < PROMO_STAGES {
                b.jump((fwds[i + 1], &[]));
            } else {
                b.jump((z_checks[0], &[]));
            }
        }

        for j in 0..ZERO_PROMO_STAGES {
            b.begin(z_checks[j]);
            let sh = b.iconst(Ty::I64, u128::try_from(PROMO_STAGES + j).unwrap_or(0));
            let shifted = b.binary(Op::Lshr, Flags::NONE, x, sh);
            let bit = b.binary(Op::And, Flags::NONE, shifted, one);
            let cond = b.icmp(IntCond::Ne, bit, zero);
            b.br(Flags::NONE, cond, (z_somes[j], &[]), (z_nones[j], &[]));

            b.begin(z_somes[j]);
            b.jump((z_merges[j], &[one]));

            b.begin(z_nones[j]);
            b.jump((z_merges[j], &[zero]));

            b.begin(z_merges[j]);
            let tag = b.param(Ty::I64);
            b.switch(tag, (z_traps[j], &[]), &[(0, (exit, &[acc])), (1, (z_bodies[j], &[]))]);

            b.begin(z_traps[j]);
            b.trap(2);

            b.begin(z_bodies[j]);
            acc = b.binary(Op::Add, Flags::NONE, acc, one);
            if j + 1 < ZERO_PROMO_STAGES {
                b.jump((z_checks[j + 1], &[]));
            } else {
                b.jump((exit, &[acc]));
            }
        }

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        let Ok(input) = b.finish_checked() else {
            panic!("valid mixed promotion/zero-promotion CFG");
        };
        let Ok(out) = thread_jumps(input.view(), alloc) else {
            panic!("thread_jumps failed on mixed large CFG");
        };
        if let Err(err) = verify(out.view()) {
            panic!("threaded large CFG failed verify: {err}");
        }
        assert_eq!(
            count_op(out.view(), Op::Switch),
            0,
            "all discriminant switches must thread cleanly:\n{}",
            print(out.view())
        );

        for sample in [0u128, 1, 0x3f, 0x000f_ffff, 0x00ff_ffff_ffff] {
            let args = [Val::Int(sample)];
            let Ok(before) = run_in(input.view(), &args, FUEL, alloc) else {
                panic!("eval input failed for sample={sample:#x}");
            };
            let Ok(after) = run_in(out.view(), &args, FUEL, alloc) else {
                panic!("eval output failed for sample={sample:#x}");
            };
            assert_eq!(before, after, "semantics diverged for sample={sample:#x}");
        }
    }
}
