//! Dominating Bounds-Check Elimination & Branch-Condition Propagation (`bce`).
//!
//! Tracks relational and boolean facts implied by dominating `Op::Br` edges (such as `i < n` on a
//! loop header's body edge) down the dominator tree and folds any logically implied `Op::Icmp` to
//! `true` or `false`:
//!
//! - `Ult(i, n)` known true => `Ult(i, n) -> true`, `Ule(i, n) -> true`, `Ne(i, n) -> true`,
//!   `Uge(i, n) -> false`, `Ugt(i, n) -> false`, `Eq(i, n) -> false`!
//! - Also handles symmetric operand swaps (`Ugt(n, i)` == `Ult(i, n)`).
//!
//! Deleting per-iteration slice bounds checks (`if i >= len { trap(); }`) collapses safe Rust
//! indexing loops back into single-block loops — immediately unlocking **4x-unrolled 128-bit SIMD
//! auto-vectorization**!
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only.

use core::alloc::Allocator;

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, BrandedAlloc, LinearGuard};

use super::{
    scratch_filled, scratch_vec,
    decode::{BoolMode, const_int, disjoint_or_const},
    SimplifyError,
    dce::{NONE, coalesce_cfg, copy_remapped_checked, dead, each, Item},
    value_info::{
        ValFact, ValueInfo, constant_refinement, eval_icmp_facts, eval_overflow_flag,
        scalar_int_width, width_mask,
    },
    at_u16, at_u32, to_idx, to_u32,
};
use crate::{
    GuardedVec, Block, BlockKind, Flags, Func, IntCond, Op, Ty, View,
    arith::{compare, mask},
    cfg::CfgAnalysis,
    verify,
};

enum BceOp {
    Sub, Add, Lshr, Udiv, And, Zext, Urem, Iconst, IconstWide, Select, Param, Umin, UsubSat, Or, Icmp,
    Other,
}

fn bce_op(op: Op) -> BceOp {
    match op {
        Op::Sub => BceOp::Sub,
        Op::Add => BceOp::Add,
        Op::Lshr => BceOp::Lshr,
        Op::Udiv => BceOp::Udiv,
        Op::And => BceOp::And,
        Op::Zext => BceOp::Zext,
        Op::Urem => BceOp::Urem,
        Op::Iconst => BceOp::Iconst,
        Op::IconstWide => BceOp::IconstWide,
        Op::Select => BceOp::Select,
        Op::Param => BceOp::Param,
        Op::Umin => BceOp::Umin,
        Op::UsubSat => BceOp::UsubSat,
        Op::Or => BceOp::Or,
        Op::Icmp => BceOp::Icmp,
        Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit | Op::Mul | Op::Neg
        | Op::Sdiv | Op::Srem | Op::Xor | Op::Not | Op::Shl | Op::Ashr | Op::Rotl
        | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::SsubSat
        | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow | Op::SaddOverflow
        | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow
        | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Fcmp | Op::Sext
        | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp
        | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem
        | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign
        | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest
        | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze | Op::Assume | Op::PtrAdd
        | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
        | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead
        | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
        | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence
        | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd
        | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd
        | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad
        | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect
        | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress
        | Op::ReturnAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
        | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
        | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr
        | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery
        | Op::DynAlloca | Op::StackSave | Op::StackRestore => BceOp::Other,
    }
}

/// Telemetry from [`eliminate_redundant_checks`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct BceStats {
    pub checks_eliminated: u32,
}

/// Output of [`eliminate_redundant_checks`].
#[derive(Debug)]
pub struct BceOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: BceStats,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct RelFact {
    cond: IntCond,
    a: u32,
    b: u32,
}

impl RelFact {
    fn oriented(self, val: u32) -> Option<(IntCond, u32)> {
        if self.a == val {
            Some((self.cond, self.b))
        } else if self.b == val {
            Some((self.cond.swap(), self.a))
        } else {
            None
        }
    }
}

struct CfgInfo<'a, A: Allocator> {
    cfg: &'a CfgAnalysis<A>,
    inst_block: &'a [u32],
}

#[inline]
fn at_u8(slice: &[u8], i: usize) -> u8 {
    slice.get(i).copied().unwrap_or(0)
}

#[inline]
fn set_at<T>(slice: &mut [T], i: usize, val: T) {
    if let Some(slot) = slice.get_mut(i) {
        *slot = val;
    }
}

/// Returns `Some(true)` if `known` logically implies `query`, `Some(false)` if `known` contradicts `query`.
#[inline]
pub(super) fn implies(known: IntCond, query: IntCond) -> Option<bool> {
    if known == query {
        return Some(true);
    }
    if known == query.invert() {
        return Some(false);
    }
    match (known, query) {
        // Strict unsigned `<` implies `<=`, `!=`, and refutes `>=`, `>`, `==`.
        (IntCond::Ult, IntCond::Ule | IntCond::Ne) => Some(true),
        (IntCond::Ult, IntCond::Ugt | IntCond::Eq) => Some(false),
        // Strict unsigned `>` implies `>=`, `!=`, and refutes `<=`, `<`, `==`.
        (IntCond::Ugt, IntCond::Uge | IntCond::Ne) => Some(true),
        (IntCond::Ugt, IntCond::Ult | IntCond::Eq) => Some(false),
        // Strict signed `<` implies `<=`, `!=`, and refutes `>=`, `>`, `==`.
        (IntCond::Slt, IntCond::Sle | IntCond::Ne) => Some(true),
        (IntCond::Slt, IntCond::Sgt | IntCond::Eq) => Some(false),
        // Strict signed `>` implies `>=`, `!=`, and refutes `<=`, `<`, `==`.
        (IntCond::Sgt, IntCond::Sge | IntCond::Ne) => Some(true),
        (IntCond::Sgt, IntCond::Slt | IntCond::Eq) => Some(false),
        // `==` implies `<=`, `>=`, refutes `<`, `>`, `!=`.
        (IntCond::Eq, IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge) => Some(true),
        (IntCond::Eq, IntCond::Ult | IntCond::Ugt | IntCond::Slt | IntCond::Sgt) => Some(false),
        (IntCond::Ult, IntCond::Ult | IntCond::Uge | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge)
        | (IntCond::Ugt, IntCond::Ule | IntCond::Ugt | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge)
        | (IntCond::Slt, IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge | IntCond::Slt | IntCond::Sge)
        | (IntCond::Sgt, IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge | IntCond::Sle | IntCond::Sgt)
        | (IntCond::Eq, IntCond::Eq | IntCond::Ne)
        | (IntCond::Ne | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge,
           IntCond::Eq | IntCond::Ne | IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge) => None,
    }
}

/// Evaluates whether a known relation `f` (`a f.cond b`) with a constant RHS implies `q_a q_cond q_c`.
#[inline]
pub(super) fn eval_const_range(f_cond: IntCond, f_c: u128, q_cond: IntCond, q_c: u128, width: u32) -> Option<bool> {
    if f_cond == IntCond::Eq {
        return Some(compare(q_cond, f_c, q_c, width));
    }
    let unsigned_order = |cond| match cond {
        IntCond::Slt => Some(IntCond::Ult),
        IntCond::Sle => Some(IntCond::Ule),
        IntCond::Sgt => Some(IntCond::Ugt),
        IntCond::Sge => Some(IntCond::Uge),
        IntCond::Eq | IntCond::Ne | IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge => None,
    };
    let q_order = match q_cond {
        IntCond::Eq | IntCond::Ne => Some(q_cond),
        IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge
        | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => unsigned_order(q_cond),
    };
    if let (true, Some(f_order), Some(q_order)) = ((1..=128).contains(&width), unsigned_order(f_cond), q_order) {
        // Bias two's-complement values so unsigned order matches signed order.
        let sign = 1u128 << (width - 1);
        return eval_const_range(f_order, f_c ^ sign, q_order, q_c ^ sign, width);
    }
    let mut f_cond = f_cond;
    let mut f_c = f_c;
    if f_cond == IntCond::Ne && f_c == 0 {
        f_cond = IntCond::Uge;
        f_c = 1;
    } else if (2..=128).contains(&width) {
        let smax = (1u128 << (width - 1)) - 1;
        if f_cond == IntCond::Sge && f_c <= smax {
            f_cond = IntCond::Uge;
        } else if f_cond == IntCond::Sgt && f_c < smax {
            f_cond = IntCond::Uge;
            f_c += 1;
        }
    }
    match f_cond {
        // `x < c1` (unsigned):
        IntCond::Ult => match q_cond {
            IntCond::Ult if f_c <= q_c => Some(true),
            IntCond::Ule if f_c <= q_c.saturating_add(1) => Some(true),
            IntCond::Uge if f_c <= q_c => Some(false),
            IntCond::Ugt if f_c <= q_c.saturating_add(1) => Some(false),
            IntCond::Eq if q_c >= f_c => Some(false),
            IntCond::Ne if q_c >= f_c => Some(true),
            IntCond::Eq | IntCond::Ne | IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge
            | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
        },
        // `x <= c1` (unsigned):
        IntCond::Ule => match q_cond {
            IntCond::Ule if f_c <= q_c => Some(true),
            IntCond::Ult if f_c < q_c => Some(true),
            IntCond::Ugt if f_c <= q_c => Some(false),
            IntCond::Uge if f_c < q_c => Some(false),
            IntCond::Eq if q_c > f_c => Some(false),
            IntCond::Ne if q_c > f_c => Some(true),
            IntCond::Eq | IntCond::Ne | IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge
            | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
        },
        // `x >= c1` (unsigned):
        IntCond::Uge => match q_cond {
            IntCond::Uge if f_c >= q_c => Some(true),
            IntCond::Ugt if f_c > q_c => Some(true),
            IntCond::Ult if f_c >= q_c => Some(false),
            IntCond::Ule if f_c > q_c => Some(false),
            IntCond::Eq if q_c < f_c => Some(false),
            IntCond::Ne if q_c < f_c => Some(true),
            IntCond::Eq | IntCond::Ne | IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge
            | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
        },
        // `x > c1` (unsigned):
        IntCond::Ugt => match q_cond {
            IntCond::Ugt if f_c >= q_c => Some(true),
            IntCond::Uge if f_c.saturating_add(1) >= q_c => Some(true),
            IntCond::Ule if f_c >= q_c => Some(false),
            IntCond::Ult if f_c.saturating_add(1) >= q_c => Some(false),
            IntCond::Eq if q_c <= f_c => Some(false),
            IntCond::Ne if q_c <= f_c => Some(true),
            IntCond::Eq | IntCond::Ne | IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge
            | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
        },
        IntCond::Eq | IntCond::Ne | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
    }
}

/// Decompose addition or a proven carry-free OR into `(base, +const_k)`.
#[inline]
fn decompose_add_const(view: &View<'_>, val: u32) -> (u32, u128) {
    let vi = to_idx(val);
    if let Some((base, field)) = (vi < view.len()).then(|| disjoint_or_const(view, vi)).flatten() {
        return (base, u128::from(field));
    }
    if vi < view.len() && view.op(vi) == Op::Add {
        let at = to_idx(at_u32(view.data, vi));
        if let (Some(&l), Some(&r)) = (view.extra.get(at), view.extra.get(at + 1)) {
            if let Some((c, _)) = const_int(view, to_idx(r)) {
                return (l, c);
            }
            if let Some((c, _)) = const_int(view, to_idx(l)) {
                return (r, c);
            }
        }
    }
    (val, 0)
}

/// Decomposes `val` into `Some((n, k))` when `val` is `Op::Sub(n, const_k)`.
#[inline]
fn decompose_sub_const(view: &View<'_>, val: u32) -> Option<(u32, u128)> {
    let vi = to_idx(val);
    if vi < view.len() && view.op(vi) == Op::Sub {
        let at = to_idx(*view.data.get(vi)?);
        let l = *view.extra.get(at)?;
        let r = *view.extra.get(at + 1)?;
        if let Some((c, _)) = const_int(view, to_idx(r)) {
            return Some((l, c));
        }
    }
    None
}

/// Decomposes `val` into `Some((base, k, width, is_nuw))` with `k >= 1` when `val` is:
/// - `Op::Sub(base, Iconst(k))` (`k >= 1`; `is_nuw` reflects `Flags::NUW`), or
/// - `Op::Add(base, Iconst(-k))` / `Op::Add(Iconst(-k), base)` where `-k` is the `width`-bit
///   two's-complement negation of `1 <= k <= 64` (`is_nuw` is always `false`, because `Add nuw`
///   with a negative constant implies `base < k`, not `base >= k`).
#[inline]
fn decompose_sub_or_add_neg_const(view: &View<'_>, val: u32) -> Option<(u32, u128, u32, bool)> {
    let vi = to_idx(val);
    if vi >= view.len() {
        return None;
    }
    let op = view.op(vi);
    if !matches!(op, Op::Sub | Op::Add) {
        return None;
    }
    let ty = Ty(*view.tys.get(vi)?);
    if !ty.is_scalar() || !ty.is_int() {
        return None;
    }
    let width = ty.bits(view.head.ptr_bits);
    if width == 0 || width > 128 {
        return None;
    }
    let at = to_idx(*view.data.get(vi)?);
    let l = *view.extra.get(at)?;
    let r = *view.extra.get(at + 1)?;
    match bce_op(op) {
        BceOp::Sub => {
            let (k, w) = const_int(view, to_idx(r))?;
            if w == width && k >= 1 {
                let is_nuw = Flags(at_u8(view.flags, vi)).contains(Flags::NUW);
                Some((l, k, width, is_nuw))
            } else {
                None
            }
        }
        BceOp::Add if width >= 2 => {
            let m = mask(width);
            let half = m >> 1;
            let extract_neg = |c: u128, w: u32| -> Option<u128> {
                if w == width && c > half && c <= m {
                    let k = (m - c) + 1;
                    if (1..=64).contains(&k) { Some(k) } else { None }
                } else {
                    None
                }
            };
            if let Some(k) = const_int(view, to_idx(r)).and_then(|(c, w)| extract_neg(c, w)) {
                return Some((l, k, width, false));
            }
            if let Some(k) = const_int(view, to_idx(l)).and_then(|(c, w)| extract_neg(c, w)) {
                return Some((r, k, width, false));
            }
            None
        }
        BceOp::Add | BceOp::Lshr | BceOp::Udiv | BceOp::And | BceOp::Zext | BceOp::Urem | BceOp::Iconst | BceOp::IconstWide
        | BceOp::Select | BceOp::Param | BceOp::Umin | BceOp::UsubSat | BceOp::Or | BceOp::Icmp
        | BceOp::Other => None,
    }
}

/// Decomposes `val` into `Some((n, k))` when `val` is `Op::UsubSat(n, const_k)` (`n.saturating_sub(k)`).
#[inline]
fn decompose_usub_sat_const(view: &View<'_>, val: u32) -> Option<(u32, u128)> {
    let vi = to_idx(val);
    if vi < view.len() && view.op(vi) == Op::UsubSat {
        let at = to_idx(*view.data.get(vi)?);
        let l = *view.extra.get(at)?;
        let r = *view.extra.get(at + 1)?;
        if let Some((c, _)) = const_int(view, to_idx(r)) {
            return Some((l, c));
        }
    }
    None
}

/// Decomposes a binary-search midpoint `lo + ((hi - lo) >> k)` (`1 <= k < width`),
/// `((hi - lo) >> k) + lo`, `lo + ((hi - lo) / d)` (`d >= 2`), or `((hi - lo) / d) + lo`
/// into `Some((lo, hi))`.
#[inline]
fn decompose_midpoint(view: &View<'_>, val: u32) -> Option<(u32, u32)> {
    let vi = to_idx(val);
    if vi >= view.len() || view.op(vi) != Op::Add {
        return None;
    }
    let ty = Ty(*view.tys.get(vi)?);
    if !ty.is_scalar() || !ty.is_int() {
        return None;
    }
    let bits = ty.bits(view.head.ptr_bits);
    if bits == 0 || bits > 128 {
        return None;
    }
    let at = to_idx(*view.data.get(vi)?);
    let l = *view.extra.get(at)?;
    let r = *view.extra.get(at + 1)?;
    let match_half = |lo: u32, half: u32| -> Option<(u32, u32)> {
        let hi_idx = to_idx(half);
        if hi_idx >= view.len() {
            return None;
        }
        let diff = match bce_op(view.op(hi_idx)) {
            BceOp::Lshr => {
                let sat = to_idx(*view.data.get(hi_idx)?);
                let d = *view.extra.get(sat)?;
                let sh = *view.extra.get(sat + 1)?;
                let (k, _) = const_int(view, to_idx(sh))?;
                if k < 1 || k >= u128::from(bits) {
                    return None;
                }
                d
            }
            BceOp::Udiv => {
                let uat = to_idx(*view.data.get(hi_idx)?);
                let d = *view.extra.get(uat)?;
                let dv = *view.extra.get(uat + 1)?;
                let (c, _) = const_int(view, to_idx(dv))?;
                if c < 2 {
                    return None;
                }
                d
            }
            BceOp::Sub | BceOp::Add | BceOp::And | BceOp::Zext | BceOp::Urem | BceOp::Iconst | BceOp::IconstWide
            | BceOp::Select | BceOp::Param | BceOp::Umin | BceOp::UsubSat | BceOp::Or | BceOp::Icmp
            | BceOp::Other => return None,
        };
        let di = to_idx(diff);
        if di >= view.len() || view.op(di) != Op::Sub {
            return None;
        }
        let sub_at = to_idx(*view.data.get(di)?);
        let hi = *view.extra.get(sub_at)?;
        let sub_lo = *view.extra.get(sub_at + 1)?;
        if sub_lo == lo { Some((lo, hi)) } else { None }
    };
    match_half(l, r).or_else(|| match_half(r, l))
}

/// Returns `Some(max_val)` if `root` is statically proven to lie in `0..=max_val` (unsigned)
/// purely from its defining operation (`Lshr` by constant, `And` with mask, or `Zext`),
/// independent of control-flow facts.
fn proven_unsigned_max(view: &View<'_>, root: u32) -> Option<u128> {
    const MAX_DEPTH: u8 = 8;
    const MAX_STEPS: usize = 256;

    #[inline]
    fn shr_u128(val: u128, shift: u32) -> u128 {
        if shift >= 128 { 0 } else { val >> shift }
    }

    #[inline]
    fn tighten(best: &mut Option<u128>, bound: u128) {
        *best = Some(best.map_or(bound, |cur| cur.min(bound)));
    }

    // Explicit DFS worklist of `(val, depth, pending_rshift)`: because `x -> x >> s` and
    // `min(x, m)` are monotone and distribute over `min`, every bound discovered along a branch
    // contributes `bound >> pending_rshift` to the root's minimum unsigned upper bound.
    let mut stack = [(0u32, 0u8, 0u32); 16];
    let mut sp: usize = 0;
    if let Some(slot) = stack.get_mut(sp) {
        *slot = (root, 0, 0);
        sp += 1;
    }

    let mut best: Option<u128> = None;
    let mut steps: usize = 0;

    while sp > 0 && steps < MAX_STEPS {
        sp -= 1;
        steps += 1;
        let Some(&(val, depth, shift_acc)) = stack.get(sp) else {
            break;
        };
        if depth >= MAX_DEPTH {
            continue;
        }
        let vi = to_idx(val);
        if vi >= view.len() {
            continue;
        }
        let Some(&ty_raw) = view.tys.get(vi) else {
            continue;
        };
        let ty = Ty(ty_raw);
        if !ty.is_scalar() || !ty.is_int() {
            continue;
        }
        let bits = ty.bits(view.head.ptr_bits);
        if bits == 0 || bits > 128 {
            continue;
        }
        match bce_op(view.op(vi)) {
            BceOp::Lshr => {
                let Some(&at_raw) = view.data.get(vi) else {
                    continue;
                };
                let at = to_idx(at_raw);
                let (Some(&l), Some(&r)) = (view.extra.get(at), view.extra.get(at + 1)) else {
                    continue;
                };
                let Some((c, _)) = const_int(view, to_idx(r)) else {
                    continue;
                };
                if c < 1 || c >= u128::from(bits) {
                    continue;
                }
                let Ok(c_u32) = u32::try_from(c) else {
                    continue;
                };
                let rem = bits - c_u32;
                let shift_max = u128::MAX >> (128 - rem);
                tighten(&mut best, shr_u128(shift_max, shift_acc));
                if let Some(slot) = stack.get_mut(sp).filter(|_| depth + 1 < MAX_DEPTH) {
                    *slot = (l, depth + 1, shift_acc.saturating_add(c_u32));
                    sp += 1;
                }
            }
            BceOp::And => {
                let Some(&at_raw) = view.data.get(vi) else {
                    continue;
                };
                let at = to_idx(at_raw);
                let (Some(&l), Some(&r)) = (view.extra.get(at), view.extra.get(at + 1)) else {
                    continue;
                };
                if let Some((c, _)) = const_int(view, to_idx(l)) {
                    tighten(&mut best, shr_u128(c, shift_acc));
                } else if let Some(slot) = stack.get_mut(sp).filter(|_| depth + 1 < MAX_DEPTH) {
                    *slot = (l, depth + 1, shift_acc);
                    sp += 1;
                }
                if let Some((c, _)) = const_int(view, to_idx(r)) {
                    tighten(&mut best, shr_u128(c, shift_acc));
                } else if let Some(slot) = stack.get_mut(sp).filter(|_| depth + 1 < MAX_DEPTH) {
                    *slot = (r, depth + 1, shift_acc);
                    sp += 1;
                }
            }
            BceOp::Zext => {
                let Some(&src) = view.data.get(vi) else {
                    continue;
                };
                let src_idx = to_idx(src);
                if src_idx >= view.len() {
                    continue;
                }
                let Some(&src_ty_raw) = view.tys.get(src_idx) else {
                    continue;
                };
                let src_ty = Ty(src_ty_raw);
                if !src_ty.is_scalar() || !src_ty.is_int() {
                    continue;
                }
                let src_bits = src_ty.bits(view.head.ptr_bits);
                if src_bits == 0 || src_bits > 128 {
                    continue;
                }
                let src_type_max = u128::MAX >> (128 - src_bits);
                tighten(&mut best, shr_u128(src_type_max, shift_acc));
                if let Some((c, _)) = const_int(view, src_idx) {
                    tighten(&mut best, shr_u128(c, shift_acc));
                } else if let Some(slot) = stack.get_mut(sp).filter(|_| depth + 1 < MAX_DEPTH) {
                    *slot = (src, depth + 1, shift_acc);
                    sp += 1;
                }
            }
            BceOp::Sub | BceOp::Add | BceOp::Udiv | BceOp::Urem | BceOp::Iconst | BceOp::IconstWide | BceOp::Select
            | BceOp::Param | BceOp::Umin | BceOp::UsubSat | BceOp::Or | BceOp::Icmp
            | BceOp::Other => {}
        }
    }
    best
}

impl<A: Allocator> FactView<'_, A> {
    // Normalize operand order once, including the optional predecessor edge.
    fn find_pair<T>(
        self,
        a: u32,
        b: u32,
        extra: Option<RelFact>,
        mut query: impl FnMut(IntCond) -> Option<T>,
    ) -> Option<T> {
        let mut visit = |f: RelFact| {
            if f.a == a && f.b == b {
                query(f.cond)
            } else if f.a == b && f.b == a {
                query(f.cond.swap())
            } else {
                None
            }
        };
        self.for_each_pair(a, b, &mut visit).or_else(|| extra.and_then(visit))
    }

    fn find_incident<T>(
        self,
        val: u32,
        extra: Option<RelFact>,
        mut query: impl FnMut(IntCond, u32) -> Option<T>,
    ) -> Option<T> {
        let mut visit = |f: RelFact| {
            let (cond, other) = f.oriented(val)?;
            query(cond, other)
        };
        self.for_each_incident(val, &mut visit).or_else(|| extra.and_then(visit))
    }

    fn find_const<T>(
        self,
        view: &View<'_>,
        val: u32,
        width: u32,
        extra: Option<RelFact>,
        mut query: impl FnMut(IntCond, u128) -> Option<T>,
    ) -> Option<T> {
        if to_idx(val) >= view.len() {
            return None;
        }
        let mut visit = |f: RelFact| {
            let (cond, other) = f.oriented(val)?;
            let (c, w) = const_int(view, to_idx(other))?;
            if w == width { query(cond, c) } else { None }
        };
        let found = match self {
            Self::Slice(s) => {
                for &f in s {
                    if let Some(hit) = visit(f) {
                        return Some(hit);
                    }
                }
                None
            }
            Self::Indexed(t) => {
                let head = *t.const_head.get(to_idx(val))?;
                if let Some(bounds) = t.const_links.get(to_idx(head)) {
                    for &idx in &bounds.strongest {
                        if idx != NONE {
                            #[cfg(test)]
                            t.work_ops.set(t.work_ops.get() + 1);
                            if let Some(hit) = visit(*t.facts.get(to_idx(idx))?) {
                                return Some(hit);
                            }
                        }
                    }
                }
                None
            }
        };
        // The predecessor edge can supply the only constant bound.
        found.or_else(|| extra.and_then(visit))
    }
}

/// Returns `true` if `val >= k` (unsigned, `width` bits) is statically proven by `facts` + `extra`.
fn is_proven_uge_const<A: Allocator>(
    view: &View<'_>,
    facts: FactView<'_, A>,
    extra: Option<RelFact>,
    val: u32,
    k: u128,
    width: u32,
) -> bool {
    if k == 0 {
        return true;
    }
    if let Some((vc, vw)) = const_int(view, to_idx(val)) {
        return vw == width && vc >= k;
    }
    // `Op::Add nuw` with a constant operand `>= k` proves the sum is `>= k` unsigned.
    let vi = to_idx(val);
    if vi < view.len()
        && view.op(vi) == Op::Add
        && Flags(at_u8(view.flags, vi)).contains(Flags::NUW)
    {
        let at = to_idx(at_u32(view.data, vi));
        if let (Some(&l), Some(&r)) = (view.extra.get(at), view.extra.get(at + 1)) {
            if const_int(view, to_idx(l)).is_some_and(|(c, w)| w == width && c >= k)
                || const_int(view, to_idx(r)).is_some_and(|(c, w)| w == width && c >= k)
            {
                return true;
            }
        }
    }
    // Unsigned val > other implies val >= 1 even for an unknown other.
    if k == 1 {
        let strict = |f: RelFact| {
            f.oriented(val).is_some_and(|(cond, other)| {
                cond == IntCond::Ugt && const_int(view, to_idx(other)).is_none()
            })
        };
        let known = match facts {
            FactView::Slice(s) => s.iter().copied().any(strict),
            FactView::Indexed(t) => t.first.get(vi).is_some_and(|first| first.ugt_nonconst != NONE),
        };
        if known || extra.is_some_and(strict) {
            return true;
        }
    }
    facts.find_const(view, val, width, extra, |cond, c| {
        (eval_const_range(cond, c, IntCond::Uge, k, width) == Some(true)).then_some(())
    }).is_some()
}

/// Returns `true` if `a <= b` (unsigned, `width` bits) is directly proven by `a == b`,
/// `facts` + `extra`, or constant range / `proven_unsigned_max`.
fn is_proven_ule_direct<A: Allocator>(
    view: &View<'_>,
    facts: FactView<'_, A>,
    extra: Option<RelFact>,
    a: u32,
    b: u32,
    width: u32,
) -> bool {
    if a == b {
        return true;
    }
    let Some((bc, bw)) = const_int(view, to_idx(b)) else {
        return facts.find_pair(a, b, extra, |cond| {
            matches!(cond, IntCond::Ult | IntCond::Ule | IntCond::Eq).then_some(())
        }).is_some();
    };
    if bw != width {
        return false;
    }
    if let Some((ac, aw)) = const_int(view, to_idx(a)) {
        return aw == width && ac <= bc;
    }
    if proven_unsigned_max(view, a).is_some_and(|max_val| max_val <= bc) {
        return true;
    }
    facts.find_const(view, a, width, extra, |cond, c| {
        (eval_const_range(cond, c, IntCond::Ule, bc, width) == Some(true)).then_some(())
    }).is_some()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BoundMaskProof {
    /// Not proven masked by `len - 1` or reduced modulo `len`.
    None,
    /// Exact bijection: `Ult(val, len) <=> Ne(len, 0)` (and `Uge(val, len) <=> Eq(len, 0)`)
    /// for EVERY unsigned `len` (including `len == 0` and non-power-of-2 `len`).
    IfLenNonZero,
    /// Every path to `val` executed `Op::Urem(_, len)`, which already trapped if `len == 0`,
    /// so `Ult(val, len)` holds unconditionally.
    AlwaysLt,
}

#[inline]
fn is_len_minus_one(view: &View<'_>, cand: u32, len: u32, width: u32) -> bool {
    if decompose_sub_or_add_neg_const(view, cand)
        .is_some_and(|(base, k, w, _)| base == len && k == 1 && w == width)
    {
        return true;
    }
    if let (Some((cc, cw)), Some((lc, lw))) =
        (const_int(view, to_idx(cand)), const_int(view, to_idx(len)))
    {
        let expected = if lc == 0 { mask(width) } else { lc - 1 };
        return cw == width && lw == width && cc == expected;
    }
    false
}

/// Bounded iterative proof (<= 16 visited values, zero recursion) that `val` is always
/// masked by `len - 1` (`And(_, Sub(len, 1))` / `And(_, Add(len, -1))`) or reduced by
/// `Urem(_, len)` across `Select`s and closed `Param` cycles (open-addressing hash probing
/// `slot = Phi(h & mask, (slot + 1) & mask)` and ring buffers `idx = Phi(0, (idx + 1) & mask)`).
fn masked_by_len_minus_one<A: Allocator>(
    view: &View<'_>,
    cfg: &CfgInfo<'_, A>,
    val: u32,
    len: u32,
) -> BoundMaskProof {
    const MAX_VISITED: usize = 16;

    let vi = to_idx(val);
    let li = to_idx(len);
    if vi >= view.len() || li >= view.len() {
        return BoundMaskProof::None;
    }
    if !matches!(view.op(vi), Op::And | Op::Urem | Op::Select | Op::Param) {
        return BoundMaskProof::None;
    }
    let ty = Ty(at_u16(view.tys, vi));
    if !ty.is_scalar() || !ty.is_int() || ty != Ty(at_u16(view.tys, li)) {
        return BoundMaskProof::None;
    }
    let width = ty.bits(view.head.ptr_bits);
    if width == 0 || width > 128 {
        return BoundMaskProof::None;
    }
    let len_is_const = const_int(view, li).is_some();
    let len_blk = to_idx(at_u32(cfg.inst_block, li));

    let mut visited = [0u32; MAX_VISITED];
    let mut vlen: usize = 0;
    let mut work = [0u32; MAX_VISITED];
    let mut wlen: usize = 0;

    if let Some(slot) = visited.get_mut(vlen) {
        *slot = val;
        vlen += 1;
    }
    if let Some(slot) = work.get_mut(wlen) {
        *slot = val;
        wlen += 1;
    }

    let mut saw_and_or_zero = false;
    let mut saw_and = false;
    let mut saw_urem = false;

    while wlen > 0 {
        wlen -= 1;
        let Some(&cur) = work.get(wlen) else {
            return BoundMaskProof::None;
        };
        let ci = to_idx(cur);
        if ci >= view.len() || Ty(at_u16(view.tys, ci)) != ty {
            return BoundMaskProof::None;
        }
        match bce_op(view.op(ci)) {
            BceOp::And => {
                let Some(&at_raw) = view.data.get(ci) else {
                    return BoundMaskProof::None;
                };
                let at = to_idx(at_raw);
                let (Some(&l), Some(&r)) = (view.extra.get(at), view.extra.get(at + 1)) else {
                    return BoundMaskProof::None;
                };
                if is_len_minus_one(view, l, len, width) || is_len_minus_one(view, r, len, width) {
                    saw_and = true;
                    saw_and_or_zero = true;
                } else {
                    return BoundMaskProof::None;
                }
            }
            BceOp::Urem => {
                let Some(&at_raw) = view.data.get(ci) else {
                    return BoundMaskProof::None;
                };
                let at = to_idx(at_raw);
                let Some(&r) = view.extra.get(at + 1) else {
                    return BoundMaskProof::None;
                };
                if r == len {
                    saw_urem = true;
                } else {
                    return BoundMaskProof::None;
                }
            }
            BceOp::Iconst | BceOp::IconstWide => {
                if const_int(view, ci).is_some_and(|(c, cw)| cw == width && c == 0) {
                    saw_and_or_zero = true;
                } else {
                    return BoundMaskProof::None;
                }
            }
            BceOp::Select => {
                let Some(&at_raw) = view.data.get(ci) else {
                    return BoundMaskProof::None;
                };
                let at = to_idx(at_raw);
                let (Some(&tv), Some(&fv)) = (view.extra.get(at + 1), view.extra.get(at + 2))
                else {
                    return BoundMaskProof::None;
                };
                for child in [tv, fv] {
                    if !visited.iter().take(vlen).any(|&v| v == child) {
                        let (Some(vslot), Some(wslot)) =
                            (visited.get_mut(vlen), work.get_mut(wlen))
                        else {
                            return BoundMaskProof::None;
                        };
                        *vslot = child;
                        vlen += 1;
                        *wslot = child;
                        wlen += 1;
                    }
                }
            }
            BceOp::Param => {
                let b_u32 = at_u32(cfg.inst_block, ci);
                let b = to_idx(b_u32);
                if b == 0
                    || !cfg.cfg.is_reachable(b_u32)
                    || view.block_kind(Block(b_u32)) != BlockKind::Normal
                {
                    return BoundMaskProof::None;
                }
                // `len` must strictly dominate every visited `Param` block so no cycle can carry
                // a value masked by an earlier iteration's `len` across a redefinition of `len`.
                if !len_is_const
                    && (!cfg.cfg.dom_settled || !cfg.cfg.strictly_dominates(to_u32(len_blk), b_u32))
                {
                    return BoundMaskProof::None;
                }
                let b_params = view.params(Block(b_u32));
                if ci < b_params.start || ci >= b_params.end {
                    return BoundMaskProof::None;
                }
                let param_pos = ci - b_params.start;
                let ps = cfg.cfg.preds(b_u32);
                if ps.is_empty() {
                    return BoundMaskProof::None;
                }
                let mut saw_edge = false;
                let mut ok = true;
                for &p_u32 in ps {
                    let term = view.terminator(Block(p_u32));
                    each(view, term, |item| {
                        if !ok {
                            return;
                        }
                        let Item::Edge(edge) = item else { return };
                        if to_idx(edge.block) == b {
                            saw_edge = true;
                            if let Some((astart, _)) = edge.args.filter(|&(_, argc)| param_pos < argc) {
                                let arg = at_u32(view.extra, astart + param_pos);
                                if !visited.iter().take(vlen).any(|&v| v == arg) {
                                    if let (Some(vslot), Some(wslot)) =
                                        (visited.get_mut(vlen), work.get_mut(wlen))
                                    {
                                        *vslot = arg;
                                        vlen += 1;
                                        *wslot = arg;
                                        wlen += 1;
                                    } else {
                                        ok = false;
                                    }
                                }
                            } else {
                                ok = false;
                            }
                        }
                    });
                    if !ok {
                        break;
                    }
                }
                if !ok || !saw_edge {
                    return BoundMaskProof::None;
                }
            }
            BceOp::Sub | BceOp::Add | BceOp::Lshr | BceOp::Udiv | BceOp::Zext | BceOp::Umin | BceOp::UsubSat | BceOp::Or
            | BceOp::Icmp
            | BceOp::Other => return BoundMaskProof::None,
        }
    }

    if saw_urem && !saw_and_or_zero {
        BoundMaskProof::AlwaysLt
    } else if saw_and || saw_urem {
        BoundMaskProof::IfLenNonZero
    } else {
        BoundMaskProof::None
    }
}

#[cfg(test)]
#[inline]
fn eval_fact<A: Allocator>(
    view: &View<'_>,
    cfg: &CfgInfo<'_, A>,
    facts: &[RelFact],
    q_cond: IntCond,
    q_a: u32,
    q_b: u32,
) -> Option<bool> {
    eval_fact_extra(view, cfg, FactView::Slice(facts), None, q_cond, q_a, q_b)
}

// Speculative proofs only need a witness. Stop looking after a bounded
// number of candidates and leave the check intact if none proves it.
const CANDIDATES: usize = 8;

fn pair_key(a: u32, b: u32) -> (u32, u32) {
    (a.min(b), a.max(b))
}

fn eval_fact_extra<A: Allocator>(
    view: &View<'_>,
    cfg: &CfgInfo<'_, A>,
    facts: FactView<'_, A>,
    extra: Option<RelFact>,
    q_cond: IntCond,
    q_a: u32,
    q_b: u32,
) -> Option<bool> {
    // 1. Direct & symmetric relational match.
    if let Some(res) = facts.find_pair(q_a, q_b, extra, |cond| implies(cond, q_cond)) {
        return Some(res);
    }
    // 2. Constant-comparison range propagation (`x == c1`, `x < c1`, `x >= c1`, `x != 0` -> `x op c2`).
    let q_const = if let Some((qc, w)) = const_int(view, to_idx(q_b)) {
        Some((q_a, q_cond, qc, w))
    } else if let Some((qc, w)) = const_int(view, to_idx(q_a)) {
        Some((q_b, q_cond.swap(), qc, w))
    } else {
        None
    };
    if let Some((qx, qc_cond, qc, qw)) = q_const {
        // 2a. Range-proven unsigned upper bounds from `Lshr`, `And`, and `Zext`.
        if let Some(max_val) = proven_unsigned_max(view, qx) {
            if let Some(res) = eval_const_range(IntCond::Ule, max_val, qc_cond, qc, qw) {
                return Some(res);
            }
        }
        // 2b. Constant-comparison range propagation from dominating facts.
        if let Some(res) = facts.find_const(view, qx, qw, extra, |cond, c| {
            eval_const_range(cond, c, qc_cond, qc, qw)
        }) {
            return Some(res);
        }
    }
    // 3. Affine slice-window BCE:
    //    - `i < (n - k)` with `n >= k` => for every `0 <= j <= k`, `i + j < n` (overflow-free).
    //    - `i < n.saturating_sub(k)` => unconditionally proves `n > k` (since `i >= 0`), so for
    //      every `0 <= j <= k`, `i + j < n` (overflow-free, beats LLVM on saturating_sub loops!).
    //    - `i <= n.saturating_sub(k)` with `n >= k` => `i + j < n` for `j < k` and `i + k <= n`.
    let try_affine_ult = |lhs: u32, rhs: u32, cond: IntCond| -> Option<bool> {
        let (base_i, add_j) = decompose_add_const(view, lhs);
        let candidates = if facts.has_affine_bound(base_i) { facts } else { FactView::Slice(&[]) };
        // Among qualifying bounds only the weakest n >= k needs proving.
        let mut required: Option<(u128, bool)> = None;
        let direct = candidates.find_incident(base_i, extra, |rel, flim| {
            let strict = match rel {
                IntCond::Ult => true,
                IntCond::Ule => false,
                IntCond::Uge | IntCond::Ugt | IntCond::Eq | IntCond::Ne
                | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => return None,
            };
            let saturated = decompose_usub_sat_const(view, flim);
            let (fn_val, sub_k) = saturated.or_else(|| decompose_sub_const(view, flim))?;
            if fn_val != rhs || add_j > sub_k || (!strict && saturated.is_none()) {
                return None;
            }
            let proven = if strict || add_j < sub_k { IntCond::Ult } else { IntCond::Ule };
            let result = implies(proven, cond)?;
            if strict && saturated.is_some() {
                // A strict bound by a saturating difference implies n > k.
                return Some(result);
            }
            if required.map_or(true, |(k, _)| sub_k < k) {
                required = Some((sub_k, result));
            }
            None
        });
        if direct.is_some() {
            return direct;
        }
        let (k, result) = required?;
        let width = scalar_int_width(Ty(*view.tys.get(to_idx(rhs))?), view.head.ptr_bits);
        is_proven_uge_const(view, facts, extra, rhs, k, width).then_some(result)
    };
    if let Some(res) = try_affine_ult(q_a, q_b, q_cond) {
        return Some(res);
    }
    if let Some(res) = try_affine_ult(q_b, q_a, q_cond.swap()) {
        return Some(res);
    }
    // 4. Binary-search midpoint bounds proof:
    //    For unsigned integers with `lo < hi` (`Ult(lo, hi)`), `diff = hi - lo >= 1`, so
    //    `half = diff >> k < diff` (`1 <= k < width`). Therefore `mid = lo + half` has zero
    //    unsigned overflow and satisfies `lo <= mid < hi`. By transitivity with `hi <= bound`
    //    (or `hi < bound` / `hi == bound`), `mid < bound`!
    let try_midpoint = |mid_cand: u32, rhs: u32, cond: IntCond| -> Option<bool> {
        let (lo, hi) = decompose_midpoint(view, mid_cand)?;
        facts.find_pair(lo, hi, extra, |rel| (rel == IntCond::Ult).then_some(()))?;
        if rhs == hi {
            if let Some(res) = implies(IntCond::Ult, cond) {
                return Some(res);
            }
        }
        if rhs == lo {
            if let Some(res) = implies(IntCond::Uge, cond) {
                return Some(res);
            }
        }
        let hi_le_rhs = facts.find_pair(hi, rhs, extra, |rel| {
            matches!(rel, IntCond::Ule | IntCond::Ult | IntCond::Eq).then_some(())
        });
        if hi_le_rhs.is_some() {
            if let Some(res) = implies(IntCond::Ult, cond) {
                return Some(res);
            }
        }
        if let Some((qc, qw)) = const_int(view, to_idx(rhs)) {
            if let Some(res) = facts.find_const(view, hi, qw, extra, |hc, fc| {
                let upper = match hc {
                    IntCond::Ule | IntCond::Eq => fc,
                    IntCond::Ult => fc.checked_sub(1)?,
                    IntCond::Uge | IntCond::Ugt | IntCond::Ne | IntCond::Slt
                    | IntCond::Sle | IntCond::Sgt | IntCond::Sge => return None,
                };
                eval_const_range(IntCond::Ult, upper, cond, qc, qw)
            }) {
                return Some(res);
            }
        }
        facts.find_pair(rhs, lo, extra, |rel| match rel {
            IntCond::Ult => implies(IntCond::Ugt, cond),
            IntCond::Ule | IntCond::Eq => implies(IntCond::Uge, cond),
            IntCond::Uge | IntCond::Ugt | IntCond::Ne | IntCond::Slt
            | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
        })
    };
    if let Some(res) = try_midpoint(q_a, q_b, q_cond) {
        return Some(res);
    }
    if let Some(res) = try_midpoint(q_b, q_a, q_cond.swap()) {
        return Some(res);
    }
    // 5. Downward-offset bounds proof:
    //    - If `lhs = Sub(j, k)` or `Add(j, -k)` (`k >= 1`) cannot underflow (`Flags::NUW` on `Sub`
    //      or `Uge(j, k)` proven in facts), then `0 <= lhs < j`. Combined with `Ule(j, rhs)`
    //      (including `j == rhs`, `Ult(j, rhs)`, `Eq(j, rhs)`), this proves `Ult(lhs, rhs)`!
    //    - If `lhs = UsubSat(j, k)` (`k >= 1`), then `lhs <= j` always (so `Ult(j, rhs)` proves
    //      `Ult(lhs, rhs)`), and if `Uge(j, 1)` holds then `lhs < j` (so `Ule(j, rhs)` proves
    //      `Ult(lhs, rhs)`).
    let try_sub_const_bound = |lhs: u32, rhs: u32, cond: IntCond| -> Option<bool> {
        if let Some((j, k, w, is_nuw)) = decompose_sub_or_add_neg_const(view, lhs) {
            if (is_nuw || is_proven_uge_const(view, facts, extra, j, k, w))
                && is_proven_ule_direct(view, facts, extra, j, rhs, w)
            {
                if let Some(res) = implies(IntCond::Ult, cond) {
                    return Some(res);
                }
            }
        }
        if let Some((j, k)) = decompose_usub_sat_const(view, lhs) {
            let vi = to_idx(lhs);
            let w = Ty(at_u16(view.tys, vi)).bits(view.head.ptr_bits);
            if k >= 1 && w > 0 && w <= 128 {
                let j_lt_rhs = facts.find_pair(j, rhs, extra, |rel| {
                    (rel == IntCond::Ult).then_some(())
                });
                if j_lt_rhs.is_some()
                    || (is_proven_uge_const(view, facts, extra, j, 1, w)
                        && is_proven_ule_direct(view, facts, extra, j, rhs, w))
                {
                    if let Some(res) = implies(IntCond::Ult, cond) {
                        return Some(res);
                    }
                }
            }
        }
        None
    };
    if let Some(res) = try_sub_const_bound(q_a, q_b, q_cond) {
        return Some(res);
    }
    if let Some(res) = try_sub_const_bound(q_b, q_a, q_cond.swap()) {
        return Some(res);
    }
    // 5b. Bitwise-AND mask & unsigned-remainder bounds proof:
    //     - `val = Urem(_, bound)` unconditionally proves `Ult(val, bound)` (`Urem` traps on 0).
    //     - `val` masked by `bound - 1` (`And(_, Sub(bound, 1))` / `And(_, Add(bound, -1))` across
    //       `Select`s and closed `Param` cycles) satisfies `Ult(val, bound) <=> Ne(bound, 0)`, so
    //       whenever `bound >= 1` (`bound != 0` / `bound > 0` / `other < bound`) is already known
    //       in dominating facts, `Ult(val, bound)` holds immediately!
    let try_masked_bound = |val: u32, bound: u32, cond: IntCond| -> Option<bool> {
        match masked_by_len_minus_one(view, cfg, val, bound) {
            BoundMaskProof::None => None,
            BoundMaskProof::AlwaysLt => implies(IntCond::Ult, cond),
            BoundMaskProof::IfLenNonZero => {
                let bi = to_idx(bound);
                let w = Ty(at_u16(view.tys, bi)).bits(view.head.ptr_bits);
                if w > 0 && w <= 128 {
                    if is_proven_uge_const(view, facts, extra, bound, 1, w) {
                        return implies(IntCond::Ult, cond);
                    }
                    if const_int(view, bi).is_some_and(|(c, cw)| cw == w && c == 0) {
                        return implies(IntCond::Uge, cond);
                    }
                }
                None
            }
        }
    };
    if let Some(res) = try_masked_bound(q_a, q_b, q_cond) {
        return Some(res);
    }
    if let Some(res) = try_masked_bound(q_b, q_a, q_cond.swap()) {
        return Some(res);
    }
    // 6. One-step unsigned transitivity (`a < m && m <= b => a < b`, `a <= m && m < b => a < b`,
    //    `a <= m && m <= b => a <= b`).
    if facts.len() <= 64 {
        // A two-edge proof needs a link at each endpoint. Avoid walking a
        // shared length's entire list for each previously unseen index.
        if extra.is_none() {
            if let FactView::Indexed(active) = facts {
                if *active.deg.get(to_idx(q_a))? == 0 || *active.deg.get(to_idx(q_b))? == 0 {
                    return None;
                }
            }
        }
        let strictness = |rel: IntCond| match rel {
            IntCond::Ult => Some(true),
            IntCond::Ule | IntCond::Eq => Some(false),
            IntCond::Uge | IntCond::Ugt | IntCond::Ne | IntCond::Slt
            | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
        };
        let try_transitive = |lhs: u32, rhs: u32, cond: IntCond| -> Option<bool> {
            facts.find_incident(lhs, extra, |first, mid| {
                let strict1 = strictness(first)?;
                if mid == rhs || mid == lhs {
                    return None;
                }
                facts.find_pair(mid, rhs, extra, |second| {
                    let strict2 = strictness(second)?;
                    let proven = if strict1 || strict2 { IntCond::Ult } else { IntCond::Ule };
                    implies(proven, cond)
                })
            })
        };
        if let Some(res) = try_transitive(q_a, q_b, q_cond) {
            return Some(res);
        }
        if let Some(res) = try_transitive(q_b, q_a, q_cond.swap()) {
            return Some(res);
        }
    }
    None
}

struct FactLink {
    fact_idx: u32,
    prev: u32,
}

// One persistent snapshot per constant link. Rollback restores the previous
// set of extrema without rescanning the operand's incident facts.
struct ConstantBounds {
    fact_idx: u32,
    prev: u32,
    strongest: [u32; IntCond::ALL.len()],
}

fn stronger_constant(cond: IntCond, new: u128, old: u128, width: u32) -> bool {
    match cond {
        IntCond::Eq => true,
        // Prefer nonzero when multiple disequalities compete for the slot.
        IntCond::Ne => new == 0,
        IntCond::Ult | IntCond::Ule => new < old,
        IntCond::Ugt | IntCond::Uge => new > old,
        IntCond::Slt | IntCond::Sle => compare(IntCond::Slt, new, old, width),
        IntCond::Sgt | IntCond::Sge => compare(IntCond::Sgt, new, old, width),
    }
}

#[derive(Clone, Copy)]
struct Checkpoint {
    rels: usize,
    bools: usize,
}

enum DfsEvent {
    Enter(u32),
    Exit(Checkpoint),
}

// The first qualifying link survives until the last such bound is popped.
#[derive(Clone, Copy)]
struct FirstBound {
    affine: u32,
    ugt_nonconst: u32,
}

struct ActiveFacts<'a, A: Allocator> {
    facts: GuardedVec<'a, RelFact>,
    pairs: Map<(u32, u32), u32, FixedState, A>,
    pair_links: GuardedVec<'a, FactLink>,
    head: GuardedVec<'a, u32>,
    deg: GuardedVec<'a, u32>,
    links: GuardedVec<'a, FactLink>,
    const_head: GuardedVec<'a, u32>,
    const_links: GuardedVec<'a, ConstantBounds>,
    first: GuardedVec<'a, FirstBound>,
    bool_state: GuardedVec<'a, u8>,
    bool_undo: GuardedVec<'a, (u32, u8)>,
    #[cfg(test)]
    work_ops: core::cell::Cell<usize>,
}

impl<'a, A: Allocator + Copy> ActiveFacts<'a, A> {
    fn new(len: usize, alloc: A, wave_alloc: Alloc<'a>) -> Self {
        Self {
            facts: scratch_vec(0, wave_alloc),
            pairs: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            pair_links: scratch_vec(0, wave_alloc),
            head: scratch_filled(len, NONE, wave_alloc),
            deg: scratch_filled(len, 0, wave_alloc),
            links: scratch_vec(0, wave_alloc),
            const_head: scratch_filled(len, NONE, wave_alloc),
            const_links: scratch_vec(0, wave_alloc),
            first: scratch_filled(len, FirstBound { affine: NONE, ugt_nonconst: NONE }, wave_alloc),
            bool_state: scratch_filled(len, 0, wave_alloc),
            bool_undo: scratch_vec(0, wave_alloc),
            #[cfg(test)]
            work_ops: core::cell::Cell::new(0),
        }
    }
}

impl<'a, A: Allocator> ActiveFacts<'a, A> {
    fn checkpoint(&self) -> Checkpoint {
        Checkpoint { rels: self.facts.len(), bools: self.bool_undo.len() }
    }

    fn push_rel(&mut self, view: &View<'_>, fact: RelFact) -> Result<(), SimplifyError> {
        if to_idx(fact.a) >= self.head.len() || to_idx(fact.b) >= self.head.len() {
            return Err(SimplifyError::Refused { inst: to_idx(fact.a), what: "invalid BCE relation operand" });
        }
        let indexed = FactView::Indexed(self);
        if indexed.for_each_pair(fact.a, fact.b, |f| (f == fact).then_some(())).is_some() {
            return Ok(());
        }
        // Each fact adds at least one link, and at most one constant link
        // per link. Reserving NONE here also bounds both subsidiary indices.
        let needed = if fact.a == fact.b { 1 } else { 2 };
        if self.links.len() > to_idx(NONE).saturating_sub(needed) {
            return Err(SimplifyError::Refused { inst: to_idx(fact.a), what: "BCE relation capacity exceeded" });
        }
        #[cfg(test)]
        self.work_ops.set(self.work_ops.get() + 1);
        let idx = to_u32(self.facts.len());
        self.facts.push(fact);
        let prev = self.pairs.insert(pair_key(fact.a, fact.b), idx).unwrap_or(NONE);
        self.pair_links.push(FactLink { fact_idx: idx, prev });
        self.link(view, idx, fact.a, fact.b, fact.cond).ok_or(SimplifyError::Refused {
            inst: to_idx(fact.a), what: "invalid BCE fact link",
        })?;
        if fact.a != fact.b {
            self.link(view, idx, fact.b, fact.a, fact.cond.swap()).ok_or(SimplifyError::Refused {
                inst: to_idx(fact.a), what: "invalid BCE fact link",
            })?;
        }
        Ok(())
    }

    fn link(&mut self, view: &View<'_>, fact_idx: u32, val: u32, other: u32, cond: IntCond) -> Option<()> {
        let i = to_idx(val);
        let id = to_u32(self.links.len());
        let head = self.head.get_mut(i)?;
        self.links.push(FactLink { fact_idx, prev: *head });
        *head = id;
        let degree = self.deg.get_mut(i)?;
        *degree = degree.checked_add(1)?;
        let first = self.first.get_mut(i)?;
        if let Some((c, width)) = const_int(view, to_idx(other)) {
            let const_id = to_u32(self.const_links.len());
            let const_head = self.const_head.get_mut(i)?;
            let prev = *const_head;
            let mut strongest = self.const_links.get(to_idx(prev))
                .map_or([NONE; IntCond::ALL.len()], |bounds| bounds.strongest);
            let slot = strongest.get_mut(to_idx(cond.word()))?;
            let old = self.facts.get(to_idx(*slot))
                .and_then(|f| f.oriented(val))
                .and_then(|(_, rhs)| const_int(view, to_idx(rhs)));
            if old.map_or(true, |(prior, _)| stronger_constant(cond, c, prior, width)) {
                *slot = fact_idx;
            }
            self.const_links.push(ConstantBounds { fact_idx, prev, strongest });
            *const_head = const_id;
        } else if first.ugt_nonconst == NONE && cond == IntCond::Ugt {
            first.ugt_nonconst = id;
        }
        if first.affine == NONE && (decompose_sub_const(view, other).is_some()
            || decompose_usub_sat_const(view, other).is_some())
        {
            first.affine = id;
        }
        Some(())
    }

    fn unlink(&mut self, val: u32) -> Option<()> {
        let i = to_idx(val);
        let head = self.head.get_mut(i)?;
        let id = *head;
        let link = self.links.pop()?;
        if to_idx(id) != self.links.len() || to_idx(link.fact_idx) != self.facts.len() {
            return None;
        }
        *head = link.prev;
        let degree = self.deg.get_mut(i)?;
        *degree = degree.checked_sub(1)?;
        let const_head = self.const_head.get_mut(i)?;
        if *const_head != NONE && self.const_links.get(to_idx(*const_head))?.fact_idx == link.fact_idx {
            let bound = self.const_links.pop()?;
            if to_idx(*const_head) != self.const_links.len() {
                return None;
            }
            *const_head = bound.prev;
        }
        let first = self.first.get_mut(i)?;
        if first.ugt_nonconst == id {
            first.ugt_nonconst = NONE;
        }
        if first.affine == id {
            first.affine = NONE;
        }
        Some(())
    }

    fn visit_links<T>(
        &self,
        mut id: u32,
        links: &[FactLink],
        limit: usize,
        mut visit: impl FnMut(RelFact) -> Option<T>,
    ) -> Option<T> {
        for _ in 0..limit {
            if id == NONE { break; }
            #[cfg(test)]
            self.work_ops.set(self.work_ops.get() + 1);
            let link = links.get(to_idx(id))?;
            if let Some(result) = visit(*self.facts.get(to_idx(link.fact_idx))?) {
                return Some(result);
            }
            id = link.prev;
        }
        None
    }

    fn push_bool(&mut self, val: u32, truth: bool) {
        let Some(state) = self.bool_state.get_mut(to_idx(val)) else { return };
        let next = if truth { 2 } else { 1 };
        if *state != next {
            self.bool_undo.push((val, *state));
            *state = next;
        }
    }

    fn lookup_bool(&self, val: u32) -> Option<bool> {
        let state = at_u8(&self.bool_state, to_idx(val));
        (state != 0).then_some(state == 2)
    }

    fn restore(&mut self, cp: Checkpoint) -> Result<(), SimplifyError> {
        self.rollback(cp).ok_or(SimplifyError::Refused { inst: 0, what: "inconsistent BCE fact rollback" })
    }

    // A partial rollback would leak facts across dominator scopes. On failure
    // the caller must discard the entire pass, including recorded rewrites.
    fn rollback(&mut self, cp: Checkpoint) -> Option<()> {
        if cp.rels > self.facts.len() || cp.bools > self.bool_undo.len() {
            return None;
        }
        while self.facts.len() > cp.rels {
            let fact = self.facts.pop()?;
            let key = pair_key(fact.a, fact.b);
            let link = self.pair_links.pop()?;
            if to_idx(link.fact_idx) != self.facts.len() {
                return None;
            }
            if link.prev == NONE {
                self.pairs.remove(&key);
            } else {
                self.pairs.insert(key, link.prev);
            }
            if fact.a != fact.b {
                self.unlink(fact.b)?;
            }
            self.unlink(fact.a)?;
        }
        while self.bool_undo.len() > cp.bools {
            let (val, old) = self.bool_undo.pop()?;
            *self.bool_state.get_mut(to_idx(val))? = old;
        }
        Some(())
    }
}

enum FactView<'a, A: Allocator> {
    Slice(&'a [RelFact]),
    Indexed(&'a ActiveFacts<'a, A>),
}

impl<A: Allocator> Copy for FactView<'_, A> {}
impl<A: Allocator> Clone for FactView<'_, A> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<A: Allocator> FactView<'_, A> {
    fn len(self) -> usize {
        match self {
            Self::Slice(s) => s.len(),
            Self::Indexed(t) => t.facts.len(),
        }
    }

    fn is_empty(self) -> bool {
        self.len() == 0
    }

    fn has_affine_bound(self, v: u32) -> bool {
        match self {
            Self::Slice(_) => true,
            Self::Indexed(t) => t.first.get(to_idx(v)).is_some_and(|first| first.affine != NONE),
        }
    }

    fn for_each_pair<T>(self, a: u32, b: u32, mut visit: impl FnMut(RelFact) -> Option<T>) -> Option<T> {
        // Deduplication bounds each pair to two orientations of IntCond::ALL.
        if let Self::Indexed(t) = self {
            let head = *t.pairs.get(&pair_key(a, b))?;
            return t.visit_links(head, &t.pair_links, 2 * IntCond::ALL.len(), visit);
        }
        self.for_each_incident(a, |f| {
            if (f.a == a && f.b == b) || (f.a == b && f.b == a) {
                visit(f)
            } else {
                None
            }
        })
    }

    fn for_each_incident<T>(self, v: u32, mut visit: impl FnMut(RelFact) -> Option<T>) -> Option<T> {
        match self {
            Self::Slice(s) => {
                for &f in s {
                    if f.a != v && f.b != v {
                        continue;
                    }
                    if let Some(hit) = visit(f) {
                        return Some(hit);
                    }
                }
                None
            }
            Self::Indexed(t) => t.visit_links(*t.head.get(to_idx(v))?, &t.links, CANDIDATES, visit),
        }
    }

    fn visit_candidates<T>(self, operand: u32, mut visit: impl FnMut(RelFact) -> Option<T>) -> Option<T> {
        match self {
            Self::Slice(s) => {
                for &f in s {
                    if let Some(hit) = visit(f) {
                        return Some(hit);
                    }
                }
                None
            }
            Self::Indexed(t) => {
                // Retain insertion order for small scopes. In large scopes also
                // consider recent facts about this operand beyond the prefix.
                for &f in t.facts.iter().take(CANDIDATES) {
                    #[cfg(test)]
                    t.work_ops.set(t.work_ops.get() + 1);
                    if let Some(hit) = visit(f) {
                        return Some(hit);
                    }
                }
                let mut id = *t.head.get(to_idx(operand))?;
                let mut recent = [0usize; CANDIDATES];
                let mut count = 0;
                while id != NONE && count < CANDIDATES {
                    let link = t.links.get(to_idx(id))?;
                    if to_idx(link.fact_idx) < CANDIDATES {
                        break;
                    }
                    *recent.get_mut(count)? = to_idx(link.fact_idx);
                    count += 1;
                    id = link.prev;
                }
                for &i in recent.iter().take(count).rev() {
                    #[cfg(test)]
                    t.work_ops.set(t.work_ops.get() + 1);
                    if let Some(hit) = visit(*t.facts.get(i)?) {
                        return Some(hit);
                    }
                }
                None
            }
        }
        None
    }
}

/// If `pred`'s terminating `Op::Br` along edge `ordinal` (`0` = then, `1` = else) targets `target`
/// and branches on an `Op::Icmp`, returns the implied [`RelFact`] along that specific edge.
fn edge_br_rel(view: &View<'_>, pred: u32, target: u32, ordinal: u32) -> Option<RelFact> {
    let (cv, then_b, else_b) = branch_operands(view, pred)?;
    if !((ordinal == 0 && then_b == target) || (ordinal == 1 && else_b == target)) {
        return None;
    }
    let (raw, flipped) = BoolMode::StrictI1.unwrap_bool_cond(view, cv);
    icmp_fact(view, raw, (ordinal == 0) ^ flipped)
}

fn branch_operands(view: &View<'_>, pred: u32) -> Option<(u32, u32, u32)> {
    let term = view.terminator(Block(pred));
    if view.op(term) != Op::Br {
        return None;
    }
    let at = to_idx(*view.data.get(term)?);
    let cv = *view.extra.get(at)?;
    let t_blk = *view.extra.get(at + 1)?;
    let t_argc = to_idx(*view.extra.get(at + 2)?);
    let e_blk = *view.extra.get(at + 3 + t_argc)?;
    Some((cv, t_blk, e_blk))
}

fn icmp_fact(view: &View<'_>, raw_cv: u32, eff_true: bool) -> Option<RelFact> {
    let cvi = to_idx(raw_cv);
    if cvi >= view.len() || view.op(cvi) != Op::Icmp {
        return None;
    }
    let cat = to_idx(*view.data.get(cvi)?);
    let cond = IntCond::from_word(*view.extra.get(cat)?)?;
    let a = *view.extra.get(cat + 1)?;
    let b = *view.extra.get(cat + 2)?;
    let implied = if eff_true { cond } else { cond.invert() };
    Some(RelFact { cond: implied, a, b })
}

/// If `pred`'s terminating `Op::Br` along edge `ordinal` (`0` = then, `1` = else) directly proves
/// `Ult(a, b)` (or `Ugt(b, a)`), returns `Some((a, b))`.
fn edge_br_ult(view: &View<'_>, pred: u32, target: u32, ordinal: u32) -> Option<(u32, u32)> {
    let f = edge_br_rel(view, pred, target, ordinal)?;
    match f.cond {
        IntCond::Ult => Some((f.a, f.b)),
        IntCond::Ugt => Some((f.b, f.a)),
        IntCond::Eq | IntCond::Ne | IntCond::Ule | IntCond::Uge
        | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
    }
}

#[derive(Clone, Copy)]
struct BranchFacts {
    cv: u32,
    truth: bool,
    raw: u32,
    raw_truth: bool,
    rel: Option<RelFact>,
}

// A natural loop's first entry also crosses its unique non-backedge guard.
fn unique_branch<A: Allocator>(view: &View<'_>, cfg: &CfgAnalysis<A>, b: u32) -> Option<BranchFacts> {
    if b == 0 {
        return None;
    }
    let mut entries = cfg.preds(b).iter().copied()
        .filter(|&p| !cfg.dom_settled || !cfg.dominates(b, p));
    let p = entries.next()?;
    if entries.next().is_some() {
        return None;
    }
    let (cv, then_b, else_b) = branch_operands(view, p)?;
    if then_b == else_b || (then_b != b && else_b != b) {
        return None;
    }
    let truth = then_b == b;
    let (raw, flipped) = BoolMode::StrictI1.unwrap_bool_cond(view, cv);
    let raw_truth = truth ^ flipped;
    let rel = icmp_fact(view, raw, raw_truth);
    Some(BranchFacts { cv, truth, raw, raw_truth, rel })
}

struct FactScopes<'a, A: Allocator> {
    active: ActiveFacts<'a, A>,
    edge_intersect_fact: GuardedVec<'a, Option<RelFact>>,
    branches: GuardedVec<'a, Option<BranchFacts>>,
    ranges: GuardedVec<'a, core::ops::Range<usize>>,
    derived: GuardedVec<'a, RelFact>,
    path: GuardedVec<'a, u32>,
}

impl<'a, A: Allocator + Copy> FactScopes<'a, A> {
    fn enter(&mut self, view: &View<'_>, b: usize, derived_limit: usize) -> Result<(), SimplifyError> {
        let invalid = || SimplifyError::Refused { inst: b, what: "invalid BCE block scope" };
        if let Some(f) = *self.edge_intersect_fact.get(b).ok_or_else(invalid)? {
            self.active.push_rel(view, f)?;
        }
        if let Some(edge) = *self.branches.get(b).ok_or_else(invalid)? {
            self.active.push_bool(edge.cv, edge.truth);
            if edge.raw != edge.cv {
                self.active.push_bool(edge.raw, edge.raw_truth);
            }
            if let Some(f) = edge.rel {
                self.active.push_rel(view, f)?;
            }
        }
        for i in self.ranges.get(b).ok_or_else(invalid)?.clone().take(derived_limit) {
            self.active.push_rel(view, *self.derived.get(i).ok_or_else(invalid)?)?;
        }
        Ok(())
    }

    // The DFS already holds the exit of idom(header). Replay only the missing
    // suffix. Bound speculative replay per parameter even for a long path or
    // a block with many assumptions or derived facts. The DFS itself is complete.
    fn push_path(
        &mut self,
        view: &View<'_>,
        cfg: &CfgAnalysis<A>,
        header: u32,
        mut blk: u32,
    ) -> Result<(), SimplifyError> {
        let parent = cfg.idom(header);
        while blk != parent && blk != NONE && self.path.len() < CANDIDATES {
            self.path.push(blk);
            let next = cfg.idom(blk);
            if next == blk {
                break;
            }
            blk = next;
        }
        let cp = self.active.checkpoint();
        let replay = (|| -> Result<(), SimplifyError> {
            while let Some(b) = self.path.pop() {
                self.enter(view, to_idx(b), CANDIDATES)?;
                for inst in view.block(Block(b)).rev().take(CANDIDATES) {
                    if view.op(inst) == Op::Assume {
                        extract_assume_facts(view, at_u32(view.data, inst), &mut self.active)?;
                    }
                }
            }
            Ok(())
        })();
        if replay.is_err() {
            self.path.clear();
            self.active.restore(cp)?;
        }
        replay
    }
}

struct BoundContext<'a, 'v, A: Allocator> {
    view: &'a View<'v>,
    cfg: &'a CfgInfo<'a, A>,
}

enum Proof {
    Proven,
    Unproven,
    Limit,
}

/// Iteratively checks whether `start_val <= target_param` (unsigned) is proven at `start_blk`
/// (taking into account dominating facts at `start_blk` plus optional `Br` edge fact
/// `start_edge_fact`) inside the natural loop headed by `loop_hdr`.
fn is_proven_ule<A: Allocator + Copy>(
    context: &BoundContext<'_, '_, A>,
    scopes: &mut FactScopes<'_, A>,
    loop_hdr: usize,
    start_blk: usize,
    start_edge_fact: Option<RelFact>,
    start_val: u32,
    target_param: u32,
) -> Result<Proof, SimplifyError> {
    let view = context.view;
    let cfg = context.cfg;
    const MAX_DEPTH: u8 = 6;
    const MAX_STEPS: usize = 32;

    let mut stack = [(start_blk, start_edge_fact, start_val, 0u8); MAX_STEPS];
    let mut sp = 1usize;
    // All proof exits (including replay errors) restore the caller's facts.
    let cp = scopes.active.checkpoint();
    let result = (|| -> Result<Proof, SimplifyError> {
        let mut current: Option<usize> = None;
        let mut steps: usize = 0;
        while sp > 0 {
            if steps >= MAX_STEPS {
                return Ok(Proof::Limit);
            }
            sp -= 1;
            steps += 1;
            let Some(&(blk, edge_fact, val, depth)) = stack.get(sp) else {
                return Ok(Proof::Limit);
            };
            if val == target_param {
                continue;
            }
            if current != Some(blk) {
                scopes.active.restore(cp)?;
                scopes.push_path(view, cfg.cfg, to_u32(loop_hdr), to_u32(blk))?;
                current = Some(blk);
            }
            let facts = FactView::Indexed(&scopes.active);
            if eval_fact_extra(view, cfg, facts, edge_fact, IntCond::Ule, val, target_param)
                == Some(true)
            {
                continue;
            }
            if depth >= MAX_DEPTH {
                return Ok(Proof::Limit);
            }
            let vi = to_idx(val);
            if vi >= view.len() {
                return Ok(Proof::Unproven);
            }
            // Downward step `Sub(base, k)` or `Add(base, -k)` (`k >= 1`): if `Flags::NUW` (on `Sub`
            // only) or `Uge(base, k)` holds at `blk` (including `edge_fact`), then `val < base`, so
            // proving `base <= target_param` proves `val < target_param` (and thus `val <= target_param`).
            if let Some((base, k, width, is_nuw)) = decompose_sub_or_add_neg_const(view, val) {
                if is_nuw || is_proven_uge_const(view, facts, edge_fact, base, k, width) {
                    if sp >= stack.len() {
                        return Ok(Proof::Limit);
                    }
                    if let Some(slot) = stack.get_mut(sp) {
                        *slot = (blk, edge_fact, base, depth + 1);
                        sp += 1;
                    }
                    continue;
                }
            }
            match bce_op(view.op(vi)) {
                BceOp::Select => {
                    let Some(&at_raw) = view.data.get(vi) else {
                        return Ok(Proof::Unproven);
                    };
                    let at = to_idx(at_raw);
                    let (Some(&cond_v), Some(&tv), Some(&fv)) =
                        (view.extra.get(at), view.extra.get(at + 1), view.extra.get(at + 2))
                    else {
                        return Ok(Proof::Unproven);
                    };
                    if sp + 2 > stack.len() {
                        return Ok(Proof::Limit);
                    }
                    let (t_ef, f_ef) = if edge_fact.is_none() {
                        let (raw_cv, flipped) = BoolMode::StrictI1.unwrap_bool_cond(view, cond_v);
                        let t = icmp_fact(view, raw_cv, !flipped);
                        let f = t.map(|fact| RelFact { cond: fact.cond.invert(), ..fact });
                        (t, f)
                    } else {
                        (edge_fact, edge_fact)
                    };
                    if let Some(slot) = stack.get_mut(sp) {
                        *slot = (blk, t_ef, tv, depth + 1);
                        sp += 1;
                    }
                    if let Some(slot) = stack.get_mut(sp) {
                        *slot = (blk, f_ef, fv, depth + 1);
                        sp += 1;
                    }
                }
                BceOp::Umin | BceOp::And => {
                    let Some(&at_raw) = view.data.get(vi) else {
                        return Ok(Proof::Unproven);
                    };
                    let at = to_idx(at_raw);
                    let (Some(&l), Some(&r)) = (view.extra.get(at), view.extra.get(at + 1)) else {
                        return Ok(Proof::Unproven);
                    };
                    let ok = l == target_param
                        || r == target_param
                        || eval_fact_extra(view, cfg, facts, edge_fact, IntCond::Ule, l, target_param)
                            == Some(true)
                        || eval_fact_extra(view, cfg, facts, edge_fact, IntCond::Ule, r, target_param)
                            == Some(true);
                    if !ok {
                        return Ok(Proof::Unproven);
                    }
                }
                BceOp::UsubSat => {
                    let Some(&at_raw) = view.data.get(vi) else {
                        return Ok(Proof::Unproven);
                    };
                    let at = to_idx(at_raw);
                    let Some(&l) = view.extra.get(at) else {
                        return Ok(Proof::Unproven);
                    };
                    if sp >= stack.len() {
                        return Ok(Proof::Limit);
                    }
                    if let Some(slot) = stack.get_mut(sp) {
                        *slot = (blk, edge_fact, l, depth + 1);
                        sp += 1;
                    }
                }
                BceOp::Lshr => {
                    let Some(&at_raw) = view.data.get(vi) else {
                        return Ok(Proof::Unproven);
                    };
                    let at = to_idx(at_raw);
                    let (Some(&l), Some(&r)) = (view.extra.get(at), view.extra.get(at + 1)) else {
                        return Ok(Proof::Unproven);
                    };
                    let ty = Ty(at_u16(view.tys, vi));
                    let bits = ty.bits(view.head.ptr_bits);
                    if sp >= stack.len() {
                        return Ok(Proof::Limit);
                    }
                    if !const_int(view, to_idx(r)).is_some_and(|(k, _)| k < u128::from(bits)) {
                        return Ok(Proof::Unproven);
                    }
                    if let Some(slot) = stack.get_mut(sp) {
                        *slot = (blk, edge_fact, l, depth + 1);
                        sp += 1;
                    }
                }
                BceOp::Param => {
                    let m_u32 = at_u32(cfg.inst_block, vi);
                    let m = to_idx(m_u32);
                    let hdr_u32 = to_u32(loop_hdr);
                    if m == loop_hdr || !cfg.cfg.dominates(hdr_u32, m_u32) {
                        return Ok(Proof::Unproven);
                    }
                    let m_params = view.params(Block(m_u32));
                    if vi < m_params.start || vi >= m_params.end {
                        return Ok(Proof::Unproven);
                    }
                    let param_pos = vi - m_params.start;
                    let mps = cfg.cfg.preds(m_u32);
                    if mps.is_empty() {
                        return Ok(Proof::Unproven);
                    }
                    let mut pushed_any = false;
                    let mut ok = true;
                    let mut exhausted = false;
                    for &mp_u32 in mps {
                        let mp = to_idx(mp_u32);
                        if !cfg.cfg.dominates(hdr_u32, mp_u32) {
                            ok = false;
                            break;
                        }
                        let term = view.terminator(Block(mp_u32));
                        each(view, term, |item| {
                            if !ok {
                                return;
                            }
                            let Item::Edge(edge) = item else { return };
                            if to_idx(edge.block) == m {
                                if let Some((astart, _)) = edge.args.filter(|&(_, argc)| param_pos < argc) {
                                    let arg = at_u32(view.extra, astart + param_pos);
                                    let mp_ef = edge_br_rel(view, mp_u32, to_u32(m), edge.ordinal);
                                    if let Some(slot) = stack.get_mut(sp) {
                                        *slot = (mp, mp_ef, arg, depth + 1);
                                        sp += 1;
                                        pushed_any = true;
                                    } else {
                                        exhausted = true;
                                        ok = false;
                                    }
                                } else {
                                    ok = false;
                                }
                            }
                        });
                        if !ok {
                            break;
                        }
                    }
                    if exhausted {
                        return Ok(Proof::Limit);
                    }
                    if !ok || !pushed_any {
                        return Ok(Proof::Unproven);
                    }
                }
                BceOp::Sub | BceOp::Add | BceOp::Udiv | BceOp::Zext | BceOp::Urem | BceOp::Iconst | BceOp::IconstWide | BceOp::Or
                | BceOp::Icmp
                | BceOp::Other => return Ok(Proof::Unproven),
            }
        }
        Ok(Proof::Proven)
    })();
    scopes.active.restore(cp)?;
    result
}

/// Checks whether `cond(init_v, bound)` (`cond` is `Ult` or `Ule`) is proven on an entry edge
/// whose predecessor facts are `facts` plus optional branch edge fact `ef`.
fn entry_edge_proves_bound<A: Allocator>(
    context: &BoundContext<'_, '_, A>,
    facts: FactView<'_, A>,
    ef: Option<RelFact>,
    cond: IntCond,
    init_v: u32,
    bound: u32,
    width: u32,
) -> bool {
    let view = context.view;
    let cfg = context.cfg;
    if cond == IntCond::Ule && init_v == bound {
        return true;
    }
    if eval_fact_extra(view, cfg, facts, ef, cond, init_v, bound) == Some(true) {
        return true;
    }
    if cond == IntCond::Ule
        && decompose_usub_sat_const(view, init_v).is_some_and(|(base, _)| base == bound)
    {
        return true;
    }
    // 1-step transitivity through `Sub(bound, k)` / `Add(bound, -k)` / `UsubSat(bound, k)`:
    // `init_v <= bound - k` with `bound >= k >= 1` proves `Ult(init_v, bound)`.
    facts.find_incident(init_v, ef, |rel, lim| {
        if !matches!(rel, IntCond::Ult | IntCond::Ule | IntCond::Eq) {
            return None;
        }
        if let Some((base, k, w, is_nuw)) = decompose_sub_or_add_neg_const(view, lim) {
            if base == bound && w == width
                && (is_nuw || is_proven_uge_const(view, facts, ef, bound, k, w))
            {
                return Some(());
            }
        }
        let (base, k) = decompose_usub_sat_const(view, lim)?;
        (base == bound && (cond == IntCond::Ule
            || (k >= 1 && is_proven_uge_const(view, facts, ef, bound, 1, width))))
            .then_some(())
    }).is_some()
}

/// Extracts relational (`RelFact`) and boolean facts promised by an `Op::Assume(cond_val)`
/// instruction, unpacking up to 8 `Op::And` conjuncts and unwrapping boolean wrappers (`Not`,
/// `Xor(_, 1)`, `Icmp(Eq|Ne, zext(i1), 0|1)`, `Freeze`) so `core::hint::assert_unchecked` and
/// slice/pattern/NonNull assumes flow directly into BCE.
fn extract_assume_facts<A: Allocator>(
    view: &View<'_>,
    cond_val: u32,
    active: &mut ActiveFacts<'_, A>,
) -> Result<(), SimplifyError> {
    let len = view.len();
    let mut work = [(NONE, true); 8];
    let mut sp = 1usize;
    set_at(&mut work, 0, (cond_val, true));

    let mut steps = 0usize;
    while sp > 0 && steps < 16 {
        steps += 1;
        sp -= 1;
        let (cv, is_true) = work.get(sp).copied().unwrap_or((NONE, true));
        if cv == NONE {
            continue;
        }
        active.push_bool(cv, is_true);
        let (raw_cv, flipped) = BoolMode::StrictI1.unwrap_bool_cond(view, cv);
        let eff_true = is_true ^ flipped;
        if raw_cv != cv {
            active.push_bool(raw_cv, eff_true);
        }
        let cvi = to_idx(raw_cv);
        if cvi >= len {
            continue;
        }
        if view.op(cvi) == Op::Freeze {
            set_at(&mut work, sp, (at_u32(view.data, cvi), eff_true));
            sp += 1;
            continue;
        }
        match bce_op(view.op(cvi)) {
            BceOp::And if eff_true => {
                let pos = to_idx(at_u32(view.data, cvi));
                let lhs = at_u32(view.extra, pos);
                let rhs = at_u32(view.extra, pos + 1);
                if sp < work.len() {
                    set_at(&mut work, sp, (lhs, true));
                    sp += 1;
                }
                if sp < work.len() {
                    set_at(&mut work, sp, (rhs, true));
                    sp += 1;
                }
            }
            BceOp::Or if !eff_true => {
                let pos = to_idx(at_u32(view.data, cvi));
                let lhs = at_u32(view.extra, pos);
                let rhs = at_u32(view.extra, pos + 1);
                if sp < work.len() {
                    set_at(&mut work, sp, (lhs, false));
                    sp += 1;
                }
                if sp < work.len() {
                    set_at(&mut work, sp, (rhs, false));
                    sp += 1;
                }
            }
            BceOp::Icmp => {
                if let Some(fact) = icmp_fact(view, raw_cv, eff_true) {
                    active.push_rel(view, fact)?;
                }
            }
            BceOp::Sub | BceOp::Add | BceOp::Lshr | BceOp::Udiv | BceOp::And | BceOp::Zext | BceOp::Urem | BceOp::Iconst
            | BceOp::IconstWide | BceOp::Select | BceOp::Param | BceOp::Umin | BceOp::UsubSat | BceOp::Or
            | BceOp::Other => {}
        }
    }
    Ok(())
}

/// Refines a [`ValFact`] for scalar integer `val` of bit width `width` using constant-bound
/// [`RelFact`]s from dominating branches and `Op::Assume` instructions.
fn refine_val_fact_from_rels<A: Allocator>(
    view: &View<'_>,
    base: ValFact,
    val: u32,
    width: u32,
    facts: FactView<'_, A>,
) -> ValFact {
    let wmask = width_mask(width);
    if wmask == 0 {
        return base;
    }
    let mut acc = base;
    let _: Option<()> = facts.find_const(view, val, width, None, |rel, c| {
        if let Some(rf) = constant_refinement(rel, c & wmask, width) {
            acc = acc.refine(rf, wmask);
        }
        None
    });
    acc
}

/// Evaluates `icmp(cond, a, b)` at `block` by combining [`ValueInfo`] (`KnownBits`, unsigned
/// `ConstRange`, dominator branch refinements) with active `Op::Assume`/branch `RelFact`s.
fn eval_icmp_with_value_info<A: Allocator>(
    view: &View<'_>,
    value_info: &ValueInfo<'_>,
    block: Block,
    facts: FactView<'_, A>,
    cond: IntCond,
    a: u32,
    b: u32,
) -> Option<bool> {
    let ai = to_idx(a);
    let bi = to_idx(b);
    if let Some(res) = value_info.eval_icmp(block, cond, ai, bi) {
        return Some(res);
    }
    if facts.is_empty() {
        return None;
    }
    let ty_a = Ty(at_u16(view.tys, ai));
    let ty_b = Ty(at_u16(view.tys, bi));
    if ty_a != ty_b {
        return None;
    }
    let width = scalar_int_width(ty_a, view.head.ptr_bits);
    if width == 0 {
        return None;
    }
    let fa0 = value_info.fact_at(block, ai);
    let fb0 = value_info.fact_at(block, bi);
    let fa = refine_val_fact_from_rels(view, fa0, a, width, facts);
    let fb = refine_val_fact_from_rels(view, fb0, b, width, facts);
    if fa != fa0 || fb != fb0 {
        return eval_icmp_facts(cond, width, fa, fb);
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EdgeRhs {
    Param(usize),
    Inv(u32),
}

#[derive(Clone, Copy)]
struct IcmpRewrite {
    cond: IntCond,
    bound: u32,
    bound_ty: Ty,
    zero_val: Option<u32>,
}

#[derive(Clone, Copy)]
struct ThreadTarget {
    param_pos: usize,
    cond: Option<(IntCond, u128, u32)>, // None => direct `i1` param
    br_inst: usize,
    m_params_start: usize,
    m_params_len: usize,
}

// Inductive upper-bound (`Ult` and `Ule`) loop-parameter invariants — covers both monotone
// binary-search bounds (`hi` updated to `mid` / `hi`) AND downward-counting IVs (`j -= step`
// guarded by `j >= step` / `j > 0` / `j != 0` / `NUW`, e.g. insertion sort & downward scans):
// If every back-edge `(bp -> H)` passes a value proven `<= p` (unsigned, no underflow), and
// every entry edge `(pre -> H)` proves `Ult(j_init, bound)` (or `Ule(j_init, bound)`) for a
// loop-invariant `bound` strictly dominating `H`, then `Ult(p, bound)` (or `Ule(p, bound)`)
// holds at `H` and throughout every block dominated by `H` (including post-loop exit blocks!).
fn derive_header<A: Allocator + Copy>(
    view: View<'_>,
    cfg: &CfgInfo<'_, A>,
    scopes: &mut FactScopes<'_, A>,
    entry_edges: &mut GuardedVec<'_, (u32, u32, u32)>,
    h_u32: u32,
) -> Result<(), SimplifyError> {
    let context = BoundContext { view: &view, cfg };
    let h = to_idx(h_u32);
    let len = view.len();
    let cfg_analysis = cfg.cfg;
    let inst_block = cfg.inst_block;
    let h_params = view.params(Block(h_u32));
    if h_params.is_empty() {
        return Ok(());
    }
    let ps = cfg_analysis.preds(h_u32);
    let mut entry_count: usize = 0;
    let mut back_count: usize = 0;
    for &p_u32 in ps {
        if cfg_analysis.dominates(h_u32, p_u32) {
            back_count += 1;
        } else {
            entry_count += 1;
        }
    }
    if entry_count == 0 || back_count == 0 {
        return Ok(());
    }
    let start = scopes.derived.len();
    for pos in 0..h_params.len() {
        let p_idx = h_params.start + pos;
        let p_inst = to_u32(p_idx);
        let p_ty = Ty(at_u16(view.tys, p_idx));
        if !p_ty.is_scalar() || !p_ty.is_int() {
            continue;
        }
        let p_width = p_ty.bits(view.head.ptr_bits);
        if p_width == 0 || p_width > 128 {
            continue;
        }
        // 1. Verify EVERY back-edge into `H` passes a value proven `<= p_inst` unsigned.
        let mut all_back_ok = true;
        let mut saw_back_edge = false;
        for &bp_u32 in ps {
            let bpi = to_idx(bp_u32);
            if !cfg_analysis.dominates(h_u32, bp_u32) {
                continue;
            }
            let bterm = view.terminator(Block(bp_u32));
            let mut proof_status = Ok(());
            each(&view, bterm, |item| {
                if !all_back_ok || proof_status.is_err() {
                    return;
                }
                let Item::Edge(edge) = item else { return };
                if edge.block == h_u32 {
                    saw_back_edge = true;
                    if let Some((astart, _)) = edge.args.filter(|&(_, argc)| pos < argc) {
                        let arg = at_u32(view.extra, astart + pos);
                        let ef = edge_br_rel(&view, bp_u32, h_u32, edge.ordinal);
                        let proven = is_proven_ule(
                            &context,
                            scopes,
                            h,
                            bpi,
                            ef,
                            arg,
                            p_inst,
                        );
                        match proven {
                            Ok(Proof::Proven) => {}
                            Ok(Proof::Unproven | Proof::Limit) => all_back_ok = false,
                            Err(err) => proof_status = Err(err),
                        }
                    } else {
                        all_back_ok = false;
                    }
                }
            });
            proof_status?;
            if !all_back_ok {
                break;
            }
        }
        if !all_back_ok || !saw_back_edge {
            continue;
        }
        // 2. Collect every entry edge `(pre_u32, ordinal, init_v)` into `H` at `pos`.
        entry_edges.clear();
        let mut entries_ok = true;
        for &pre_u32 in ps {
            if cfg_analysis.dominates(h_u32, pre_u32) {
                continue;
            }
            let pterm = view.terminator(Block(pre_u32));
            each(&view, pterm, |item| {
                if !entries_ok {
                    return;
                }
                let Item::Edge(edge) = item else { return };
                if edge.block == h_u32 {
                    if let Some((astart, _)) = edge.args.filter(|&(_, argc)| pos < argc) {
                        let arg = at_u32(view.extra, astart + pos);
                        entry_edges.push((pre_u32, edge.ordinal, arg));
                    } else {
                        entries_ok = false;
                    }
                }
            });
            if !entries_ok {
                break;
            }
        }
        if !entries_ok {
            continue;
        }
        let Some(&(pre_0, ord_0, init_0)) = entry_edges.first() else {
            continue;
        };
        // 3. Collect candidate `(Ult|Ule, bound)` invariants from entry edge 0, filtering
        //    to loop-invariant `bound` values that strictly dominate `H`.
        let mut cands = [(IntCond::Ule, 0u32); CANDIDATES];
        let mut clen: usize = 0;
        let mut add_cand = |cond: IntCond, bound: u32| {
            if bound == p_inst || to_idx(bound) >= len {
                return;
            }
            if Ty(at_u16(view.tys, to_idx(bound))) != p_ty {
                return;
            }
            if !cfg_analysis.strictly_dominates(
                at_u32(inst_block, to_idx(bound)),
                h_u32,
            ) {
                return;
            }
            for slot in cands.iter_mut().take(clen) {
                if slot.1 == bound {
                    if slot.0 == IntCond::Ule && cond == IntCond::Ult {
                        slot.0 = IntCond::Ult;
                    }
                    return;
                }
            }
            if let Some(slot) = cands.get_mut(clen) {
                *slot = (cond, bound);
                clen += 1;
            }
        };

        let cp = scopes.active.checkpoint();
        scopes.push_path(&view, cfg_analysis, h_u32, pre_0)?;
        let facts_0 = FactView::Indexed(&scopes.active);
        let ef_0 = edge_br_rel(&view, pre_0, h_u32, ord_0);

        // Direct upper bound `p_inst <= init_0`.
        add_cand(IntCond::Ule, init_0);

        // Structural shapes for `init_0`: `Sub(bound, k)` / `Add(bound, -k)` / `UsubSat(bound, k)`.
        if let Some((base, k, w, is_nuw)) = decompose_sub_or_add_neg_const(&view, init_0) {
            if w == p_width && (is_nuw || is_proven_uge_const(&view, facts_0, ef_0, base, k, w)) {
                add_cand(IntCond::Ult, base);
            }
        }
        if let Some((base, k)) = decompose_usub_sat_const(&view, init_0) {
            if k >= 1 && is_proven_uge_const(&view, facts_0, ef_0, base, 1, p_width) {
                add_cand(IntCond::Ult, base);
            } else {
                add_cand(IntCond::Ule, base);
            }
        }
        if let Some((_, hi)) = decompose_midpoint(&view, init_0) {
            if eval_fact_extra(&view, cfg, facts_0, ef_0, IntCond::Ult, init_0, hi)
                == Some(true)
            {
                add_cand(IntCond::Ult, hi);
            }
            // The candidate cap makes insertion order observable at both scans.
            let mut collect_outer = |f: RelFact| {
                let (rel, ob) = f.oriented(hi)?;
                if matches!(rel, IntCond::Ule | IntCond::Ult | IntCond::Eq)
                    && eval_fact_extra(&view, cfg, facts_0, ef_0, IntCond::Ult, init_0, ob)
                        == Some(true)
                {
                    add_cand(IntCond::Ult, ob);
                }
                None::<()>
            };
            let _ = facts_0.visit_candidates(hi, &mut collect_outer).or_else(|| ef_0.and_then(collect_outer));
        }

        // Fact-derived upper bounds on `init_0` (including `init_0 <= bound - k`,
        // 1-hop transitivity `init_0 < hi && hi <= len`, constants, and affine offsets).
        let init_is_const = const_int(&view, to_idx(init_0)).is_some();
        let mut collect = |f: RelFact| {
            let direct_rel = f.oriented(init_0).and_then(|(rel, mid)| {
                if rel == IntCond::Ult {
                    Some((rel, mid))
                } else if matches!(rel, IntCond::Ule | IntCond::Eq) {
                    Some((IntCond::Ule, mid))
                } else {
                    None
                }
            });
            if let Some((rcond, mid)) = direct_rel {
                add_cand(rcond, mid);
                if let Some((outer, k, w, is_nuw)) = decompose_sub_or_add_neg_const(&view, mid) {
                    if w == p_width
                        && (is_nuw || is_proven_uge_const(&view, facts_0, ef_0, outer, k, w))
                    {
                        add_cand(IntCond::Ult, outer);
                    }
                }
                if let Some((outer, k)) = decompose_usub_sat_const(&view, mid) {
                    if k >= 1
                        && is_proven_uge_const(&view, facts_0, ef_0, outer, 1, p_width)
                    {
                        add_cand(IntCond::Ult, outer);
                    } else {
                        add_cand(IntCond::Ule, outer);
                    }
                }
                // 1-hop transitivity (e.g. `i < hi` and `hi <= len` => `Ult(j, len)`).
                if facts_0.len() <= 64 {
                    let mut collect_hop = |hop: RelFact| {
                        let (rel, outer) = hop.oriented(mid)?;
                        if matches!(rel, IntCond::Ult | IntCond::Ule | IntCond::Eq) {
                            let combined = if rcond == IntCond::Ult || rel == IntCond::Ult {
                                IntCond::Ult
                            } else {
                                IntCond::Ule
                            };
                            add_cand(combined, outer);
                        }
                        None::<()>
                    };
                    let _ = facts_0.visit_candidates(mid, &mut collect_hop).or_else(|| ef_0.and_then(collect_hop));
                }
            } else if init_is_const {
                if eval_fact_extra(&view, cfg, facts_0, ef_0, IntCond::Ult, init_0, f.a)
                    == Some(true)
                {
                    add_cand(IntCond::Ult, f.a);
                }
                if eval_fact_extra(&view, cfg, facts_0, ef_0, IntCond::Ult, init_0, f.b)
                    == Some(true)
                {
                    add_cand(IntCond::Ult, f.b);
                }
            } else {
                // Affine `init_0 = base + c` with `base < outer - k` or `base < UsubSat(outer, k)`.
                for side in [f.a, f.b] {
                    let outer = decompose_sub_const(&view, side)
                        .map(|(o, _)| o)
                        .or_else(|| decompose_usub_sat_const(&view, side).map(|(o, _)| o));
                    let Some(ob) = outer else { continue };
                    if eval_fact_extra(&view, cfg, facts_0, ef_0, IntCond::Ult, init_0, ob)
                        == Some(true)
                    {
                        add_cand(IntCond::Ult, ob);
                    }
                }
            }
            None::<()>
        };
        // Constants and affine offsets can introduce candidates unrelated to init_0.
        let _ = facts_0.visit_candidates(init_0, &mut collect).or_else(|| ef_0.and_then(collect));
        scopes.active.restore(cp)?;

        // Verify each candidate on every remaining entry, weakening < to <= if needed.
        for &(orig_cond, bound) in cands.iter().take(clen) {
            let mut cond = orig_cond;
            let mut all_entries_ok = true;
            for &(pre_e, ord_e, init_e) in entry_edges.iter().skip(1) {
                scopes.push_path(&view, cfg_analysis, h_u32, pre_e)?;
                let facts_e = FactView::Indexed(&scopes.active);
                let ef_e = edge_br_rel(&view, pre_e, h_u32, ord_e);
                let proves = |c| entry_edge_proves_bound(
                    &context, facts_e, ef_e, c, init_e, bound, p_width,
                );
                if !proves(cond) {
                    if cond == IntCond::Ult && proves(IntCond::Ule) {
                        cond = IntCond::Ule;
                    } else {
                        all_entries_ok = false;
                    }
                }
                scopes.active.restore(cp)?;
                if !all_entries_ok {
                    break;
                }
            }
            if all_entries_ok {
                scopes.derived.push(RelFact { cond, a: p_inst, b: bound });
            }
        }
        *scopes.ranges.get_mut(h).ok_or(SimplifyError::Refused {
            inst: h, what: "invalid BCE block index",
        })? = start..scopes.derived.len();
    }
    Ok(())
}

/// Eliminates redundant bounds checks and dominating comparisons implied by dominating branches,
/// `Op::Assume` semantic invariants, and [`ValueInfo`] abstract ranges/known-bits.
pub fn eliminate_redundant_checks<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<BceOutput<A>, SimplifyError> {
    #[cfg(test)]
    {
        eliminate_impl(view, alloc, &mut 0)
    }
    #[cfg(not(test))]
    {
        eliminate_impl(view, alloc)
    }
}

#[cfg(test)]
fn eliminate_redundant_checks_with_work<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<(BceOutput<A>, usize), SimplifyError> {
    let mut work: usize = 0;
    let output = eliminate_impl(view, alloc, &mut work)?;
    Ok((output, work))
}

fn eliminate_impl<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
    #[cfg(test)] work: &mut usize,
) -> Result<BceOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    // Relational facts, structural bounds and threaded edge arguments all
    // identify values by instruction alone. Uninit can change at each use,
    // and entry parameters can change on resume even under the same dominator.
    if blocks == 0
        || view.ops.contains(&Op::Suspend.to_byte())
        || view.ops.contains(&Op::Uninit.to_byte())
    {
        return Ok(BceOutput { func: view.to_func_in(alloc), stats: BceStats::default() });
    }

    // Build instruction-to-block ownership, canonical CFG/dominator analysis, and `ValueInfo`.
    let mut inst_block = scratch_filled(len, 0u32, wave_alloc);
    for b in 0..blocks {
        let b32 = to_u32(b);
        for inst in view.block(Block(b32)) {
            set_at(&mut inst_block, inst, b32);
        }
    }

    let cfg_analysis = CfgAnalysis::build(&view, alloc);
    let dom_converged = cfg_analysis.dom_settled;
    let cfg = CfgInfo {
        cfg: &cfg_analysis,
        inst_block: &inst_block,
    };

    let mut edge_intersect_fact = scratch_filled(blocks, None, wave_alloc);
    let mut branches = scratch_filled(blocks, None, wave_alloc);
    // Edge-intersection `Ult(p_a, p_b | inv_b)` on block parameters (covers rotated do-while loops
    // like `if 0 < len { do { ... } while lo < hi; }` and `if 1 < len { do { ... } while i < len; }`
    // where every incoming edge is guarded by `Ult`).
    for &h_u32 in cfg_analysis.rpo.iter() {
        let h = to_idx(h_u32);
        *branches.get_mut(h).ok_or(SimplifyError::Refused {
            inst: h, what: "invalid BCE block index",
        })? = unique_branch(&view, &cfg_analysis, h_u32);
        if h == 0 {
            continue;
        }
        let h_params = view.params(Block(h_u32));
        if h_params.is_empty() {
            continue;
        }
        let ps = cfg_analysis.preds(h_u32);
        if ps.is_empty() {
            continue;
        }
        let mut cand: Option<(usize, EdgeRhs)> = None;
        let mut saw_edge = false;
        let mut all_ok = true;
        for &p_u32 in ps {
            let term = view.terminator(Block(p_u32));
            each(&view, term, |item| {
                if !all_ok {
                    return;
                }
                let Item::Edge(edge) = item else { return };
                if edge.block == h_u32 {
                    saw_edge = true;
                    let Some((astart, argc)) = edge.args else {
                        all_ok = false;
                        return;
                    };
                    if argc != h_params.len() {
                        all_ok = false;
                        return;
                    }
                    let Some((lhs, rhs)) = edge_br_ult(&view, p_u32, h_u32, edge.ordinal) else {
                        all_ok = false;
                        return;
                    };
                    if let Some((pa, erhs)) = cand {
                        let a_arg = at_u32(view.extra, astart + pa);
                        let rhs_ok = match erhs {
                            EdgeRhs::Param(pb) => at_u32(view.extra, astart + pb) == rhs,
                            EdgeRhs::Inv(iv) => iv == rhs,
                        };
                        if a_arg != lhs || !rhs_ok {
                            all_ok = false;
                        }
                    } else {
                        let mut pos_a = None;
                        let mut pos_b = None;
                        for k in 0..argc {
                            let arg = at_u32(view.extra, astart + k);
                            if arg == lhs && pos_a.is_none() {
                                pos_a = Some(k);
                            }
                            if arg == rhs && pos_b.is_none() {
                                pos_b = Some(k);
                            }
                        }
                        if let Some(pa) = pos_a {
                            if let Some(pb) = pos_b.filter(|&pb| pa != pb) {
                                cand = Some((pa, EdgeRhs::Param(pb)));
                            } else if to_idx(rhs) < len
                                && cfg_analysis.strictly_dominates(
                                    at_u32(&inst_block, to_idx(rhs)),
                                    h_u32,
                                )
                            {
                                cand = Some((pa, EdgeRhs::Inv(rhs)));
                            } else {
                                all_ok = false;
                            }
                        } else {
                            all_ok = false;
                        }
                    }
                }
            });
            if !all_ok {
                break;
            }
        }
        if let Some((pa, erhs)) = cand.filter(|_| all_ok && saw_edge) {
            let rhs_val = match erhs {
                EdgeRhs::Param(pb) => to_u32(h_params.start + pb),
                EdgeRhs::Inv(iv) => iv,
            };
            *edge_intersect_fact.get_mut(h).ok_or(SimplifyError::Refused {
                inst: h, what: "invalid BCE block index",
            })? = Some(RelFact {
                cond: IntCond::Ult,
                a: to_u32(h_params.start + pa),
                b: rhs_val,
            });
        }
    }

    // Fold comparisons, overflow flags and branches whose truth is statically implied,
    // and rewrite masked bounds checks (`Ult(x & (len - 1), len)` -> `Ne(len, 0)`) into
    // loop-invariant zero checks on `len`!
    let mut folded_const = scratch_filled(len, None::<bool>, wave_alloc);
    let mut rewritten_icmp = scratch_filled(len, None::<IcmpRewrite>, wave_alloc);
    let mut eliminated = 0u32;

    BrandedAlloc::scope(alloc, |balloc| -> Result<(), SimplifyError> {
        let value_info = LinearGuard::new(ValueInfo::analyze(view, balloc), |v| v.free(balloc));
        let mut scopes = FactScopes {
            active: ActiveFacts::new(len, alloc, wave_alloc),
            edge_intersect_fact,
            branches,
            ranges: scratch_filled(blocks, 0usize..0usize, wave_alloc),
            derived: scratch_vec(0, wave_alloc),
            path: scratch_vec(0, wave_alloc),
        };
        let mut entry_edges = scratch_vec(0, wave_alloc);
        // The first zero of each type dominates all later uses in entry and all
        // reachable non-entry blocks. Cache absence as well as presence.
        let mut entry_zero: Map<u16, u32, FixedState, A> =
            Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        for inst in view.block(Block(0)) {
            if view.op(inst) == Op::Iconst && at_u8(view.flags, inst) == 0 && at_u32(view.data, inst) == 0 {
                entry_zero.entry(at_u16(view.tys, inst)).or_insert(to_u32(inst));
            }
        }
        let mut fold_block = |b_u32: u32, active: &mut ActiveFacts<'_, A>| -> Result<(), SimplifyError> {
            let b = to_idx(b_u32);
            let blk = Block(b_u32);
            let b_reachable = cfg_analysis.is_reachable(b_u32);
            for inst in view.block(blk) {
                let op = view.op(inst);
                if op == Op::Assume {
                    extract_assume_facts(&view, at_u32(view.data, inst), active)?;
                    continue;
                }
                let b_facts = FactView::Indexed(&*active);
                if op == Op::Icmp {
                    let cat = to_idx(at_u32(view.data, inst));
                    if let Some(cond) = IntCond::from_word(at_u32(view.extra, cat)) {
                        let a = at_u32(view.extra, cat + 1);
                        let bv = at_u32(view.extra, cat + 2);
                        let decided = eval_fact_extra(&view, &cfg, b_facts, None, cond, a, bv).or_else(|| {
                            b_reachable
                                .then(|| {
                                    eval_icmp_with_value_info(&view, &value_info, blk, b_facts, cond, a, bv)
                                })
                                .flatten()
                        });
                        if let Some(res) = decided {
                            set_at(&mut folded_const, inst, Some(res));
                            eliminated += 1;
                        } else if b_reachable {
                            let oriented = match cond {
                                IntCond::Ult => Some((a, bv, IntCond::Ne)),
                                IntCond::Uge => Some((a, bv, IntCond::Eq)),
                                IntCond::Ugt => Some((bv, a, IntCond::Ne)),
                                IntCond::Ule => Some((bv, a, IntCond::Eq)),
                                IntCond::Eq | IntCond::Ne | IntCond::Slt | IntCond::Sle
                                | IntCond::Sgt | IntCond::Sge => None,
                            };
                            let Some((val, bound, new_cond)) = oriented else { continue };
                            if masked_by_len_minus_one(&view, &cfg, val, bound)
                                == BoundMaskProof::IfLenNonZero
                            {
                                let bi = to_idx(bound);
                                let bound_ty = Ty(at_u16(view.tys, bi));
                                if bound_ty.is_scalar() && bound_ty.is_int() {
                                    let zero_val = entry_zero.get(&bound_ty.0).copied()
                                        .filter(|&zero| b != 0 || to_idx(zero) < inst);
                                    set_at(
                                        &mut rewritten_icmp,
                                        inst,
                                        Some(IcmpRewrite {
                                            cond: new_cond,
                                            bound,
                                            bound_ty,
                                            zero_val,
                                        }),
                                    );
                                    eliminated += 1;
                                }
                            }
                        }
                    }
                } else if op == Op::Project && b_reachable {
                    let Some((pop, width, a, rhs)) = value_info.overflow_operands(inst) else {
                        continue;
                    };
                    // Only assumptions preceding this projection are active in this block.
                    let operand = |val| {
                        let base = value_info.fact_at(blk, to_idx(val));
                        refine_val_fact_from_rels(&view, base, val, width, b_facts)
                    };
                    if let Some(ov) = eval_overflow_flag(pop, width, operand(a), operand(rhs)) {
                        set_at(&mut folded_const, inst, Some(ov));
                        eliminated += 1;
                    }
                } else if op == Op::Br {
                    let at = to_idx(at_u32(view.data, inst));
                    let cv = at_u32(view.extra, at);
                    let folded_cv = folded_const.get(to_idx(cv)).copied().flatten().or_else(|| {
                        let (raw_cv, flipped) = BoolMode::StrictI1.unwrap_bool_cond(&view, cv);
                        if raw_cv != cv {
                            folded_const
                                .get(to_idx(raw_cv))
                                .copied()
                                .flatten()
                                .map(|r| r ^ flipped)
                        } else {
                            None
                        }
                    });
                    if let Some(res) = folded_cv
                        .or_else(|| active.lookup_bool(cv))
                        .or_else(|| {
                            b_reachable
                                .then(|| value_info.fact_at(blk, to_idx(cv)).is_constant().map(|c| (c & 1) != 0))
                                .flatten()
                        })
                    {
                        set_at(&mut folded_const, inst, Some(res));
                        eliminated += 1;
                    }
                }
            }
            Ok(())
        };

        let mut stack = scratch_vec(0, wave_alloc);
        stack.push(DfsEvent::Enter(0));
        while let Some(event) = stack.pop() {
            match event {
                DfsEvent::Enter(b) => {
                    let cp_entry = scopes.active.checkpoint();
                    if dom_converged && blocks <= 4096 && b != 0 {
                        derive_header(view, &cfg, &mut scopes, &mut entry_edges, b)?;
                    }
                    scopes.enter(&view, to_idx(b), usize::MAX)?;
                    fold_block(b, &mut scopes.active)?;
                    stack.push(DfsEvent::Exit(cp_entry));
                    for &child in cfg_analysis.dom_children(b).iter().rev() {
                        stack.push(DfsEvent::Enter(child));
                    }
                }
                DfsEvent::Exit(cp_entry) => scopes.active.restore(cp_entry)?,
            }
        }
        for b in 0..blocks {
            if !cfg_analysis.is_reachable(to_u32(b)) {
                let cp = scopes.active.checkpoint();
                fold_block(to_u32(b), &mut scopes.active)?;
                scopes.active.restore(cp)?;
            }
        }
        #[cfg(test)]
        {
            *work = scopes.active.work_ops.get();
        }
        Ok(())
    })?;

    // Jump Threading: detect branch-only merge blocks `m` whose terminating `Br` depends solely on
    // one block parameter compared against a constant (e.g. `Option`/`Result` enum discriminant
    // after inlining!) and retarget incoming `Jump(m, args)` edges that pass a constant tag!
    // Precompute which blocks define any value used outside that block: threading an incoming edge
    // past merge block `m` removes `m`'s dominance over its successors, so `m` is threadable ONLY
    // when zero instructions in any other block reference a value defined in `m` (params, `Iconst`,
    // `Icmp`, or `Invoke`/`InvokeIndirect`/`AsmBr` values defined at `m`'s head), including uses
    // passed as `Jump`/`Br`/`Switch` edge arguments (`Item::Edge`).
    let mut block_used_externally = scratch_filled(blocks, false, wave_alloc);
    let def_block_of = |vi: usize| -> u32 {
        let op = view.op(vi);
        if matches!(op, Op::Invoke | Op::InvokeIndirect | Op::AsmBr) {
            let mut ops = view.operands(vi);
            ops.word();
            if op != Op::AsmBr {
                ops.sig();
            }
            ops.block().0
        } else {
            at_u32(&inst_block, vi)
        }
    };
    for b in 0..blocks {
        let b32 = to_u32(b);
        for inst in view.block(Block(b32)) {
            let mut note_use = |v: u32| {
                let vi = to_idx(v);
                if vi < len {
                    let def_b = def_block_of(vi);
                    if def_b != b32 {
                        set_at(&mut block_used_externally, to_idx(def_b), true);
                    }
                }
            };
            each(&view, inst, |item| match item {
                Item::Value(v) => note_use(v),
                Item::Edge(edge) => {
                    if let Some((start, count)) = edge.args {
                        for k in 0..count {
                            note_use(at_u32(view.extra, start + k));
                        }
                    }
                }
            });
        }
    }

    let mut threadable = scratch_vec::<Option<ThreadTarget>>(blocks, wave_alloc);
    for b in 0..blocks {
        let mut info = None;
        let b32 = to_u32(b);
        if b != 0
            && cfg_analysis.is_reachable(b32)
            && !block_used_externally.get(b).copied().unwrap_or(true)
            && view.block_kind(Block(b32)) == BlockKind::Normal
        {
            let range = view.block(Block(b32));
            let params = view.params(Block(b32));
            let term = range.end.saturating_sub(1);
            if !params.is_empty() && range.start < range.end && view.op(term) == Op::Br {
                let at = to_idx(at_u32(view.data, term));
                let cv = to_idx(at_u32(view.extra, at));
                let t_blk = to_idx(at_u32(view.extra, at + 1));
                let t_argc = to_idx(at_u32(view.extra, at + 2));
                let e_at = at + 3 + t_argc;
                let e_blk = to_idx(at_u32(view.extra, e_at));
                let e_argc = to_idx(at_u32(view.extra, e_at + 1));
                if t_blk != b && e_blk != b {
                    // Only allow pure constants + the single branch Icmp inside `b`!
                    let body_clean = (params.end..term).all(|i| {
                        i == cv
                            || matches!(view.op(i), Op::Iconst | Op::IconstWide)
                    });
                    // Every outgoing edge arg must be either a param of `b` or defined outside `b`.
                    let args_ok = (0..t_argc).all(|k| {
                        let v = to_idx(at_u32(view.extra, at + 3 + k));
                        at_u32(&inst_block, v) != b32 || (v >= params.start && v < params.end)
                    }) && (0..e_argc).all(|k| {
                        let v = to_idx(at_u32(view.extra, e_at + 2 + k));
                        at_u32(&inst_block, v) != b32 || (v >= params.start && v < params.end)
                    });
                    if body_clean && args_ok {
                        if cv >= params.start && cv < params.end && Ty(at_u16(view.tys, cv)) == Ty::I1 {
                            info = Some(ThreadTarget {
                                param_pos: cv - params.start,
                                cond: None,
                                br_inst: term,
                                m_params_start: params.start,
                                m_params_len: params.len(),
                            });
                        } else if at_u32(&inst_block, cv) == b32 && view.op(cv) == Op::Icmp {
                            let cat = to_idx(at_u32(view.data, cv));
                            if let Some(cond) = IntCond::from_word(at_u32(view.extra, cat)) {
                                let a = to_idx(at_u32(view.extra, cat + 1));
                                let bv = to_idx(at_u32(view.extra, cat + 2));
                                if a >= params.start && a < params.end {
                                    if let Some((c, w)) = const_int(&view, bv) {
                                        info = Some(ThreadTarget {
                                            param_pos: a - params.start,
                                            cond: Some((cond, c, w)),
                                            br_inst: term,
                                            m_params_start: params.start,
                                            m_params_len: params.len(),
                                        });
                                    }
                                } else if bv >= params.start && bv < params.end {
                                    if let Some((c, w)) = const_int(&view, a) {
                                        info = Some(ThreadTarget {
                                            param_pos: bv - params.start,
                                            cond: Some((cond.swap(), c, w)),
                                            br_inst: term,
                                            m_params_start: params.start,
                                            m_params_len: params.len(),
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        threadable.push(info);
    }

    // Check which `Op::Jump` terminators can be threaded directly through `threadable[tgt]`.
    let mut threaded_jumps = scratch_filled(len, None::<(u32, bool)>, wave_alloc);
    for b in 0..blocks {
        if !cfg_analysis.is_reachable(to_u32(b)) {
            continue;
        }
        let term = view.terminator(Block(to_u32(b)));
        if view.op(term) != Op::Jump {
            continue;
        }
        let jat = to_idx(at_u32(view.data, term));
        let tgt = to_idx(at_u32(view.extra, jat));
        let argc = to_idx(at_u32(view.extra, jat + 1));
        if tgt == b {
            continue;
        }
        if let Some(tt) = threadable.get(tgt).copied().flatten() {
            if argc == tt.m_params_len {
                let arg_v = to_idx(at_u32(view.extra, jat + 2 + tt.param_pos));
                if let Some((val, _)) = const_int(&view, arg_v) {
                    let take_then = match tt.cond {
                        None => (val & 1) != 0,
                        Some((cond, c, w)) => compare(cond, val, c, w),
                    };
                    set_at(&mut threaded_jumps, term, Some((to_u32(tgt), take_then)));
                    eliminated += 1;
                }
            }
        }
    }

    if eliminated == 0 {
        return Ok(BceOutput { func: view.to_func_in(alloc), stats: BceStats::default() });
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

    let iconst_op = Op::Iconst.to_byte();
    let icmp_op = Op::Icmp.to_byte();
    let jump_op = Op::Jump.to_byte();

    // Precompute old-inst -> new-inst mapping before emission so extra `Iconst(0)` insertions
    // stay exact across all blocks and value references.
    let mut val_map = scratch_filled(len, NONE, wave_alloc);
    let mut out_len: usize = 0;
    for b in 0..blocks {
        for inst in view.block(Block(to_u32(b))) {
            if rewritten_icmp
                .get(inst)
                .copied()
                .flatten()
                .is_some_and(|rw| rw.zero_val.is_none())
            {
                out_len += 1;
            }
            set_at(&mut val_map, inst, to_u32(out_len));
            out_len += 1;
        }
    }

    for b in 0..blocks {
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at_u8(view.block_kinds, b));
        for inst in view.block(Block(to_u32(b))) {
            let op = view.op(inst);
            if matches!(op, Op::Icmp | Op::Project) {
                if let Some(val) = folded_const.get(inst).copied().flatten() {
                    func.ops.push(iconst_op);
                    func.flags.push(0);
                    func.tys.push(Ty::I1.0);
                    func.data.push(u32::from(val));
                    func.attrs.push(0);
                    func.locs.push(at_u32(view.locs, inst));
                    continue;
                }
                if let Some(rw) = rewritten_icmp.get(inst).copied().flatten() {
                    let loc = at_u32(view.locs, inst);
                    let zero_mapped = match rw.zero_val {
                        Some(zv) => at_u32(&val_map, to_idx(zv)),
                        None => {
                            let z_idx = to_u32(func.ops.len());
                            func.ops.push(iconst_op);
                            func.flags.push(0);
                            func.tys.push(rw.bound_ty.0);
                            func.data.push(0);
                            func.attrs.push(0);
                            func.locs.push(loc);
                            z_idx
                        }
                    };
                    let cat = to_u32(func.extra.len());
                    func.extra.push(rw.cond.word());
                    func.extra.push(at_u32(&val_map, to_idx(rw.bound)));
                    func.extra.push(zero_mapped);
                    func.ops.push(icmp_op);
                    func.flags.push(0);
                    func.tys.push(Ty::I1.0);
                    func.data.push(cat);
                    func.attrs.push(0);
                    func.locs.push(loc);
                    continue;
                }
            } else if op == Op::Br {
                if let Some(take_then) = folded_const.get(inst).copied().flatten() {
                    let at = to_idx(at_u32(view.data, inst));
                    let t_blk = at_u32(view.extra, at + 1);
                    let t_argc = to_idx(at_u32(view.extra, at + 2));
                    let e_at = at + 3 + t_argc;
                    let e_blk = at_u32(view.extra, e_at);
                    let e_argc = to_idx(at_u32(view.extra, e_at + 1));
                    let (tgt, astart, argc) = if take_then { (t_blk, at + 3, t_argc) } else { (e_blk, e_at + 2, e_argc) };
                    let jat = to_u32(func.extra.len());
                    func.extra.push(tgt);
                    func.extra.push(to_u32(argc));
                    for k in 0..argc {
                        func.extra.push(at_u32(&val_map, to_idx(at_u32(view.extra, astart + k))));
                    }
                    func.ops.push(jump_op);
                    func.flags.push(0);
                    func.tys.push(Ty::NONE.0);
                    func.data.push(jat);
                    func.attrs.push(0);
                    func.locs.push(at_u32(view.locs, inst));
                    continue;
                }
            } else if op == Op::Jump {
                if let Some((m_blk, take_then)) = threaded_jumps.get(inst).copied().flatten() {
                    if let Some(tt) = threadable.get(to_idx(m_blk)).copied().flatten() {
                        let jat_in = to_idx(at_u32(view.data, inst));
                        let br_at = to_idx(at_u32(view.data, tt.br_inst));
                        let t_blk = at_u32(view.extra, br_at + 1);
                        let t_argc = to_idx(at_u32(view.extra, br_at + 2));
                        let e_at = br_at + 3 + t_argc;
                        let e_blk = at_u32(view.extra, e_at);
                        let e_argc = to_idx(at_u32(view.extra, e_at + 1));
                        let (dest_blk, astart, argc) =
                            if take_then { (t_blk, br_at + 3, t_argc) } else { (e_blk, e_at + 2, e_argc) };
                        let jat = to_u32(func.extra.len());
                        func.extra.push(dest_blk);
                        func.extra.push(to_u32(argc));
                        for k in 0..argc {
                            let orig_v = to_idx(at_u32(view.extra, astart + k));
                            let mapped = if orig_v >= tt.m_params_start && orig_v < tt.m_params_start + tt.m_params_len {
                                let ppos = orig_v - tt.m_params_start;
                                at_u32(&val_map, to_idx(at_u32(view.extra, jat_in + 2 + ppos)))
                            } else {
                                at_u32(&val_map, orig_v)
                            };
                            func.extra.push(mapped);
                        }
                        func.ops.push(jump_op);
                        func.flags.push(0);
                        func.tys.push(Ty::NONE.0);
                        func.data.push(jat);
                        func.attrs.push(0);
                        func.locs.push(at_u32(view.locs, inst));
                        continue;
                    }
                }
            }
            copy_remapped_checked(&view, inst, &val_map, None, &mut func)?;
        }
    }

    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let dce = dead(func.view(), alloc)?;
    let coalesced = coalesce_cfg(dce.view(), alloc)?;
    Ok(BceOutput {
        func: coalesced,
        stats: BceStats { checks_eliminated: eliminated },
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;
    use super::{
        CfgInfo, RelFact, at_u32, const_int, decompose_add_const, eliminate_redundant_checks,
        eliminate_redundant_checks_with_work, eval_fact, scratch_filled, scratch_vec, to_idx, to_u32,
    };
    use crate::eval::{self, Outcome, Val};
    use crate::{
        Flags, Func, IntCond, Op, Ty, View, verify,
        body::{Bodies, BodyId},
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        cfg::CfgAnalysis,
        func::{BlockKind, Conv, RefId},
        inline::TRIVIAL,
        simplify::{dead, must_ok, propagate, simplify, simplify_linear},
        vectorize::auto_vectorize_loops,
    };

    // Each witness traps for the corresponding i8 operation without the range assumption.
    const CHECKED_CASES: [(Op, u128); 6] = [
        (Op::UaddOverflow, 255),
        (Op::SaddOverflow, 127),
        (Op::UsubOverflow, 101),
        (Op::SsubOverflow, 128),
        (Op::UmulOverflow, 128),
        (Op::SmulOverflow, 64),
    ];

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Bounds {
        Absent,
        Local,
        Dominating,
        Guarded,
        Late,
    }

    fn checked_arithmetic(op: Op, bounds: Bounds) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I8)], &[Param::of(Ty::I8)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I8);
        let signed = matches!(op, Op::SaddOverflow | Op::SsubOverflow | Op::SmulOverflow);
        let lo = b.iconst(Ty::I8, if signed { 246 } else { 0 }); // -10 or 0
        let hi = b.iconst(Ty::I8, if signed { 10 } else { 100 });
        let lower = b.icmp(if signed { IntCond::Sge } else { IntCond::Uge }, x, lo);
        let upper = b.icmp(if signed { IntCond::Sle } else { IntCond::Ule }, x, hi);
        let in_range = b.binary(Op::And, Flags::NONE, lower, upper);
        if matches!(bounds, Bounds::Local | Bounds::Dominating) {
            b.assume(in_range);
        }
        if bounds == Bounds::Dominating {
            let body = b.create_block(BlockKind::Normal);
            b.jump((body, &[]));
            b.begin(body);
        } else if bounds == Bounds::Guarded {
            let skip = b.create_block(BlockKind::Normal);
            let body = b.create_block(BlockKind::Normal);
            b.br(Flags::NONE, in_range, (body, &[]), (skip, &[]));
            b.begin(skip);
            b.ret(&[x]);
            b.begin(body);
        }
        // Unsigned subtraction needs the upper bound on the subtrahend.
        let pair = if op == Op::UsubOverflow {
            b.overflow(op, hi, x)
        } else {
            let two = b.iconst(Ty::I8, 2);
            b.overflow(op, x, two)
        };
        let value = b.project(pair, 0);
        let flag = b.project(pair, 1);
        if bounds == Bounds::Late {
            b.assume(in_range);
        }
        let trap = b.create_block(BlockKind::Normal);
        let ok = b.create_block(BlockKind::Normal);
        b.br(Flags::NONE, flag, (trap, &[]), (ok, &[]));
        b.begin(trap);
        b.trap(7);
        b.begin(ok);
        b.ret(&[value]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn range_assumes_eliminate_checked_arithmetic_traps() {
        for (op, _) in CHECKED_CASES {
            for bounds in [Bounds::Local, Bounds::Dominating] {
                let input = checked_arithmetic(op, bounds);
                let output = must_ok(eliminate_redundant_checks(input.view(), TestHeap));
                let view = output.func.view();
                must_ok(verify(view));
                assert!(output.stats.checks_eliminated > 0, "{op:?} {bounds:?}");
                assert!(!(0..view.len()).any(|i| matches!(view.op(i), Op::Br | Op::Trap)), "{op:?} {bounds:?}");
                let signed = matches!(op, Op::SaddOverflow | Op::SsubOverflow | Op::SmulOverflow);
                for x in if signed { [246, 0, 10] } else { [0, 1, 100] } {
                    let args = [Val::Int(x)];
                    let before = must_ok(eval::run_in(input.view(), &args, 100, TestHeap));
                    let after = must_ok(eval::run_in(view, &args, 100, TestHeap));
                    assert!(matches!(before, Outcome::Returned(_)));
                    assert_eq!(before, after, "{op:?} {bounds:?} x={x}");
                }
            }
        }
    }

    fn assert_checked_branch(view: View<'_>, op: Op) {
        must_ok(verify(view));
        for required in [op, Op::Br, Op::Trap] {
            assert!((0..view.len()).any(|i| view.op(i) == required), "{op:?} lost {required:?}");
        }
        assert!(
            (0..view.len()).any(|i| view.op(i) == Op::Project && view.ty(crate::Value(to_u32(i))) == Ty::I1),
            "{op:?} lost the overflow flag"
        );
    }

    #[test]
    fn unbounded_arithmetic_keeps_overflow_traps_in_each_pass() {
        struct NoBodies;

        impl Bodies for NoBodies {
            fn callee(&self, _from: BodyId, _reference: RefId) -> Option<(BodyId, View<'_>)> {
                None
            }
        }

        for (op, witness) in CHECKED_CASES {
            let input = checked_arithmetic(op, Bounds::Absent);
            for output in [
                must_ok(simplify(input.view(), BodyId([0; 32]), &NoBodies, TRIVIAL, TestHeap)).into_func(),
                must_ok(simplify_linear(input.view(), TestHeap)),
                must_ok(propagate(input.view(), TestHeap)),
                must_ok(eliminate_redundant_checks(input.view(), TestHeap)).func,
                must_ok(dead(input.view(), TestHeap)),
            ] {
                assert_checked_branch(output.view(), op);
                let outcome = must_ok(eval::run_in(output.view(), &[Val::Int(witness)], 100, TestHeap));
                assert!(matches!(outcome, Outcome::Trapped(eval::Trap::Code(7))), "{op:?}");
                let ok = must_ok(eval::run_in(output.view(), &[Val::Int(1)], 100, TestHeap));
                assert!(matches!(ok, Outcome::Returned(_)), "{op:?}");
            }
        }
    }

    #[test]
    fn branch_bounds_remove_only_the_overflow_branch() {
        for (op, witness) in CHECKED_CASES {
            let input = checked_arithmetic(op, Bounds::Guarded);
            let output = must_ok(eliminate_redundant_checks(input.view(), TestHeap));
            let view = output.func.view();
            must_ok(verify(view));
            assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Br).count(), 1, "{op:?}");
            assert!(!(0..view.len()).any(|i| view.op(i) == Op::Trap), "{op:?}");
            for x in [1, witness] {
                let args = [Val::Int(x)];
                let before = must_ok(eval::run_in(input.view(), &args, 100, TestHeap));
                let after = must_ok(eval::run_in(view, &args, 100, TestHeap));
                assert_eq!(before, after, "{op:?} x={x}");
            }
        }
    }

    #[test]
    fn late_assume_cannot_fold_an_earlier_overflow_projection() {
        for (op, _) in CHECKED_CASES {
            let input = checked_arithmetic(op, Bounds::Late);
            let output = must_ok(eliminate_redundant_checks(input.view(), TestHeap));
            assert_checked_branch(output.func.view(), op);
        }
    }

    #[test]
    fn guard_chain_fact_work_scales_linearly() {
        fn measure(blocks: usize, assume_nonzero: bool) -> usize {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let params = scratch_filled(blocks + 1, Param::of(Ty::I64), blaze_own::testing::heap().alloc());
            let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I1)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let fail = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let len = b.param(Ty::I64);
            let wave_alloc = blaze_own::testing::heap().alloc();
            let mut indices = scratch_vec(blocks, wave_alloc);
            for _ in 0..blocks {
                indices.push(b.param(Ty::I64));
            }
            if assume_nonzero {
                let zero = b.iconst(Ty::I64, 0);
                let nonzero = b.icmp(IntCond::Ne, len, zero);
                b.assume(nonzero);
            }

            // All guards share the high-degree endpoint len. Each new index is independent.
            let mut result: Option<crate::Value> = None;
            for k in 0..blocks {
                if k > 0 {
                    b.icmp(IntCond::Ult, indices[k - 1], len);
                }
                if k + 1 == blocks {
                    result = Some(b.icmp(IntCond::Ult, indices[0], len));
                }
                let guard = b.icmp(IntCond::Ult, indices[k], len);
                let next = b.create_block(BlockKind::Normal);
                b.br(Flags::NONE, guard, (next, &[]), (fail, &[]));
                b.begin(next);
            }
            let Some(result) = result else { panic!("guard chain must contain a block") };
            b.ret(&[result]);
            b.begin(fail);
            b.trap(1);
            let func = must_ok(b.finish_checked());
            let (bce, work) = must_ok(eliminate_redundant_checks_with_work(func.view(), TestHeap));
            must_ok(verify(bce.func.view()));
            // B - 1 immediate repeats and one recheck of the oldest guard.
            assert_eq!(bce.stats.checks_eliminated, to_u32(blocks));
            work
        }

        for assume_nonzero in [false, true] {
            let work_100 = measure(100, assume_nonzero);
            let work_500 = measure(500, assume_nonzero);
            assert!(work_100 > 0);
            assert!(1000 * work_500 <= 6364 * work_100, "assume_nonzero={assume_nonzero}: {work_100} -> {work_500}");
            assert!(work_500 <= 32 * 500, "assume_nonzero={assume_nonzero}: {work_500}");
        }
    }

    #[test]
    fn affine_or_requires_a_carry_free_field() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let i = b.param(Ty::I64);
        let n = b.param(Ty::I64);
        let three = b.iconst(Ty::I64, 3);
        let four = b.iconst(Ty::I64, 4);
        let twelve = b.iconst(Ty::I64, 12);
        let scaled = b.binary(Op::Mul, Flags::NONE, twelve, i);
        let field = b.binary(Op::Or, Flags::NONE, three, scaled);
        let overlap = b.binary(Op::Or, Flags::NONE, scaled, four);
        let masked = b.binary(Op::And, Flags::NONE, i, twelve);
        let packed = b.binary(Op::Or, Flags::NONE, masked, three);
        let unknown = b.binary(Op::Or, Flags::NONE, i, three);
        let limit12 = b.binary(Op::Sub, Flags::NONE, n, twelve);
        let limit4 = b.binary(Op::Sub, Flags::NONE, n, four);
        b.ret(&[field]);
        let func = must_ok(b.finish_checked());
        let view = func.view();
        assert_eq!(decompose_add_const(&view, field.0), (scaled.0, 3));
        assert_eq!(decompose_add_const(&view, overlap.0), (overlap.0, 0));
        assert_eq!(decompose_add_const(&view, packed.0), (masked.0, 3));
        assert_eq!(decompose_add_const(&view, unknown.0), (unknown.0, 0));

        let dom = CfgAnalysis::build(&view, TestHeap);
        let blocks = scratch_filled(view.len(), 0u32, blaze_own::testing::heap().alloc());
        let cfg = CfgInfo { cfg: &dom, inst_block: &blocks };
        let facts = [
            RelFact { cond: IntCond::Ult, a: scaled.0, b: limit12.0 },
            RelFact { cond: IntCond::Ult, a: scaled.0, b: limit4.0 },
            RelFact { cond: IntCond::Uge, a: n.0, b: four.0 },
        ];
        // Without n >= 4 both limits could have wrapped. With it, only
        // the second candidate is guaranteed to be a usable bound.
        assert_eq!(eval_fact(&view, &cfg, &facts[..2], IntCond::Ult, field.0, n.0), None);
        assert_eq!(eval_fact(&view, &cfg, &facts, IntCond::Ult, field.0, n.0), Some(true));
        assert_eq!(eval_fact(&view, &cfg, &facts, IntCond::Ult, overlap.0, n.0), None);
    }

    #[test]
    fn bce_eliminates_rust_slice_bounds_check_and_unlocks_simd_auto_vectorization() {
        // Safe Rust slice indexing loop: `for i in 0..n { if i >= n { trap(); } acc += ptr[i]; }`
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, check_b, body, oob, exit] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        b.jump((header, &[z, z]));
        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (check_b, &[]), (exit, &[]));
        b.begin(check_b);
        let bad = b.icmp(IntCond::Uge, i, n);
        b.br(Flags::NONE, bad, (oob, &[]), (body, &[]));
        b.begin(oob);
        b.trap(1);
        b.begin(body);
        let k3 = b.iconst(Ty::I64, 3);
        let off = b.binary(Op::Shl, Flags::NONE, i, k3);
        let ep = b.ptr_add(Flags::NONE, ptr, off);
        let v = b.load(Ty::I64, Flags::NONE, ep, 0, MemAttrs::aligned(8));
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, v);
        let one = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));
        b.begin(exit);
        b.ret(&[acc]);
        let func = must_ok(b.finish_checked());

        let bce = must_ok(eliminate_redundant_checks(func.view(), TestHeap));
        assert!(bce.stats.checks_eliminated >= 1);
        assert!(!(0..bce.func.view().len()).any(|k| bce.func.view().op(k) == Op::Trap), "bounds check trap must be eliminated!");

        // AND now the bounds-checked safe Rust loop auto-vectorizes to 4x-unrolled 128-bit SIMD!!
        let vec = must_ok(auto_vectorize_loops(bce.func.view(), TestHeap));
        assert_eq!(vec.stats.loops_vectorized, 1, "BCE must unlock 4x-NEON SIMD auto-vectorization!");
    }

    #[test]
    fn bce_affine_range_eliminates_slice_window_checks_and_threads_option_jumps() {

        // 1. Affine slice window bounds check:
        //    if n >= 1 { let lim = n - 1; for i in 0..lim { if i >= n { trap(); } if i + 1 >= n { trap(); } acc += i; } }
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, pre, hdr, chk1, chk2, body, oob1, oob2, exit] = [(); 9].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let c1 = b.iconst(Ty::I64, 1);
        let z = b.iconst(Ty::I64, 0);
        let has_win = b.icmp(IntCond::Uge, n, c1);
        b.br(Flags::NONE, has_win, (pre, &[]), (exit, &[z]));
        b.begin(pre);
        let lim = b.binary(Op::Sub, Flags::NONE, n, c1);
        b.jump((hdr, &[z, z]));
        b.begin(hdr);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, lim);
        b.br(Flags::NONE, keep, (chk1, &[]), (exit, &[acc]));
        b.begin(chk1);
        let bad1 = b.icmp(IntCond::Uge, i, n);
        b.br(Flags::NONE, bad1, (oob1, &[]), (chk2, &[]));
        b.begin(oob1);
        b.trap(1);
        b.begin(chk2);
        let ip1 = b.binary(Op::Add, Flags::NONE, i, c1);
        let bad2 = b.icmp(IntCond::Uge, ip1, n);
        b.br(Flags::NONE, bad2, (oob2, &[]), (body, &[]));
        b.begin(oob2);
        b.trap(2);
        b.begin(body);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, ip1);
        b.jump((hdr, &[ip1, acc2]));
        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let win_func = must_ok(b.finish_checked());

        let bce = must_ok(eliminate_redundant_checks(win_func.view(), TestHeap));
        assert!(!(0..bce.func.view().len()).any(|k| bce.func.view().op(k) == Op::Trap), "affine BCE must eliminate BOTH `i >= n` and `i + 1 >= n` traps!");
        for &nv in &[0u128, 1, 2, 5, 10] {
            let Outcome::Returned(a) = must_ok(eval::run_in(win_func.view(), &[Val::Int(nv)], 10_000, TestHeap)) else { panic!() };
            let Outcome::Returned(c) = must_ok(eval::run_in(bce.func.view(), &[Val::Int(nv)], 10_000, TestHeap)) else { panic!() };
            assert_eq!(a, c, "affine BCE mismatch at n={nv}");
        }

        // 2. Option/Result Jump Threading:
        //    `if x > 10 { jump merge(1, x + 5) } else { jump merge(0, 0) }`
        //    `merge(tag, v): if tag == 1 { return v * 2 } else { return 99 }`
        let mut b2 = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b2.set_signature(sig2);
        let [e2, some_p, none_p, merge, some_arm, none_arm] = [(); 6].map(|_| b2.create_block(BlockKind::Normal));
        b2.begin(e2);
        let x = b2.param(Ty::I64);
        let k10 = b2.iconst(Ty::I64, 10);
        let gt = b2.icmp(IntCond::Ugt, x, k10);
        b2.br(Flags::NONE, gt, (some_p, &[]), (none_p, &[]));
        b2.begin(some_p);
        let t1 = b2.iconst(Ty::I64, 1);
        let k5 = b2.iconst(Ty::I64, 5);
        let xp5 = b2.binary(Op::Add, Flags::NONE, x, k5);
        b2.jump((merge, &[t1, xp5]));
        b2.begin(none_p);
        let t0 = b2.iconst(Ty::I64, 0);
        b2.jump((merge, &[t0, t0]));
        b2.begin(merge);
        let tag = b2.param(Ty::I64);
        let val = b2.param(Ty::I64);
        let one = b2.iconst(Ty::I64, 1);
        let is_some = b2.icmp(IntCond::Eq, tag, one);
        b2.br(Flags::NONE, is_some, (some_arm, &[val]), (none_arm, &[]));
        b2.begin(some_arm);
        let sv = b2.param(Ty::I64);
        let k2 = b2.iconst(Ty::I64, 2);
        let r1 = b2.binary(Op::Mul, Flags::NONE, sv, k2);
        b2.ret(&[r1]);
        b2.begin(none_arm);
        let k99 = b2.iconst(Ty::I64, 99);
        b2.ret(&[k99]);
        let opt_func = must_ok(b2.finish_checked());

        let jt = must_ok(eliminate_redundant_checks(opt_func.view(), TestHeap));
        assert!(jt.stats.checks_eliminated >= 2);
        // `merge` block must be completely eliminated (6 blocks -> 3 blocks: entry, some_arm, none_arm)!
        assert!(jt.func.view().blocks() <= 3, "jump threading must eliminate `merge` block, got {} blocks", jt.func.view().blocks());
        for &xv in &[0u128, 10, 11, 42] {
            let Outcome::Returned(a) = must_ok(eval::run_in(opt_func.view(), &[Val::Int(xv)], 10_000, TestHeap)) else { panic!() };
            let Outcome::Returned(c) = must_ok(eval::run_in(jt.func.view(), &[Val::Int(xv)], 10_000, TestHeap)) else { panic!() };
            assert_eq!(a, c, "jump threading mismatch at x={xv}");
        }
    }

    #[test]
    fn usub_sat_slice_window_bce_eliminates_traps_without_precheck() {
        // `lim = n.saturating_sub(8); while i < lim { check i + 8 <= n && i + 7 < n; i += 1; }`
        // Unlike plain `Sub`, `i < UsubSat(n, 8)` unconditionally proves `n > 8` with NO `n >= 8` guard!
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, hdr, chk1, oob1, chk2, oob2, body, exit] =
            [(); 8].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let c1 = b.iconst(Ty::I64, 1);
        let c7 = b.iconst(Ty::I64, 7);
        let c8 = b.iconst(Ty::I64, 8);
        let lim = b.binary(Op::UsubSat, Flags::NONE, n, c8);
        b.jump((hdr, &[z, z]));
        b.begin(hdr);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, lim);
        b.br(Flags::NONE, keep, (chk1, &[]), (exit, &[acc]));
        b.begin(chk1);
        let ip7 = b.binary(Op::Add, Flags::NONE, i, c7);
        let bad1 = b.icmp(IntCond::Uge, ip7, n);
        b.br(Flags::NONE, bad1, (oob1, &[]), (chk2, &[]));
        b.begin(oob1);
        b.trap(1);
        b.begin(chk2);
        let ip8 = b.binary(Op::Add, Flags::NONE, i, c8);
        let bad2 = b.icmp(IntCond::Ugt, ip8, n);
        b.br(Flags::NONE, bad2, (oob2, &[]), (body, &[]));
        b.begin(oob2);
        b.trap(2);
        b.begin(body);
        let ip1 = b.binary(Op::Add, Flags::NONE, i, c1);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, ip8);
        b.jump((hdr, &[ip1, acc2]));
        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let func = must_ok(b.finish_checked());

        let bce = must_ok(eliminate_redundant_checks(func.view(), TestHeap));
        assert!(
            !(0..bce.func.view().len()).any(|k| bce.func.view().op(k) == Op::Trap),
            "UsubSat BCE must eliminate BOTH `i + 7 >= n` and `i + 8 > n` traps without an `n >= 8` guard!"
        );
        for &nv in &[0u128, 1, 7, 8, 9, 16, 32] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &[Val::Int(nv)], 10_000, TestHeap)) else { panic!() };
            let Outcome::Returned(c) = must_ok(eval::run_in(bce.func.view(), &[Val::Int(nv)], 10_000, TestHeap)) else { panic!() };
            assert_eq!(a, c, "UsubSat BCE mismatch at n={nv}");
        }
    }

    #[test]
    fn bce_lshr_proves_pow2_table_in_bounds() {
        let build = |limit: u128| {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, ok, oob] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let hash = b.param(Ty::I64);
            let sh = b.iconst(Ty::I64, 49);
            let idx = b.binary(Op::Lshr, Flags::NONE, hash, sh);
            let lim = b.iconst(Ty::I64, limit);
            let in_bounds = b.icmp(IntCond::Ult, idx, lim);
            b.br(Flags::NONE, in_bounds, (ok, &[]), (oob, &[]));
            b.begin(ok);
            b.ret(&[idx]);
            b.begin(oob);
            b.trap(1);
            must_ok(b.finish_checked())
        };

        // Positive: `(hash >> 49) < 32768` is always true for 64-bit `hash`.
        let func_ok = build(32768);
        let bce_ok = must_ok(eliminate_redundant_checks(func_ok.view(), TestHeap));
        assert!(bce_ok.stats.checks_eliminated >= 1);
        assert!(
            !(0..bce_ok.func.view().len()).any(|k| bce_ok.func.view().op(k) == Op::Trap),
            "`(hash >> 49) < 32768` trap must be eliminated!"
        );
        for &hv in &[0u128, 1, 1 << 49, u128::from(u64::MAX)] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func_ok.view(), &[Val::Int(hv)], 10_000, TestHeap)) else { panic!() };
            let Outcome::Returned(c) = must_ok(eval::run_in(bce_ok.func.view(), &[Val::Int(hv)], 10_000, TestHeap)) else { panic!() };
            assert_eq!(a, c, "lshr BCE mismatch at hash={hv}");
        }

        // Negative control: `(hash >> 49) < 32767` can be false (when `hash == u64::MAX`, `idx == 32767`).
        let func_bad = build(32767);
        let bce_bad = must_ok(eliminate_redundant_checks(func_bad.view(), TestHeap));
        assert_eq!(bce_bad.stats.checks_eliminated, 0);
        assert!(
            (0..bce_bad.func.view().len()).any(|k| bce_bad.func.view().op(k) == Op::Trap),
            "`(hash >> 49) < 32767` trap must NOT be eliminated!"
        );
    }

    #[test]
    fn bce_and_mask_proves_table_in_bounds() {
        let build = |limit: u128| {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, ok, oob] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let state = b.param(Ty::I64);
            let mask = b.iconst(Ty::I64, 255);
            let idx = b.binary(Op::And, Flags::NONE, state, mask);
            let lim = b.iconst(Ty::I64, limit);
            let in_bounds = b.icmp(IntCond::Ult, idx, lim);
            b.br(Flags::NONE, in_bounds, (ok, &[]), (oob, &[]));
            b.begin(ok);
            b.ret(&[idx]);
            b.begin(oob);
            b.trap(1);
            must_ok(b.finish_checked())
        };

        // Positive: `(state & 255) < 256` is always true.
        let func_ok = build(256);
        let bce_ok = must_ok(eliminate_redundant_checks(func_ok.view(), TestHeap));
        assert!(bce_ok.stats.checks_eliminated >= 1);
        assert!(
            !(0..bce_ok.func.view().len()).any(|k| bce_ok.func.view().op(k) == Op::Trap),
            "`(state & 255) < 256` trap must be eliminated!"
        );
        for &sv in &[0u128, 255, 256, 1024, u128::from(u64::MAX)] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func_ok.view(), &[Val::Int(sv)], 10_000, TestHeap)) else { panic!() };
            let Outcome::Returned(c) = must_ok(eval::run_in(bce_ok.func.view(), &[Val::Int(sv)], 10_000, TestHeap)) else { panic!() };
            assert_eq!(a, c, "and-mask BCE mismatch at state={sv}");
        }

        // Negative control: `(state & 255) < 255` can be false (when `state & 255 == 255`).
        let func_bad = build(255);
        let bce_bad = must_ok(eliminate_redundant_checks(func_bad.view(), TestHeap));
        assert_eq!(bce_bad.stats.checks_eliminated, 0);
        assert!(
            (0..bce_bad.func.view().len()).any(|k| bce_bad.func.view().op(k) == Op::Trap),
            "`(state & 255) < 255` trap must NOT be eliminated!"
        );
    }

    #[test]
    fn bce_zext_masked_proves_in_bounds() {
        let build = |limit: u128| {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, ok, oob] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let x = b.param(Ty::I32);
            let mask = b.iconst(Ty::I32, 63);
            let masked = b.binary(Op::And, Flags::NONE, x, mask);
            let wide = b.convert(Op::Zext, Flags::NONE, Ty::I64, masked);
            let lim = b.iconst(Ty::I64, limit);
            let in_bounds = b.icmp(IntCond::Ult, wide, lim);
            b.br(Flags::NONE, in_bounds, (ok, &[]), (oob, &[]));
            b.begin(ok);
            b.ret(&[wide]);
            b.begin(oob);
            b.trap(1);
            must_ok(b.finish_checked())
        };

        // Positive: `zext(u32 -> u64, x & 63) < 64` is always true.
        let func_ok = build(64);
        let bce_ok = must_ok(eliminate_redundant_checks(func_ok.view(), TestHeap));
        assert!(bce_ok.stats.checks_eliminated >= 1);
        assert!(
            !(0..bce_ok.func.view().len()).any(|k| bce_ok.func.view().op(k) == Op::Trap),
            "`zext(u32 -> u64, x & 63) < 64` trap must be eliminated!"
        );
        for &xv in &[0u128, 63, 64, 255, u128::from(u32::MAX)] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func_ok.view(), &[Val::Int(xv)], 10_000, TestHeap)) else { panic!() };
            let Outcome::Returned(c) = must_ok(eval::run_in(bce_ok.func.view(), &[Val::Int(xv)], 10_000, TestHeap)) else { panic!() };
            assert_eq!(a, c, "zext-masked BCE mismatch at x={xv}");
        }

        // Negative control: `zext(u32 -> u64, x & 63) < 63` can be false.
        let func_bad = build(63);
        let bce_bad = must_ok(eliminate_redundant_checks(func_bad.view(), TestHeap));
        assert_eq!(bce_bad.stats.checks_eliminated, 0);
        assert!(
            (0..bce_bad.func.view().len()).any(|k| bce_bad.func.view().op(k) == Op::Trap),
            "`zext(u32 -> u64, x & 63) < 63` trap must NOT be eliminated!"
        );
    }

    #[test]
    fn eliminates_binary_search_midpoint_bounds_check() {
        use crate::func::SlotKind;

        let build = |monotone_hi: bool| {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let table_slot = b.slot(8 * 8, 8, SlotKind::Temp);
            let [entry, hdr, chk, oob, body, go_right, go_left, exit] =
                [(); 8].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let len = b.param(Ty::I64);
            let q = b.param(Ty::I64);
            let ptr = b.slot_addr(table_slot);
            for k in 0..8u16 {
                let elem = b.iconst(Ty::I64, u128::from((k + 1) * 10));
                b.store(Flags::NONE, elem, ptr, i32::from(k * 8), MemAttrs::aligned(3));
            }
            let z = b.iconst(Ty::I64, 0);
            let one = b.iconst(Ty::I64, 1);
            let three = b.iconst(Ty::I64, 3);
            b.jump((hdr, &[z, len]));

            b.begin(hdr);
            let lo = b.param(Ty::I64);
            let hi = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, lo, hi);
            b.br(Flags::NONE, keep, (chk, &[]), (exit, &[lo]));

            b.begin(chk);
            let diff = b.binary(Op::Sub, Flags::NONE, hi, lo);
            let half = b.binary(Op::Lshr, Flags::NONE, diff, one);
            let mid = b.binary(Op::Add, Flags::NONE, lo, half);
            let in_bounds = b.icmp(IntCond::Ult, mid, len);
            b.br(Flags::NONE, in_bounds, (body, &[]), (oob, &[]));

            b.begin(oob);
            b.trap(1);

            b.begin(body);
            let byte_off = b.binary(Op::Shl, Flags::NONE, mid, three);
            let ep = b.ptr_add(Flags::NONE, ptr, byte_off);
            let val = b.load(Ty::I64, Flags::NONE, ep, 0, MemAttrs::aligned(3));
            let lt_q = b.icmp(IntCond::Ult, val, q);
            b.br(Flags::NONE, lt_q, (go_right, &[]), (go_left, &[]));

            b.begin(go_right);
            let lo_next = b.binary(Op::Add, Flags::NONE, mid, one);
            b.jump((hdr, &[lo_next, hi]));

            b.begin(go_left);
            let hi_next = if monotone_hi {
                mid
            } else {
                b.binary(Op::Add, Flags::NONE, hi, one)
            };
            b.jump((hdr, &[lo, hi_next]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };

        // Positive: `lo = 0, hi = len; while lo < hi { mid = lo + ((hi - lo) >> 1); check(mid < len); ... }`
        let func = build(true);
        let bce = must_ok(eliminate_redundant_checks(func.view(), TestHeap));
        must_ok(verify(bce.func.view()));
        assert!(bce.stats.checks_eliminated >= 1);
        let v = bce.func.view();
        assert!(
            !(0..v.len()).any(|k| matches!(v.op(k), Op::Trap | Op::Unreachable)),
            "binary-search midpoint bounds check must be completely eliminated (0 Trap/Unreachable)"
        );
        for &len_v in &[0u128, 1, 2, 5, 7, 8] {
            for &qv in &[0u128, 10, 25, 40, 75, 80, 99] {
                let args = [Val::Int(len_v), Val::Int(qv)];
                let Outcome::Returned(orig) = must_ok(eval::run_in(func.view(), &args, 20_000, TestHeap)) else {
                    panic!("orig bsearch eval failed at len={len_v}, q={qv}");
                };
                let Outcome::Returned(opt) = must_ok(eval::run_in(bce.func.view(), &args, 20_000, TestHeap)) else {
                    panic!("bce bsearch eval failed at len={len_v}, q={qv}");
                };
                assert_eq!(orig, opt, "bsearch BCE mismatch at len={len_v}, q={qv}");
            }
        }

        // Negative control: if a back-edge increments `hi`, `Ule(hi, len)` is NOT invariant and Trap MUST stay.
        let func_bad = build(false);
        let bce_bad = must_ok(eliminate_redundant_checks(func_bad.view(), TestHeap));
        must_ok(verify(bce_bad.func.view()));
        assert!(
            (0..bce_bad.func.view().len()).any(|k| bce_bad.func.view().op(k) == Op::Trap),
            "non-monotone `hi` back-edge must NOT eliminate bounds check trap!"
        );
    }

    #[test]
    fn bce_eliminates_insertion_sort_downward_bounds_checks() {
        use crate::func::SlotKind;

        // Full insertion-sort CFG:
        // ```rust
        // for i in 1..len {
        //     let key = a[i];                          // check 0: i >= len
        //     let mut j = i;
        //     while j > 0 && a[j - 1] > key {          // check 1: (j - 1) >= len
        //         a[j] = a[j - 1];                     // check 2: j >= len, check 3: (j - 1) >= len
        //         j -= 1;
        //     }
        //     a[j] = key;                              // check 4: post-loop j >= len
        // }
        // ```
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let arr_slot = b.slot(8 * 8, 8, SlotKind::Temp);
        let [
            entry,
            outer_hdr,
            outer_chk,
            outer_oob,
            outer_body,
            inner_hdr,
            inner_chk1,
            inner_oob1,
            inner_cmp,
            inner_chk2,
            inner_oob2,
            inner_chk3,
            inner_oob3,
            inner_store,
            inner_exit,
            post_oob,
            outer_latch,
            outer_exit,
        ] = [(); 18].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let len = b.param(Ty::I64);
        let ptr = b.slot_addr(arr_slot);
        let init_vals = [50u128, 10, 40, 20, 30, 5, 60, 15];
        for (k, &v) in (0u16..).zip(init_vals.iter()) {
            let elem = b.iconst(Ty::I64, v);
            b.store(Flags::NONE, elem, ptr, i32::from(k * 8), MemAttrs::aligned(3));
        }
        let c0 = b.iconst(Ty::I64, 0);
        let c1 = b.iconst(Ty::I64, 1);
        let c3 = b.iconst(Ty::I64, 3);
        b.jump((outer_hdr, &[c1]));

        b.begin(outer_hdr);
        let i = b.param(Ty::I64);
        let outer_keep = b.icmp(IntCond::Ult, i, len);
        b.br(Flags::NONE, outer_keep, (outer_chk, &[]), (outer_exit, &[]));

        b.begin(outer_chk);
        let bad0 = b.icmp(IntCond::Uge, i, len);
        b.br(Flags::NONE, bad0, (outer_oob, &[]), (outer_body, &[]));

        b.begin(outer_oob);
        b.trap(1);

        b.begin(outer_body);
        let off_i = b.binary(Op::Shl, Flags::NONE, i, c3);
        let p_i = b.ptr_add(Flags::NONE, ptr, off_i);
        let key = b.load(Ty::I64, Flags::NONE, p_i, 0, MemAttrs::aligned(3));
        b.jump((inner_hdr, &[i]));

        b.begin(inner_hdr);
        let j = b.param(Ty::I64);
        let j_gt_0 = b.icmp(IntCond::Ugt, j, c0);
        b.br(Flags::NONE, j_gt_0, (inner_chk1, &[]), (inner_exit, &[]));

        b.begin(inner_chk1);
        let jm1 = b.binary(Op::Sub, Flags::NONE, j, c1);
        let bad1 = b.icmp(IntCond::Uge, jm1, len);
        b.br(Flags::NONE, bad1, (inner_oob1, &[]), (inner_cmp, &[]));

        b.begin(inner_oob1);
        b.trap(2);

        b.begin(inner_cmp);
        let off_jm1 = b.binary(Op::Shl, Flags::NONE, jm1, c3);
        let p_jm1 = b.ptr_add(Flags::NONE, ptr, off_jm1);
        let prev = b.load(Ty::I64, Flags::NONE, p_jm1, 0, MemAttrs::aligned(3));
        let gt_key = b.icmp(IntCond::Ugt, prev, key);
        b.br(Flags::NONE, gt_key, (inner_chk2, &[]), (inner_exit, &[]));

        b.begin(inner_chk2);
        let bad2 = b.icmp(IntCond::Uge, j, len);
        b.br(Flags::NONE, bad2, (inner_oob2, &[]), (inner_chk3, &[]));

        b.begin(inner_oob2);
        b.trap(3);

        b.begin(inner_chk3);
        let jm1_b = b.binary(Op::Sub, Flags::NONE, j, c1);
        let bad3 = b.icmp(IntCond::Uge, jm1_b, len);
        b.br(Flags::NONE, bad3, (inner_oob3, &[]), (inner_store, &[]));

        b.begin(inner_oob3);
        b.trap(4);

        b.begin(inner_store);
        let off_jm1_b = b.binary(Op::Shl, Flags::NONE, jm1_b, c3);
        let p_jm1_b = b.ptr_add(Flags::NONE, ptr, off_jm1_b);
        let val_prev = b.load(Ty::I64, Flags::NONE, p_jm1_b, 0, MemAttrs::aligned(3));
        let off_j = b.binary(Op::Shl, Flags::NONE, j, c3);
        let p_j = b.ptr_add(Flags::NONE, ptr, off_j);
        b.store(Flags::NONE, val_prev, p_j, 0, MemAttrs::aligned(3));
        let j_next = b.binary(Op::Sub, Flags::NONE, j, c1);
        b.jump((inner_hdr, &[j_next]));

        b.begin(inner_exit);
        let bad4 = b.icmp(IntCond::Uge, j, len);
        b.br(Flags::NONE, bad4, (post_oob, &[]), (outer_latch, &[]));

        b.begin(post_oob);
        b.trap(5);

        b.begin(outer_latch);
        let off_j_end = b.binary(Op::Shl, Flags::NONE, j, c3);
        let p_j_end = b.ptr_add(Flags::NONE, ptr, off_j_end);
        b.store(Flags::NONE, key, p_j_end, 0, MemAttrs::aligned(3));
        let i_next = b.binary(Op::Add, Flags::NONE, i, c1);
        b.jump((outer_hdr, &[i_next]));

        b.begin(outer_exit);
        let mut acc = c0;
        for k in 0..8u16 {
            let v = b.load(Ty::I64, Flags::NONE, ptr, i32::from(k * 8), MemAttrs::aligned(3));
            let w = b.iconst(Ty::I64, u128::from(k + 1));
            let term = b.binary(Op::Mul, Flags::NONE, v, w);
            acc = b.binary(Op::Add, Flags::NONE, acc, term);
        }
        b.ret(&[acc]);
        let func = must_ok(b.finish_checked());

        let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
        must_ok(verify(bce.func.view()));
        assert!(bce.stats.checks_eliminated >= 5);
        let v = bce.func.view();
        assert!(
            !(0..v.len()).any(|k| matches!(v.op(k), Op::Trap | Op::Unreachable)),
            "insertion-sort BCE must eliminate ALL 5 bounds checks (`a[i]`, `a[j-1]`, `a[j]`, second `a[j-1]`, post-loop `a[j]`)"
        );

        for &len_v in &[0u128, 1, 2, 5, 8] {
            let Outcome::Returned(orig) =
                must_ok(eval::run_in(func.view(), &[Val::Int(len_v)], 50_000, alloc))
            else {
                panic!("orig insertion-sort eval failed at len={len_v}");
            };
            let Outcome::Returned(opt) =
                must_ok(eval::run_in(bce.func.view(), &[Val::Int(len_v)], 50_000, alloc))
            else {
                panic!("bce insertion-sort eval failed at len={len_v}");
            };
            assert_eq!(orig, opt, "insertion-sort BCE mismatch at len={len_v}");
            if len_v == 8 {
                assert_eq!(opt[..], [Val::Int(1370)]);
            }
        }
    }

    #[test]
    fn bce_eliminates_downward_scan_from_len_minus_one() {
        use crate::func::SlotKind;

        // Downward scan starting at `j = len - 1` (guarded by `len > 0` / `len != 0`):
        // ```rust
        // if len > 0 {
        //     let mut j = len - 1;
        //     while j > 0 {
        //         acc += a[j] + a[j - 1];
        //         j -= 1; // tested with both `Op::Sub(j, 1)` and `Op::Add(j, -1)`
        //     }
        //     acc += a[j];
        // }
        // ```
        let alloc = blaze_own::testing::heap().alloc();
        let build = |use_add_neg: bool| {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let arr_slot = b.slot(8 * 8, 8, SlotKind::Temp);
            let [entry, pre, hdr, chk1, oob1, chk2, oob2, body, after, oob3, after_load, exit] =
                [(); 12].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let len = b.param(Ty::I64);
            let ptr = b.slot_addr(arr_slot);
            for k in 0..8u16 {
                let elem = b.iconst(Ty::I64, u128::from((k + 1) * 10));
                b.store(Flags::NONE, elem, ptr, i32::from(k * 8), MemAttrs::aligned(3));
            }
            let c0 = b.iconst(Ty::I64, 0);
            let c1 = b.iconst(Ty::I64, 1);
            let neg1 = b.iconst(Ty::I64, u128::from(u64::MAX));
            let c3 = b.iconst(Ty::I64, 3);
            let non_empty = if use_add_neg {
                b.icmp(IntCond::Ne, len, c0)
            } else {
                b.icmp(IntCond::Ugt, len, c0)
            };
            b.br(Flags::NONE, non_empty, (pre, &[]), (exit, &[c0]));

            b.begin(pre);
            let j0 = if use_add_neg {
                b.binary(Op::Add, Flags::NONE, len, neg1)
            } else {
                b.binary(Op::Sub, Flags::NONE, len, c1)
            };
            b.jump((hdr, &[j0, c0]));

            b.begin(hdr);
            let j = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let keep = if use_add_neg {
                b.icmp(IntCond::Ne, j, c0)
            } else {
                b.icmp(IntCond::Ugt, j, c0)
            };
            b.br(Flags::NONE, keep, (chk1, &[]), (after, &[]));

            b.begin(chk1);
            let ok1 = b.icmp(IntCond::Ult, j, len);
            b.br(Flags::NONE, ok1, (chk2, &[]), (oob1, &[]));

            b.begin(oob1);
            b.trap(1);

            b.begin(chk2);
            let jm1 = if use_add_neg {
                b.binary(Op::Add, Flags::NONE, j, neg1)
            } else {
                b.binary(Op::Sub, Flags::NONE, j, c1)
            };
            let ok2 = b.icmp(IntCond::Ult, jm1, len);
            b.br(Flags::NONE, ok2, (body, &[]), (oob2, &[]));

            b.begin(oob2);
            b.trap(2);

            b.begin(body);
            let off_j = b.binary(Op::Shl, Flags::NONE, j, c3);
            let pj = b.ptr_add(Flags::NONE, ptr, off_j);
            let vj = b.load(Ty::I64, Flags::NONE, pj, 0, MemAttrs::aligned(3));
            let off_jm1 = b.binary(Op::Shl, Flags::NONE, jm1, c3);
            let pjm1 = b.ptr_add(Flags::NONE, ptr, off_jm1);
            let vjm1 = b.load(Ty::I64, Flags::NONE, pjm1, 0, MemAttrs::aligned(3));
            let sum_pair = b.binary(Op::Add, Flags::NONE, vj, vjm1);
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, sum_pair);
            b.jump((hdr, &[jm1, acc2]));

            b.begin(after);
            let ok3 = b.icmp(IntCond::Ult, j, len);
            b.br(Flags::NONE, ok3, (after_load, &[]), (oob3, &[]));

            b.begin(oob3);
            b.trap(3);

            b.begin(after_load);
            let off_end = b.binary(Op::Shl, Flags::NONE, j, c3);
            let pend = b.ptr_add(Flags::NONE, ptr, off_end);
            let vend = b.load(Ty::I64, Flags::NONE, pend, 0, MemAttrs::aligned(3));
            let acc_end = b.binary(Op::Add, Flags::NONE, acc, vend);
            b.jump((exit, &[acc_end]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };

        for use_add_neg in [false, true] {
            let func = build(use_add_neg);
            let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
            must_ok(verify(bce.func.view()));
            assert!(bce.stats.checks_eliminated >= 3);
            let v = bce.func.view();
            assert!(
                !(0..v.len()).any(|k| matches!(v.op(k), Op::Trap | Op::Unreachable)),
                "downward scan BCE (use_add_neg={use_add_neg}) must eliminate ALL 3 bounds checks"
            );
            for &len_v in &[0u128, 1, 2, 5, 8] {
                let Outcome::Returned(orig) =
                    must_ok(eval::run_in(func.view(), &[Val::Int(len_v)], 20_000, alloc))
                else {
                    panic!("orig downward scan failed at len={len_v}");
                };
                let Outcome::Returned(opt) =
                    must_ok(eval::run_in(bce.func.view(), &[Val::Int(len_v)], 20_000, alloc))
                else {
                    panic!("bce downward scan failed at len={len_v}");
                };
                assert_eq!(orig, opt, "downward scan mismatch at len={len_v}, use_add_neg={use_add_neg}");
            }
        }
    }

    #[test]
    fn bce_keeps_checks_when_downward_loop_lacks_zero_guard() {
        // Negative control 1: downward loop starting at `j = len - 1` (with `len > 0`), but loop
        // condition is `k > 0` WITHOUT any `j > 0` guard! When `j == 0`, `j - 1` wraps to
        // `u64::MAX`, so NEITHER `a[j]` nor `a[j - 1]` may be eliminated!
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, pre, hdr, chk1, oob1, chk2, oob2, body, exit] =
            [(); 9].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let len = b.param(Ty::I64);
        let steps = b.param(Ty::I64);
        let c0 = b.iconst(Ty::I64, 0);
        let c1 = b.iconst(Ty::I64, 1);
        let non_empty = b.icmp(IntCond::Ugt, len, c0);
        b.br(Flags::NONE, non_empty, (pre, &[]), (exit, &[c0]));

        b.begin(pre);
        let j0 = b.binary(Op::Sub, Flags::NONE, len, c1);
        b.jump((hdr, &[j0, steps, c0]));

        b.begin(hdr);
        let j = b.param(Ty::I64);
        let rem = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ugt, rem, c0);
        b.br(Flags::NONE, keep, (chk1, &[]), (exit, &[acc]));

        b.begin(chk1);
        let bad1 = b.icmp(IntCond::Uge, j, len);
        b.br(Flags::NONE, bad1, (oob1, &[]), (chk2, &[]));

        b.begin(oob1);
        b.trap(1);

        b.begin(chk2);
        let jm1 = b.binary(Op::Sub, Flags::NONE, j, c1);
        let bad2 = b.icmp(IntCond::Uge, jm1, len);
        b.br(Flags::NONE, bad2, (oob2, &[]), (body, &[]));

        b.begin(oob2);
        b.trap(2);

        b.begin(body);
        let rem2 = b.binary(Op::Sub, Flags::NONE, rem, c1);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, j);
        b.jump((hdr, &[jm1, rem2, acc2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let func = must_ok(b.finish_checked());

        let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
        must_ok(verify(bce.func.view()));
        let traps = (0..bce.func.view().len()).filter(|&k| bce.func.view().op(k) == Op::Trap).count();
        assert_eq!(traps, 2, "unguarded downward loop (no `j > 0`) must keep BOTH traps!");

        // At `len = 1, steps = 1`: `j = 0`, `j - 1` wraps to `u64::MAX`, so trap 2 MUST fire!
        let orig = must_ok(eval::run_in(func.view(), &[Val::Int(1), Val::Int(1)], 10_000, alloc));
        let opt = must_ok(eval::run_in(bce.func.view(), &[Val::Int(1), Val::Int(1)], 10_000, alloc));
        assert!(matches!(orig, Outcome::Trapped(_)), "expected orig to trap on wrap");
        assert_eq!(orig, opt, "BCE must preserve wrap trap behavior");
    }

    #[test]
    fn bce_keeps_checks_when_downward_entry_not_proven_lt_len() {
        // Negative control 2a: `j` starts at unconstrained `start` (NOT proven `< len`), with
        // `while j > 0 { check(j < len); check(j - 1 < len); j -= 1; } check(j < len);`
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, hdr, chk1, oob1, chk2, oob2, body, after, oob3, exit] =
            [(); 10].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let len = b.param(Ty::I64);
        let start = b.param(Ty::I64);
        let c0 = b.iconst(Ty::I64, 0);
        let c1 = b.iconst(Ty::I64, 1);
        b.jump((hdr, &[start, c0]));

        b.begin(hdr);
        let j = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ugt, j, c0);
        b.br(Flags::NONE, keep, (chk1, &[]), (after, &[]));

        b.begin(chk1);
        let bad1 = b.icmp(IntCond::Uge, j, len);
        b.br(Flags::NONE, bad1, (oob1, &[]), (chk2, &[]));

        b.begin(oob1);
        b.trap(1);

        b.begin(chk2);
        let jm1 = b.binary(Op::Sub, Flags::NONE, j, c1);
        let bad2 = b.icmp(IntCond::Uge, jm1, len);
        b.br(Flags::NONE, bad2, (oob2, &[]), (body, &[]));

        b.begin(oob2);
        b.trap(2);

        b.begin(body);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, j);
        b.jump((hdr, &[jm1, acc2]));

        b.begin(after);
        let bad3 = b.icmp(IntCond::Uge, j, len);
        b.br(Flags::NONE, bad3, (oob3, &[]), (exit, &[]));

        b.begin(oob3);
        b.trap(3);

        b.begin(exit);
        b.ret(&[acc]);
        let func = must_ok(b.finish_checked());

        let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
        must_ok(verify(bce.func.view()));
        // `chk1` and `after` (`bad1` and `bad3`) MUST NOT be eliminated!
        // Note: `chk2` is dominated by `chk1` (which proves `Ult(j, len)` if `chk1` doesn't trap!),
        // so `chk2` CAN validly fold given `chk1` + `j > 0`, while `chk1` and `after` MUST stay!
        let traps = (0..bce.func.view().len()).filter(|&k| bce.func.view().op(k) == Op::Trap).count();
        assert!(traps >= 2, "unproven entry `start` must keep header & post-loop traps (got {traps})");

        // At `len = 2, start = 5`: `chk1` MUST trap!
        let orig = must_ok(eval::run_in(func.view(), &[Val::Int(2), Val::Int(5)], 10_000, alloc));
        let opt = must_ok(eval::run_in(bce.func.view(), &[Val::Int(2), Val::Int(5)], 10_000, alloc));
        assert!(matches!(orig, Outcome::Trapped(_)), "expected orig to trap when start >= len");
        assert_eq!(orig, opt, "BCE must preserve trap when start >= len");

        // Negative control 2b: `j_init = len - 1` WITHOUT a `len > 0` guard!
        // When `len == 0`, `j_init` wraps to `u64::MAX`, so `chk1` MUST NOT be eliminated!
        let mut b2 = Builder::<_, Full>::new_in(64, alloc);
        let sig2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b2.set_signature(sig2);
        let [e2, h2, c2_1, o2_1, body2, ex2] = [(); 6].map(|_| b2.create_block(BlockKind::Normal));
        b2.begin(e2);
        let len2 = b2.param(Ty::I64);
        let z2 = b2.iconst(Ty::I64, 0);
        let one2 = b2.iconst(Ty::I64, 1);
        let j0_2 = b2.binary(Op::Sub, Flags::NONE, len2, one2);
        b2.jump((h2, &[j0_2, z2]));
        b2.begin(h2);
        let j2 = b2.param(Ty::I64);
        let acc2 = b2.param(Ty::I64);
        let keep2 = b2.icmp(IntCond::Ugt, j2, z2);
        b2.br(Flags::NONE, keep2, (c2_1, &[]), (ex2, &[acc2]));
        b2.begin(c2_1);
        let bad2_1 = b2.icmp(IntCond::Uge, j2, len2);
        b2.br(Flags::NONE, bad2_1, (o2_1, &[]), (body2, &[]));
        b2.begin(o2_1);
        b2.trap(1);
        b2.begin(body2);
        let jm1_2 = b2.binary(Op::Sub, Flags::NONE, j2, one2);
        let next_acc2 = b2.binary(Op::Add, Flags::NONE, acc2, j2);
        b2.jump((h2, &[jm1_2, next_acc2]));
        b2.begin(ex2);
        let res2 = b2.param(Ty::I64);
        b2.ret(&[res2]);
        let func2 = must_ok(b2.finish_checked());

        let bce2 = must_ok(eliminate_redundant_checks(func2.view(), alloc));
        must_ok(verify(bce2.func.view()));
        assert_eq!(bce2.stats.checks_eliminated, 0, "unguarded `len - 1` entry must not eliminate any check");
        assert!(
            (0..bce2.func.view().len()).any(|k| bce2.func.view().op(k) == Op::Trap),
            "unguarded `len - 1` entry must keep its bounds check trap!"
        );
        let orig2 = must_ok(eval::run_in(func2.view(), &[Val::Int(0)], 10_000, alloc));
        let opt2 = must_ok(eval::run_in(bce2.func.view(), &[Val::Int(0)], 10_000, alloc));
        assert!(matches!(orig2, Outcome::Trapped(_)), "expected len=0 to wrap and trap");
        assert_eq!(orig2, opt2, "BCE must preserve wrap trap at len=0");
    }

    #[test]
    fn bce_rewrites_and_mask_loop_check_to_invariant_len_nonzero() {
        use crate::func::SlotKind;
        use crate::unswitch::unswitch_loops;

        // Models open-addressing `hash_probe_batch`:
        //   let mask = len - 1;
        //   let mut slot = hash & mask;
        //   for _ in 0..steps {
        //       let v = keys[slot]; // Ult(slot, len) / Uge(slot, len) / Ugt(len, slot) / Ule(len, slot)
        //       acc += v;
        //       slot = (slot + 1) & mask;
        //   }
        // Verifies all 4 operand orientations + `Sub(len, 1)` & `Add(len, -1)` rewrite to
        // loop-invariant `Ne(len, 0)` / `Eq(len, 0)`, unlock `unswitch_loops`, and match
        // `eval::run_in` on `len == 0` (MUST STILL TRAP!) and `len == 1, 7, 16`.
        let alloc = blaze_own::testing::heap().alloc();

        let build = |cond: IntCond, swapped: bool, use_add_neg: bool| {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[crate::simplify::defined_param(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let arr_slot = b.slot(16 * 8, 8, SlotKind::Temp);
            let [entry, hdr, chk, oob, body, exit] =
                [(); 6].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let len = b.param(Ty::I64);
            let hash = b.param(Ty::I64);
            let steps = b.param(Ty::I64);
            let ptr = b.slot_addr(arr_slot);
            for k in 0..16u32 {
                let elem = b.iconst(Ty::I64, u128::from((k + 1) * 10));
                b.store(
                    Flags::NONE,
                    elem,
                    ptr,
                    must_ok(i32::try_from(k * 8)),
                    MemAttrs::aligned(3),
                );
            }
            let c0 = b.iconst(Ty::I64, 0);
            let c1 = b.iconst(Ty::I64, 1);
            let c3 = b.iconst(Ty::I64, 3);
            let mask_v = if use_add_neg {
                let neg1 = b.iconst(Ty::I64, u128::from(u64::MAX));
                b.binary(Op::Add, Flags::NONE, len, neg1)
            } else {
                b.binary(Op::Sub, Flags::NONE, len, c1)
            };
            let slot0 = b.binary(Op::And, Flags::NONE, hash, mask_v);
            b.jump((hdr, &[slot0, c0, c0]));

            b.begin(hdr);
            let slot = b.param(Ty::I64);
            let iter = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, iter, steps);
            b.br(Flags::NONE, keep, (chk, &[]), (exit, &[acc]));

            b.begin(chk);
            let cmp = if swapped {
                b.icmp(cond, len, slot)
            } else {
                b.icmp(cond, slot, len)
            };
            let is_in_bounds_cond = matches!(
                (cond, swapped),
                (IntCond::Ult, false) | (IntCond::Ugt, true)
            );
            if is_in_bounds_cond {
                b.br(Flags::NONE, cmp, (body, &[]), (oob, &[]));
            } else {
                b.br(Flags::NONE, cmp, (oob, &[]), (body, &[]));
            }

            b.begin(oob);
            b.trap(1);

            b.begin(body);
            let byte_off = b.binary(Op::Shl, Flags::NONE, slot, c3);
            let ep = b.ptr_add(Flags::NONE, ptr, byte_off);
            let val = b.load(Ty::I64, Flags::NONE, ep, 0, MemAttrs::aligned(3));
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, val);
            let slot_inc = b.binary(Op::Add, Flags::NONE, slot, c1);
            let slot_next = b.binary(Op::And, Flags::NONE, slot_inc, mask_v);
            let iter_next = b.binary(Op::Add, Flags::NONE, iter, c1);
            b.jump((hdr, &[slot_next, iter_next, acc2]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };

        let cases = [
            (IntCond::Ult, false, false, IntCond::Ne),
            (IntCond::Uge, false, false, IntCond::Eq),
            (IntCond::Ugt, true, false, IntCond::Ne),
            (IntCond::Ule, true, true, IntCond::Eq),
        ];

        for (cond, swapped, use_add_neg, expected_cond) in cases {
            let func = build(cond, swapped, use_add_neg);
            let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
            must_ok(verify(bce.func.view()));
            assert!(bce.stats.checks_eliminated >= 1);

            // Verify `Ult/Uge/Ugt/Ule` on `(slot, len)` was rewritten to `Ne/Eq(len, 0)`.
            let v = bce.func.view();
            let mut saw_invariant_len_cmp = false;
            for k in 0..v.len() {
                if v.op(k) == Op::Icmp {
                    let cat = to_idx(at_u32(v.data, k));
                    let ic = IntCond::from_word(at_u32(v.extra, cat));
                    let lhs = at_u32(v.extra, cat + 1);
                    let rhs = at_u32(v.extra, cat + 2);
                    if ic == Some(expected_cond)
                        && lhs == 0
                        && const_int(&v, to_idx(rhs)).is_some_and(|(c, _)| c == 0)
                    {
                        saw_invariant_len_cmp = true;
                    }
                    assert!(
                        !(matches!(ic, Some(IntCond::Ult | IntCond::Uge)) && rhs == 0 && lhs != 0),
                        "loop check must no longer compare `slot` against `len`"
                    );
                    assert!(
                        !(matches!(ic, Some(IntCond::Ugt | IntCond::Ule)) && lhs == 0 && rhs != 0),
                        "loop check must no longer compare `len` against `slot`"
                    );
                }
            }
            assert!(
                saw_invariant_len_cmp,
                "expected rewritten {expected_cond:?}(len, 0) for ({cond:?}, swapped={swapped}, add_neg={use_add_neg})"
            );

            // Rewriting must be idempotent on a second BCE pass.
            let bce_again = must_ok(eliminate_redundant_checks(bce.func.view(), alloc));
            assert_eq!(bce_again.stats.checks_eliminated, 0);

            // `unswitch_loops` must now hoist the loop-invariant `len != 0` guard out of the loop!
            let unswitched = must_ok(unswitch_loops(bce.func.view(), 4, alloc));
            must_ok(verify(unswitched.func.view()));
            assert!(unswitched.stats.loops_unswitched >= 1);

            // `len == 0` with `steps > 0` MUST STILL TRAP!
            let trap_args = [Val::Int(0), Val::Int(0x1234_5678), Val::Int(1)];
            let orig_trap = must_ok(eval::run_in(func.view(), &trap_args, 20_000, alloc));
            let bce_trap = must_ok(eval::run_in(bce.func.view(), &trap_args, 20_000, alloc));
            let unsw_trap =
                must_ok(eval::run_in(unswitched.func.view(), &trap_args, 20_000, alloc));
            assert!(matches!(orig_trap, Outcome::Trapped(_)));
            assert_eq!(orig_trap, bce_trap);
            assert_eq!(orig_trap, unsw_trap);

            // `len == 0` with `steps == 0` must NOT trap (returns 0).
            let zero_steps = [Val::Int(0), Val::Int(42), Val::Int(0)];
            assert_eq!(
                must_ok(eval::run_in(func.view(), &zero_steps, 20_000, alloc)),
                must_ok(eval::run_in(bce.func.view(), &zero_steps, 20_000, alloc)),
            );

            // Exact match on both non-power-of-2 (`7`) and power-of-2 (`1`, `16`) lengths!
            for &len_v in &[1u128, 7, 16] {
                for &h_v in &[0u128, 5, 13, 0xdead_beef] {
                    let args = [Val::Int(len_v), Val::Int(h_v), Val::Int(5)];
                    let orig = must_ok(eval::run_in(func.view(), &args, 20_000, alloc));
                    let opt = must_ok(eval::run_in(bce.func.view(), &args, 20_000, alloc));
                    let unsw = must_ok(eval::run_in(unswitched.func.view(), &args, 20_000, alloc));
                    assert!(matches!(orig, Outcome::Returned(_)));
                    assert_eq!(orig, opt, "BCE mismatch at len={len_v}, h={h_v}");
                    assert_eq!(orig, unsw, "unswitch mismatch at len={len_v}, h={h_v}");
                }
            }
        }

        // Also exercise fresh `Iconst(Ty::I32, 0)` emission when entry has NO `Iconst(Ty::I32, 0)`.
        let mut b32 = Builder::<_, Full>::new_in(64, alloc);
        let sig32 = b32.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I32), Param::of(Ty::I32)],
            &[Param::of(Ty::I32)],
        );
        b32.set_signature(sig32);
        let [e32, ok32, oob32] = [(); 3].map(|_| b32.create_block(BlockKind::Normal));
        b32.begin(e32);
        let len32 = b32.param(Ty::I32);
        let h32 = b32.param(Ty::I32);
        let one32 = b32.iconst(Ty::I32, 1);
        let mask32 = b32.binary(Op::Sub, Flags::NONE, len32, one32);
        let slot32 = b32.binary(Op::And, Flags::NONE, h32, mask32);
        let in_b32 = b32.icmp(IntCond::Ult, slot32, len32);
        b32.br(Flags::NONE, in_b32, (ok32, &[]), (oob32, &[]));
        b32.begin(ok32);
        b32.ret(&[slot32]);
        b32.begin(oob32);
        b32.trap(1);
        let func32 = must_ok(b32.finish_checked());

        let bce32 = must_ok(eliminate_redundant_checks(func32.view(), alloc));
        must_ok(verify(bce32.func.view()));
        assert!(bce32.stats.checks_eliminated >= 1);
        for &(lv, hv) in &[(0u128, 7u128), (1, 99), (7, 15), (16, 33)] {
            let args = [Val::Int(lv), Val::Int(hv)];
            assert_eq!(
                must_ok(eval::run_in(func32.view(), &args, 10_000, alloc)),
                must_ok(eval::run_in(bce32.func.view(), &args, 10_000, alloc)),
            );
        }
    }

    #[test]
    fn bce_eliminates_and_mask_check_when_len_proven_nonzero() {
        use crate::func::SlotKind;

        // Same open-addressing probe loop guarded by `if len == 0 { return 0; }`:
        // Rule A must fold `Ult(slot, len)` -> `true` and eliminate the trap completely!
        let alloc = blaze_own::testing::heap().alloc();

        for use_add_neg in [false, true] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let arr_slot = b.slot(16 * 8, 8, SlotKind::Temp);
            let [entry, pre, hdr, chk, oob, body, exit] =
                [(); 7].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let len = b.param(Ty::I64);
            let hash = b.param(Ty::I64);
            let steps = b.param(Ty::I64);
            let ptr = b.slot_addr(arr_slot);
            for k in 0..16u32 {
                let elem = b.iconst(Ty::I64, u128::from((k + 1) * 10));
                b.store(
                    Flags::NONE,
                    elem,
                    ptr,
                    must_ok(i32::try_from(k * 8)),
                    MemAttrs::aligned(3),
                );
            }
            let c0 = b.iconst(Ty::I64, 0);
            let c1 = b.iconst(Ty::I64, 1);
            let c3 = b.iconst(Ty::I64, 3);
            let is_zero = b.icmp(IntCond::Eq, len, c0);
            b.br(Flags::NONE, is_zero, (exit, &[c0]), (pre, &[]));

            b.begin(pre);
            let mask_v = if use_add_neg {
                let neg1 = b.iconst(Ty::I64, u128::from(u64::MAX));
                b.binary(Op::Add, Flags::NONE, len, neg1)
            } else {
                b.binary(Op::Sub, Flags::NONE, len, c1)
            };
            let slot0 = b.binary(Op::And, Flags::NONE, hash, mask_v);
            b.jump((hdr, &[slot0, c0, c0]));

            b.begin(hdr);
            let slot = b.param(Ty::I64);
            let iter = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, iter, steps);
            b.br(Flags::NONE, keep, (chk, &[]), (exit, &[acc]));

            b.begin(chk);
            let in_bounds = b.icmp(IntCond::Ult, slot, len);
            b.br(Flags::NONE, in_bounds, (body, &[]), (oob, &[]));

            b.begin(oob);
            b.trap(1);

            b.begin(body);
            let byte_off = b.binary(Op::Shl, Flags::NONE, slot, c3);
            let ep = b.ptr_add(Flags::NONE, ptr, byte_off);
            let val = b.load(Ty::I64, Flags::NONE, ep, 0, MemAttrs::aligned(3));
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, val);
            let slot_inc = b.binary(Op::Add, Flags::NONE, slot, c1);
            let slot_next = b.binary(Op::And, Flags::NONE, slot_inc, mask_v);
            let iter_next = b.binary(Op::Add, Flags::NONE, iter, c1);
            b.jump((hdr, &[slot_next, iter_next, acc2]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            let func = must_ok(b.finish_checked());

            let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
            must_ok(verify(bce.func.view()));
            assert!(bce.stats.checks_eliminated >= 1);
            let traps = (0..bce.func.view().len())
                .filter(|&k| matches!(bce.func.view().op(k), Op::Trap | Op::Unreachable))
                .count();
            assert_eq!(
                traps, 0,
                "guarded and-mask loop (use_add_neg={use_add_neg}) must eliminate trap completely"
            );

            for &len_v in &[0u128, 1, 7, 16] {
                for &h_v in &[0u128, 3, 11, 0xfeed_face] {
                    let args = [Val::Int(len_v), Val::Int(h_v), Val::Int(5)];
                    let Outcome::Returned(orig) =
                        must_ok(eval::run_in(func.view(), &args, 20_000, alloc))
                    else {
                        panic!("orig guarded and-mask failed at len={len_v}, h={h_v}");
                    };
                    let Outcome::Returned(opt) =
                        must_ok(eval::run_in(bce.func.view(), &args, 20_000, alloc))
                    else {
                        panic!("bce guarded and-mask failed at len={len_v}, h={h_v}");
                    };
                    assert_eq!(
                        orig, opt,
                        "guarded and-mask mismatch at len={len_v}, h={h_v}, add_neg={use_add_neg}"
                    );
                }
            }
        }
    }

    #[test]
    fn bce_does_not_rewrite_wrong_mask() {
        let alloc = blaze_own::testing::heap().alloc();

        // Negative control 1: `mask = len` (not `len - 1`). At `len = 4, hash = 4`,
        // `slot = 4 & 4 = 4 >= 4`, which MUST trap!
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, hdr, chk, oob, body, exit] =
                [(); 6].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let len = b.param(Ty::I64);
            let hash = b.param(Ty::I64);
            let steps = b.param(Ty::I64);
            let c0 = b.iconst(Ty::I64, 0);
            let c1 = b.iconst(Ty::I64, 1);
            let slot0 = b.binary(Op::And, Flags::NONE, hash, len);
            b.jump((hdr, &[slot0, c0, c0]));

            b.begin(hdr);
            let slot = b.param(Ty::I64);
            let iter = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, iter, steps);
            b.br(Flags::NONE, keep, (chk, &[]), (exit, &[acc]));

            b.begin(chk);
            let in_bounds = b.icmp(IntCond::Ult, slot, len);
            b.br(Flags::NONE, in_bounds, (body, &[]), (oob, &[]));

            b.begin(oob);
            b.trap(1);

            b.begin(body);
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, slot);
            let slot_inc = b.binary(Op::Add, Flags::NONE, slot, c1);
            let slot_next = b.binary(Op::And, Flags::NONE, slot_inc, len);
            let iter_next = b.binary(Op::Add, Flags::NONE, iter, c1);
            b.jump((hdr, &[slot_next, iter_next, acc2]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            let func = must_ok(b.finish_checked());

            let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
            must_ok(verify(bce.func.view()));
            assert_eq!(bce.stats.checks_eliminated, 0, "`mask = len` must not be rewritten or eliminated");
            assert!((0..bce.func.view().len()).any(|k| bce.func.view().op(k) == Op::Trap));

            let args = [Val::Int(4), Val::Int(4), Val::Int(1)];
            let orig = must_ok(eval::run_in(func.view(), &args, 10_000, alloc));
            let opt = must_ok(eval::run_in(bce.func.view(), &args, 10_000, alloc));
            assert!(matches!(orig, Outcome::Trapped(_)));
            assert_eq!(orig, opt);
        }

        // Negative control 2: `mask = Sub(len, 2)` (even when `len != 0` is guarded!).
        // At `len = 1, hash = 5`, `Sub(1, 2)` wraps to `u64::MAX`, `slot = 5 >= 1`, MUST trap!
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, pre, hdr, chk, oob, body, exit] =
                [(); 7].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let len = b.param(Ty::I64);
            let hash = b.param(Ty::I64);
            let steps = b.param(Ty::I64);
            let c0 = b.iconst(Ty::I64, 0);
            let c1 = b.iconst(Ty::I64, 1);
            let c2 = b.iconst(Ty::I64, 2);
            let is_zero = b.icmp(IntCond::Eq, len, c0);
            b.br(Flags::NONE, is_zero, (exit, &[c0]), (pre, &[]));

            b.begin(pre);
            let mask_v = b.binary(Op::Sub, Flags::NONE, len, c2);
            let slot0 = b.binary(Op::And, Flags::NONE, hash, mask_v);
            b.jump((hdr, &[slot0, c0, c0]));

            b.begin(hdr);
            let slot = b.param(Ty::I64);
            let iter = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, iter, steps);
            b.br(Flags::NONE, keep, (chk, &[]), (exit, &[acc]));

            b.begin(chk);
            let in_bounds = b.icmp(IntCond::Ult, slot, len);
            b.br(Flags::NONE, in_bounds, (body, &[]), (oob, &[]));

            b.begin(oob);
            b.trap(1);

            b.begin(body);
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, slot);
            let slot_inc = b.binary(Op::Add, Flags::NONE, slot, c1);
            let slot_next = b.binary(Op::And, Flags::NONE, slot_inc, mask_v);
            let iter_next = b.binary(Op::Add, Flags::NONE, iter, c1);
            b.jump((hdr, &[slot_next, iter_next, acc2]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            let func = must_ok(b.finish_checked());

            let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
            must_ok(verify(bce.func.view()));
            assert_eq!(bce.stats.checks_eliminated, 0, "`mask = len - 2` must not be rewritten or eliminated");
            assert!((0..bce.func.view().len()).any(|k| bce.func.view().op(k) == Op::Trap));

            let args = [Val::Int(1), Val::Int(5), Val::Int(1)];
            let orig = must_ok(eval::run_in(func.view(), &args, 10_000, alloc));
            let opt = must_ok(eval::run_in(bce.func.view(), &args, 10_000, alloc));
            assert!(matches!(orig, Outcome::Trapped(_)));
            assert_eq!(orig, opt);
        }

        // Negative control 3: `len` is a loop-varying `Param` (does not strictly dominate `hdr`).
        // Iter 0: `slot = 0, len = 10` -> `slot_next = 1 & 9 = 1`; Iter 1: `len = 1` -> `1 < 1` traps!
        {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, hdr, chk, oob, body, exit] =
                [(); 6].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let init_len = b.param(Ty::I64);
            let next_len = b.param(Ty::I64);
            let steps = b.param(Ty::I64);
            let c0 = b.iconst(Ty::I64, 0);
            let c1 = b.iconst(Ty::I64, 1);
            b.jump((hdr, &[c0, init_len, c0, c0]));

            b.begin(hdr);
            let slot = b.param(Ty::I64);
            let cur_len = b.param(Ty::I64);
            let iter = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, iter, steps);
            b.br(Flags::NONE, keep, (chk, &[]), (exit, &[acc]));

            b.begin(chk);
            let in_bounds = b.icmp(IntCond::Ult, slot, cur_len);
            b.br(Flags::NONE, in_bounds, (body, &[]), (oob, &[]));

            b.begin(oob);
            b.trap(1);

            b.begin(body);
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, slot);
            let mask_v = b.binary(Op::Sub, Flags::NONE, cur_len, c1);
            let slot_inc = b.binary(Op::Add, Flags::NONE, slot, c1);
            let slot_next = b.binary(Op::And, Flags::NONE, slot_inc, mask_v);
            let iter_next = b.binary(Op::Add, Flags::NONE, iter, c1);
            b.jump((hdr, &[slot_next, next_len, iter_next, acc2]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            let func = must_ok(b.finish_checked());

            let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
            must_ok(verify(bce.func.view()));
            assert_eq!(
                bce.stats.checks_eliminated, 0,
                "loop-variant `len` param must not be rewritten or eliminated"
            );
            assert!((0..bce.func.view().len()).any(|k| bce.func.view().op(k) == Op::Trap));

            let args = [Val::Int(10), Val::Int(1), Val::Int(2)];
            let orig = must_ok(eval::run_in(func.view(), &args, 10_000, alloc));
            let opt = must_ok(eval::run_in(bce.func.view(), &args, 10_000, alloc));
            assert!(matches!(orig, Outcome::Trapped(_)));
            assert_eq!(orig, opt);
        }
    }

    #[test]
    fn jump_threading_skips_merge_block_whose_param_is_used_externally() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let left = b.create_block(BlockKind::Normal);
        let right = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);
        let then_b = b.create_block(BlockKind::Normal);
        let else_b = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let flag = b.param(Ty::I1);
        let dyn_tag = b.param(Ty::I64);
        let x = b.param(Ty::I64);
        let c1 = b.iconst(Ty::I64, 1);
        let c2 = b.iconst(Ty::I64, 2);
        b.br(Flags::NONE, flag, (left, &[]), (right, &[]));

        // Constant tag on `left -> merge`, dynamic tag on `right -> merge`.
        b.begin(left);
        b.jump((merge, &[c1, x]));

        b.begin(right);
        b.jump((merge, &[dyn_tag, c2]));

        b.begin(merge);
        let m_tag = b.param(Ty::I64);
        let m_val = b.param(Ty::I64);
        let is_one = b.icmp(IntCond::Eq, m_tag, c1);
        b.br(Flags::NONE, is_one, (then_b, &[]), (else_b, &[]));

        // `then_b` directly uses `merge`'s block parameter `m_val` (dominated by `merge`).
        b.begin(then_b);
        let shifted = b.binary(Op::Shl, Flags::NONE, m_val, c1);
        b.ret(&[shifted]);

        b.begin(else_b);
        b.ret(&[c2]);

        let func = must_ok(b.finish_checked());
        let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
        must_ok(verify(bce.func.view()));
        let Outcome::Returned(orig) =
            must_ok(eval::run_in(func.view(), &[Val::Int(1), Val::Int(0), Val::Int(5)], 1_000, alloc))
        else {
            panic!("expected Returned")
        };
        let Outcome::Returned(opt) =
            must_ok(eval::run_in(bce.func.view(), &[Val::Int(1), Val::Int(0), Val::Int(5)], 1_000, alloc))
        else {
            panic!("expected Returned")
        };
        assert_eq!(orig.as_slice(), &[Val::Int(10)]);
        assert_eq!(orig, opt);
    }

    #[test]
    fn jump_threading_skips_merge_block_used_only_in_branch_edge_args() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);
        let then_b = b.create_block(BlockKind::Normal);
        let else_b = b.create_block(BlockKind::Normal);
        let done_a = b.create_block(BlockKind::Normal);
        let done_b = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let flag = b.param(Ty::I1);
        let x = b.param(Ty::I64);
        let c1 = b.iconst(Ty::I64, 1);
        let c2 = b.iconst(Ty::I64, 2);
        // Unique predecessor passes constant tag 1 into `merge`; if threaded past `merge`,
        // `merge` becomes unreachable while `then_b` remains reachable and passes `m_val`
        // solely as a `Br` edge argument (`Item::Edge`).
        b.jump((merge, &[c1, x]));

        b.begin(merge);
        let m_tag = b.param(Ty::I64);
        let m_val = b.param(Ty::I64);
        let is_one = b.icmp(IntCond::Eq, m_tag, c1);
        b.br(Flags::NONE, is_one, (then_b, &[]), (else_b, &[]));

        b.begin(then_b);
        b.br(Flags::NONE, flag, (done_a, &[m_val]), (done_b, &[c2]));

        b.begin(else_b);
        b.ret(&[c2]);

        b.begin(done_a);
        let out = b.param(Ty::I64);
        b.ret(&[out]);

        b.begin(done_b);
        let out_b = b.param(Ty::I64);
        b.ret(&[out_b]);

        let func = must_ok(b.finish_checked());
        let bce = must_ok(eliminate_redundant_checks(func.view(), alloc));
        must_ok(verify(bce.func.view()));
        let Outcome::Returned(orig) =
            must_ok(eval::run_in(func.view(), &[Val::Int(1), Val::Int(42)], 1_000, alloc))
        else {
            panic!("expected Returned")
        };
        let Outcome::Returned(opt) =
            must_ok(eval::run_in(bce.func.view(), &[Val::Int(1), Val::Int(42)], 1_000, alloc))
        else {
            panic!("expected Returned")
        };
        assert_eq!(orig.as_slice(), &[Val::Int(42)]);
        assert_eq!(orig, opt);
    }
}
