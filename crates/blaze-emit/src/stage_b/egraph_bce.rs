//! Strictly bounded linear-time Acyclic E-Graph algebraic simplifier + bit-exact known-bits,
//! integer interval, and SCEV loop-trip bounds-check elimination (`bce_hoist` / `bce_eliminated`).
//!
//! Compile-time complexity is strictly bounded to O(N) by deterministic per-instruction and
//! total e-node/rewrite fuel caps (`EgraphBceFuel`). All analysis tables are stored in
//! zero-stored-allocator `blaze_own::cap::Soa` / `blaze_own::cap::Vec` with `using alloc`.
#![blaze::sans_io]

use blaze_lir::cfg::CfgAnalysis;
use blaze_lir::func::{Conv, DataRec, DataRelocRec, RefKind, RefRec, SigId, SlotKind};
use blaze_lir::op::{Target, Values};
use blaze_lir::{Block, BlockKind, Flags, Func, IntCond, Op, Ty, Value, View, verify_in};
use blaze_own::cap::{Soa, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

use super::{
    FixupSite, FuncWriter, NONE_U32, StageBOptError, const_int_of, eval_icmp, guard_vec,
    invert_icmp, sign_extend, swap_icmp, width_mask,
};

// Operations outside the transfer, folding and control-flow cases of this pass.
// Name each one so a new opcode requires a decision here.
macro_rules! other_egraph_ops {
    () => {
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
         | Op::Uninit | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat
         | Op::UsubSat | Op::SsubSat | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
         | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt
         | Op::Bswap | Op::Bitrev | Op::Fcmp | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi
         | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem
         | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs
         | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd
         | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed
         | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::Memcpy
         | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw
         | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
         | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
         | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul
         | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather
         | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Project
         | Op::ReturnAddress | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect
         | Op::TailCall | Op::TailCallIndirect | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast
         | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample
         | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore
    };
}

/// Deterministic O(N) fuel bounds for [`optimize_egraph_and_bce`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EgraphBceFuel {
    /// Maximum extra e-nodes synthesized per input instruction.
    pub max_enodes_per_inst: u32,
    /// Hard ceiling on total e-nodes allocated for one function.
    pub max_total_enodes: u32,
    /// Hard ceiling on total rewrites applied in one pass.
    pub max_rewrites: u32,
    /// Maximum monotone dataflow rounds for known-bits + interval propagation.
    pub max_dataflow_rounds: u32,
}

impl Default for EgraphBceFuel {
    fn default() -> Self {
        Self {
            max_enodes_per_inst: 4,
            max_total_enodes: 16_384,
            max_rewrites: 8_192,
            max_dataflow_rounds: 4,
        }
    }
}

impl EgraphBceFuel {
    pub const fn aggressive() -> Self {
        Self {
            max_enodes_per_inst: 6,
            max_total_enodes: 32_768,
            max_rewrites: 16_384,
            max_dataflow_rounds: 6,
        }
    }
}

/// Maximum treewidth solved by exact bottom-up Statewalk DP before falling back to
/// bounded DAG-aware greedy extraction (bag size `<= 7`, `<= 128` bitmask states per bag).
pub const MAX_EXTRACTION_TREEWIDTH: usize = 6;

/// Telemetry counters returned by [`optimize_egraph_and_bce`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EgraphBceStats {
    pub egraph_rewrites_applied: u32,
    /// Number of rewrites applied directly by the Lean-4-verified rule table (`verified_rules.rs`).
    pub verified_rules_applied: u32,
    pub bce_checks_eliminated: u32,
    /// Number of folds, rewrites, or bounds-check eliminations enabled by dominator-scoped
    /// colored branch/switch facts (`x == c`, `x == y`, bitmasks, `i < len`).
    pub colored_branch_facts_used: u32,
    /// Number of non-trivial multi-choice E-Graph components extracted by exact Treewidth DP.
    pub treewidth_dp_extractions: u32,
    /// Total exact DAG cost units saved by Treewidth DP relative to local tree-greedy extraction.
    pub treewidth_dp_cost_saved: u32,
    /// Components exceeding [`MAX_EXTRACTION_TREEWIDTH`] (or component class cap) that fell back
    /// to bounded DAG-aware greedy extraction.
    pub treewidth_dp_fallbacks: u32,
    pub tagphi_promoted: u32,
    pub bump_rewrites: u32,
    pub slicecmp_inlined: u32,
    pub switch_lut_emitted: u32,
}

/// Output of [`optimize_egraph_and_bce`].
pub struct EgraphBceOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub stats: EgraphBceStats,
    pub changed: bool,
}

/// Zero-cost strategy trait for DST planted-bug controls (Rule 78).
pub(crate) trait EgraphBcePlantPolicy {
    /// When `true` (test-only control), intentionally mis-proves `a <= b` as `a < b`.
    #[cfg(test)]
    const PLANT_UNSOUND_BCE: bool;
    /// When `true` (test-only control), intentionally leaks colored branch facts to sibling
    /// branches sharing the same immediate dominator.
    #[cfg(test)]
    const PLANT_LEAK_COLOR_ACROSS_BRANCHES: bool;
}

/// Production policy: zero planted bugs.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct NoBcePlant;

impl EgraphBcePlantPolicy for NoBcePlant {
    #[cfg(test)]
    const PLANT_UNSOUND_BCE: bool = false;
    #[cfg(test)]
    const PLANT_LEAK_COLOR_ACROSS_BRANCHES: bool = false;
}

/// Test-only planted-bug control: mis-proves `i <= len` as `i < len`.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct UnsoundBcePlant;

#[cfg(test)]
impl EgraphBcePlantPolicy for UnsoundBcePlant {
    const PLANT_UNSOUND_BCE: bool = true;
    const PLANT_LEAK_COLOR_ACROSS_BRANCHES: bool = false;
}

/// Test-only planted-bug control: leaks colored branch facts across sibling branches (`then` -> `else`).
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct LeakColorAcrossBranches;

#[cfg(test)]
impl EgraphBcePlantPolicy for LeakColorAcrossBranches {
    const PLANT_UNSOUND_BCE: bool = false;
    const PLANT_LEAK_COLOR_ACROSS_BRANCHES: bool = true;
}

// ---------------------------------------------------------------------------
// Bit-exact Known-Bits + Integer Interval Lattice
// ---------------------------------------------------------------------------

/// Per-value abstract domain combining bit-exact known bits (`zeros`/`ones`) with
/// unsigned `[umin, umax]` and signed `[smin, smax]` intervals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ValueFacts {
    /// Bit `k == 1` => bit `k` is provably `0`.
    zeros: u128,
    /// Bit `k == 1` => bit `k` is provably `1`.
    ones: u128,
    umin: u128,
    umax: u128,
    smin: i128,
    smax: i128,
}

impl ValueFacts {
    fn top(width: u32) -> Self {
        let mask = width_mask(width);
        let (smin, smax) = signed_bounds(width);
        Self { zeros: !mask, ones: 0, umin: 0, umax: mask, smin, smax }
    }

    fn constant(val: u128, width: u32) -> Self {
        let mask = width_mask(width);
        let v = val & mask;
        let s = sign_extend(v, width);
        Self { zeros: (!v) | !mask, ones: v, umin: v, umax: v, smin: s, smax: s }
    }

    /// Reconciles known bits and unsigned/signed intervals to tighten both sides.
    fn tighten(mut self, width: u32) -> Self {
        let mask = width_mask(width);
        // Any bit outside `width` is always 0.
        self.zeros |= !mask;
        self.ones &= mask;
        // Maintain soundness invariant: no bit can be both 0 and 1.
        if (self.zeros & self.ones) != 0 {
            return Self::top(width);
        }
        // Known-bits imply unsigned bounds [ones, !zeros & mask].
        let kb_min = self.ones;
        let kb_max = (!self.zeros) & mask;
        if self.umin < kb_min {
            self.umin = kb_min;
        }
        if self.umax > kb_max {
            self.umax = kb_max;
        }
        if self.umin > self.umax {
            return Self::top(width);
        }
        // Leading zero bits implied by umax.
        if width > 0 && self.umax < mask {
            let lead = leading_zeros_in_width(self.umax, width);
            if lead > 0 {
                let high_mask = mask & !width_mask(width - lead);
                self.zeros |= high_mask;
            }
        }
        // Exact single-value interval yields exact known bits.
        if self.umin == self.umax {
            return Self::constant(self.umin, width);
        }
        // If sign bit is known 0, signed and unsigned intervals coincide.
        if width > 0 {
            let sign_bit = 1u128 << (width - 1);
            if (self.zeros & sign_bit) != 0 {
                let lo = self.umin as i128;
                let hi = self.umax as i128;
                if self.smin < lo {
                    self.smin = lo;
                }
                if self.smax > hi {
                    self.smax = hi;
                }
            }
            if self.smin >= 0 && self.smax >= self.smin {
                self.zeros |= sign_bit;
                let lo = self.smin as u128;
                let hi = self.smax as u128;
                if self.umin < lo {
                    self.umin = lo;
                }
                if self.umax > hi {
                    self.umax = hi;
                }
            }
        }
        if self.smin > self.smax || self.umin > self.umax || (self.zeros & self.ones) != 0 {
            return Self::top(width);
        }
        self
    }

    fn join(self, other: Self, width: u32) -> Self {
        Self {
            zeros: self.zeros & other.zeros,
            ones: self.ones & other.ones,
            umin: self.umin.min(other.umin),
            umax: self.umax.max(other.umax),
            smin: self.smin.min(other.smin),
            smax: self.smax.max(other.smax),
        }
        .tighten(width)
    }

    /// Soundly intersects two abstract domains for branch-color refinement.
    /// Returns `None` if the intersection is empty (unreachable / contradictory path).
    fn meet(self, other: Self, width: u32) -> Option<Self> {
        let mask = width_mask(width);
        let zeros = self.zeros | other.zeros | !mask;
        let ones = (self.ones | other.ones) & mask;
        if (zeros & ones) != 0 {
            return None;
        }
        let mut umin = self.umin.max(other.umin).max(ones);
        let mut umax = self.umax.min(other.umax).min((!zeros) & mask);
        if umin > umax {
            return None;
        }
        let mut smin = self.smin.max(other.smin);
        let mut smax = self.smax.min(other.smax);
        if smin > smax {
            return None;
        }
        let mut out = Self { zeros, ones, umin, umax, smin, smax };
        if width > 0 {
            let sign_bit = 1u128 << (width - 1);
            if (out.zeros & sign_bit) != 0 {
                smin = smin.max(umin as i128);
                smax = smax.min(umax as i128);
            }
            if (out.ones & sign_bit) != 0 {
                smax = smax.min(-1);
                umin = umin.max(sign_bit);
            }
            if smin >= 0 {
                out.zeros |= sign_bit;
                umin = umin.max(smin as u128);
                umax = umax.min(smax as u128);
            }
            if smax < 0 {
                out.ones |= sign_bit;
                umin = umin.max(sign_bit);
            }
        }
        if (out.zeros & out.ones) != 0 || umin > umax || smin > smax {
            return None;
        }
        out.umin = umin;
        out.umax = umax;
        out.smin = smin;
        out.smax = smax;
        if umin == umax {
            let exact = Self::constant(umin, width);
            if (exact.zeros & out.ones) != 0 || (exact.ones & out.zeros) != 0 {
                return None;
            }
            if exact.smin < smin || exact.smax > smax {
                return None;
            }
            return Some(exact);
        }
        if width > 0 && umax < mask {
            let lead = leading_zeros_in_width(umax, width);
            if lead > 0 {
                let high_mask = mask & !width_mask(width - lead);
                out.zeros |= high_mask;
            }
        }
        if (out.zeros & out.ones) != 0 {
            return None;
        }
        Some(out)
    }

    fn as_const(self) -> Option<u128> {
        if self.umin == self.umax { Some(self.umin) } else { None }
    }
}

/// Refines `base` for `x` given a branch guard `cond(x, c)` at `width` bits.
fn refine_facts_from_icmp_const(
    base: ValueFacts,
    cond: IntCond,
    c: u128,
    width: u32,
) -> Option<ValueFacts> {
    let mask = width_mask(width);
    let vc = c & mask;
    let sc = sign_extend(vc, width);
    let (smin_b, smax_b) = signed_bounds(width);
    let mut delta = ValueFacts::top(width);
    match cond {
        IntCond::Eq => return base.meet(ValueFacts::constant(vc, width), width),
        IntCond::Ne => {
            if vc == 0 {
                delta.umin = 1;
            } else if vc == mask {
                delta.umax = mask - 1;
            }
            if sc == smin_b {
                delta.smin = smin_b.saturating_add(1);
            } else if sc == smax_b {
                delta.smax = smax_b.saturating_sub(1);
            }
        }
        IntCond::Ult => {
            if vc == 0 {
                return None;
            }
            delta.umax = vc - 1;
        }
        IntCond::Ule => {
            delta.umax = vc;
        }
        IntCond::Ugt => {
            if vc == mask {
                return None;
            }
            delta.umin = vc + 1;
        }
        IntCond::Uge => {
            delta.umin = vc;
        }
        IntCond::Slt => {
            if sc == smin_b {
                return None;
            }
            delta.smax = sc - 1;
        }
        IntCond::Sle => {
            delta.smax = sc;
        }
        IntCond::Sgt => {
            if sc == smax_b {
                return None;
            }
            delta.smin = sc + 1;
        }
        IntCond::Sge => {
            delta.smin = sc;
        }
    }
    base.meet(delta, width)
}

#[inline]
fn signed_bounds(width: u32) -> (i128, i128) {
    match width {
        0 => (0, 0),
        1..=127 => {
            let half = 1i128 << (width - 1);
            (-half, half - 1)
        }
        128.. => (i128::MIN, i128::MAX),
    }
}

#[inline]
fn leading_zeros_in_width(val: u128, width: u32) -> u32 {
    if width == 0 {
        return 0;
    }
    let masked = val & width_mask(width);
    if masked == 0 {
        return width;
    }
    let lz = masked.leading_zeros();
    let skip = 128 - width;
    lz.saturating_sub(skip)
}

/// Evaluates `cond(a, b)` purely from known-bits & intervals, returning `Some(true/false)`
/// only when provably invariant across every concrete value in both domains.
fn prove_icmp_from_facts(cond: IntCond, a: ValueFacts, b: ValueFacts) -> Option<bool> {
    if let (Some(ca), Some(cb)) = (a.as_const(), b.as_const()) {
        // Constants: width does not affect unsigned/signed compare once normalized in ValueFacts.
        return Some(match cond {
            IntCond::Eq => ca == cb,
            IntCond::Ne => ca != cb,
            IntCond::Ult => ca < cb,
            IntCond::Ule => ca <= cb,
            IntCond::Ugt => ca > cb,
            IntCond::Uge => ca >= cb,
            IntCond::Slt => a.smin < b.smin,
            IntCond::Sle => a.smin <= b.smin,
            IntCond::Sgt => a.smin > b.smin,
            IntCond::Sge => a.smin >= b.smin,
        });
    }
    match cond {
        IntCond::Eq => {
            // Known-bits conflict or disjoint intervals => definitely not equal.
            if (a.ones & b.zeros) != 0
                || (a.zeros & b.ones) != 0
                || a.umax < b.umin
                || b.umax < a.umin
                || a.smax < b.smin
                || b.smax < a.smin
            {
                Some(false)
            } else {
                None
            }
        }
        IntCond::Ne => prove_icmp_from_facts(IntCond::Eq, a, b).map(|v| !v),
        IntCond::Ult => {
            if a.umax < b.umin {
                Some(true)
            } else if a.umin >= b.umax {
                Some(false)
            } else {
                None
            }
        }
        IntCond::Ule => {
            if a.umax <= b.umin {
                Some(true)
            } else if a.umin > b.umax {
                Some(false)
            } else {
                None
            }
        }
        IntCond::Ugt => prove_icmp_from_facts(IntCond::Ult, b, a),
        IntCond::Uge => prove_icmp_from_facts(IntCond::Ule, b, a),
        IntCond::Slt => {
            if a.smax < b.smin {
                Some(true)
            } else if a.smin >= b.smax {
                Some(false)
            } else {
                None
            }
        }
        IntCond::Sle => {
            if a.smax <= b.smin {
                Some(true)
            } else if a.smin > b.smax {
                Some(false)
            } else {
                None
            }
        }
        IntCond::Sgt => prove_icmp_from_facts(IntCond::Slt, b, a),
        IntCond::Sge => prove_icmp_from_facts(IntCond::Sle, b, a),
    }
}

fn transfer_op(view: View<'_>, inst: usize, facts: &Soa<(u128, u128, u128, u128, i128, i128)>) -> ValueFacts {
    let ty = view.ty(Value(inst as u32));
    if !ty.is_scalar() || !ty.is_int() {
        return ValueFacts::top(64);
    }
    let width = ty.bits(view.head.ptr_bits);
    let mask = width_mask(width);
    let get = |v: Value| -> ValueFacts {
        let idx = v.index();
        let (zs, os, umins, umaxs, smins, smaxs) = facts.columns();
        ValueFacts {
            zeros: zs[idx],
            ones: os[idx],
            umin: umins[idx],
            umax: umaxs[idx],
            smin: smins[idx],
            smax: smaxs[idx],
        }
    };

    if let Some((c, w)) = const_int_of(view, inst) {
        return ValueFacts::constant(c, w);
    }

    let op = view.op(inst);
    let mut o = view.operands(inst);
    match op {
        Op::And => {
            let a = get(o.value());
            let b = get(o.value());
            let zeros = a.zeros | b.zeros;
            let ones = a.ones & b.ones;
            let umax = a.umax.min(b.umax).min((!zeros) & mask);
            ValueFacts {
                zeros,
                ones,
                umin: ones,
                umax,
                smin: signed_bounds(width).0,
                smax: signed_bounds(width).1,
            }
            .tighten(width)
        }
        Op::Or => {
            let a = get(o.value());
            let b = get(o.value());
            let zeros = a.zeros & b.zeros;
            let ones = a.ones | b.ones;
            let umin = a.umin.max(b.umin).max(ones);
            let umax = (!zeros) & mask;
            ValueFacts {
                zeros,
                ones,
                umin,
                umax,
                smin: signed_bounds(width).0,
                smax: signed_bounds(width).1,
            }
            .tighten(width)
        }
        Op::Xor => {
            let a = get(o.value());
            let b = get(o.value());
            let zeros = (a.zeros & b.zeros) | (a.ones & b.ones);
            let ones = (a.zeros & b.ones) | (a.ones & b.zeros);
            ValueFacts {
                zeros,
                ones,
                umin: ones,
                umax: (!zeros) & mask,
                smin: signed_bounds(width).0,
                smax: signed_bounds(width).1,
            }
            .tighten(width)
        }
        Op::Not => {
            let a = get(o.value());
            let zeros = a.ones | !mask;
            let ones = a.zeros & mask;
            ValueFacts {
                zeros,
                ones,
                umin: ones,
                umax: (!zeros) & mask,
                smin: signed_bounds(width).0,
                smax: signed_bounds(width).1,
            }
            .tighten(width)
        }
        Op::Add => {
            let a = get(o.value());
            let b = get(o.value());
            let (umin, umax) = match a.umax.checked_add(b.umax) {
                Some(hi) if hi <= mask => (a.umin + b.umin, hi),
                Some(_) | None => (0, mask),
            };
            let (smin_b, smax_b) = signed_bounds(width);
            let (smin, smax) = match (a.smin.checked_add(b.smin), a.smax.checked_add(b.smax)) {
                (Some(lo), Some(hi)) if lo >= smin_b && hi <= smax_b => (lo, hi),
                (Some(_), Some(_)) | (None, _) | (Some(_), None) => (smin_b, smax_b),
            };
            // Low-bit zero propagation through carry-free trailing zeros.
            let tz = a.zeros.trailing_ones().min(b.zeros.trailing_ones()).min(width);
            let low_zeros = width_mask(tz);
            ValueFacts { zeros: low_zeros | !mask, ones: 0, umin, umax, smin, smax }.tighten(width)
        }
        Op::Sub => {
            let a = get(o.value());
            let b = get(o.value());
            let (umin, umax) = if a.umin >= b.umax {
                (a.umin - b.umax, a.umax - b.umin)
            } else {
                (0, mask)
            };
            let (smin_b, smax_b) = signed_bounds(width);
            let (smin, smax) = match (a.smin.checked_sub(b.smax), a.smax.checked_sub(b.smin)) {
                (Some(lo), Some(hi)) if lo >= smin_b && hi <= smax_b => (lo, hi),
                (Some(_), Some(_)) | (None, _) | (Some(_), None) => (smin_b, smax_b),
            };
            ValueFacts { zeros: !mask, ones: 0, umin, umax, smin, smax }.tighten(width)
        }
        Op::Mul => {
            let a = get(o.value());
            let b = get(o.value());
            let (umin, umax) = match a.umax.checked_mul(b.umax) {
                Some(hi) if hi <= mask => (a.umin * b.umin, hi),
                Some(_) | None => (0, mask),
            };
            let tz = a.zeros.trailing_ones().saturating_add(b.zeros.trailing_ones()).min(width);
            let low_zeros = width_mask(tz);
            let (smin_b, smax_b) = signed_bounds(width);
            ValueFacts { zeros: low_zeros | !mask, ones: 0, umin, umax, smin: smin_b, smax: smax_b }
                .tighten(width)
        }
        Op::Shl => {
            let a = get(o.value());
            let b = get(o.value());
            if let Some(sh_raw) = b.as_const() {
                let sh = (sh_raw as u32) & (width - 1);
                if sh == 0 {
                    return a;
                }
                let zeros = (a.zeros.checked_shl(sh).unwrap_or(0) | width_mask(sh)) | !mask;
                let ones = (a.ones.checked_shl(sh).unwrap_or(0)) & mask;
                let (umin, umax) = if sh < width && (a.umax >> (width - sh)) == 0 {
                    (a.umin << sh, a.umax << sh)
                } else {
                    (ones, (!zeros) & mask)
                };
                let (smin_b, smax_b) = signed_bounds(width);
                ValueFacts { zeros, ones, umin, umax, smin: smin_b, smax: smax_b }.tighten(width)
            } else {
                ValueFacts::top(width)
            }
        }
        Op::Lshr => {
            let a = get(o.value());
            let b = get(o.value());
            if let Some(sh_raw) = b.as_const() {
                let sh = (sh_raw as u32) & (width - 1);
                let high_zeros = if sh == 0 { 0 } else { mask & !width_mask(width - sh) };
                let zeros = (a.zeros >> sh) | high_zeros | !mask;
                let ones = (a.ones >> sh) & mask;
                let (smin_b, smax_b) = signed_bounds(width);
                ValueFacts {
                    zeros,
                    ones,
                    umin: a.umin >> sh,
                    umax: a.umax >> sh,
                    smin: smin_b,
                    smax: smax_b,
                }
                .tighten(width)
            } else {
                ValueFacts::top(width)
            }
        }
        Op::Urem => {
            let a = get(o.value());
            let b = get(o.value());
            let umax = if b.umax > 0 { a.umax.min(b.umax - 1) } else { mask };
            let (smin_b, smax_b) = signed_bounds(width);
            ValueFacts { zeros: !mask, ones: 0, umin: 0, umax, smin: smin_b, smax: smax_b }
                .tighten(width)
        }
        Op::Udiv => {
            let a = get(o.value());
            let b = get(o.value());
            let umin = if b.umax > 0 { a.umin / b.umax } else { 0 };
            let umax = if b.umin > 0 { a.umax / b.umin } else { a.umax };
            let (smin_b, smax_b) = signed_bounds(width);
            ValueFacts { zeros: !mask, ones: 0, umin, umax, smin: smin_b, smax: smax_b }
                .tighten(width)
        }
        Op::Umin => {
            let a = get(o.value());
            let b = get(o.value());
            let (smin_b, smax_b) = signed_bounds(width);
            ValueFacts {
                zeros: !mask,
                ones: 0,
                umin: a.umin.min(b.umin),
                umax: a.umax.min(b.umax),
                smin: smin_b,
                smax: smax_b,
            }
            .tighten(width)
        }
        Op::Umax => {
            let a = get(o.value());
            let b = get(o.value());
            let (smin_b, smax_b) = signed_bounds(width);
            ValueFacts {
                zeros: !mask,
                ones: 0,
                umin: a.umin.max(b.umin),
                umax: a.umax.max(b.umax),
                smin: smin_b,
                smax: smax_b,
            }
            .tighten(width)
        }
        Op::Smin => {
            let a = get(o.value());
            let b = get(o.value());
            ValueFacts {
                zeros: !mask,
                ones: 0,
                umin: 0,
                umax: mask,
                smin: a.smin.min(b.smin),
                smax: a.smax.min(b.smax),
            }
            .tighten(width)
        }
        Op::Smax => {
            let a = get(o.value());
            let b = get(o.value());
            ValueFacts {
                zeros: !mask,
                ones: 0,
                umin: 0,
                umax: mask,
                smin: a.smin.max(b.smin),
                smax: a.smax.max(b.smax),
            }
            .tighten(width)
        }
        Op::Zext => {
            let src_v = o.value();
            let src_w = view.ty(src_v).bits(view.head.ptr_bits);
            let a = get(src_v);
            let high_zeros = mask & !width_mask(src_w);
            let (smin_b, smax_b) = signed_bounds(width);
            ValueFacts {
                zeros: a.zeros | high_zeros | !mask,
                ones: a.ones & width_mask(src_w),
                umin: a.umin,
                umax: a.umax,
                smin: smin_b,
                smax: smax_b,
            }
            .tighten(width)
        }
        Op::Trunc => {
            let a = get(o.value());
            let zeros = (a.zeros & mask) | !mask;
            let ones = a.ones & mask;
            let (umin, umax) = if a.umax <= mask { (a.umin, a.umax) } else { (ones, (!zeros) & mask) };
            let (smin_b, smax_b) = signed_bounds(width);
            ValueFacts { zeros, ones, umin, umax, smin: smin_b, smax: smax_b }.tighten(width)
        }
        Op::Select => {
            let cond = get(o.value());
            let a = get(o.value());
            let b = get(o.value());
            match cond.as_const() {
                Some(1) => a,
                Some(0) => b,
                Some(2..) | None => a.join(b, width),
            }
        }
        Op::Icmp => {
            let cond = o.int_cond();
            let a_v = o.value();
            let b_v = o.value();
            if view.ty(a_v).is_int() {
                let a = get(a_v);
                let b = get(b_v);
                if let Some(res) = prove_icmp_from_facts(cond, a, b) {
                    return ValueFacts::constant(u128::from(res), 1);
                }
            }
            ValueFacts::top(1)
        }
        other_egraph_ops!() | Op::Neg | Op::Sdiv | Op::Srem | Op::Ashr | Op::Sext | Op::SlotLive
         | Op::SlotDead | Op::Load | Op::Store | Op::Asm | Op::FrameAddress | Op::StackPointer | Op::Jump
         | Op::Br | Op::Switch | Op::Return | Op::AsmBr => ValueFacts::top(width),
    }
}

// ---------------------------------------------------------------------------
// Relational & SCEV Loop-Trip Bounds Facts
// ---------------------------------------------------------------------------

/// A relational comparison fact `lhs <cond> rhs` guaranteed to hold in every block
/// dominated by `dom_block` (and, when `after_inst` is `Some(i)`, strictly after instruction `i`
/// within `dom_block`).
#[derive(Clone, Copy, Debug)]
struct RelFact {
    dom_block: u32,
    after_inst: Option<usize>,
    cond: IntCond,
    lhs: u32,
    rhs: u32,
    /// `true` if derived transitively from a colored branch guard.
    from_colored_branch: bool,
}

// ---------------------------------------------------------------------------
// Colored / Versioned Branch-Fact Layer (Dominator-Tree Scoped, Zero Duplication)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Default)]
struct SlotTagHistory {
    escapes: bool,
    last_write: Option<(u32, usize)>,
}

fn direct_slot(view: View<'_>, ptr: Value) -> Option<u32> {
    (view.op(ptr.index()) == Op::SlotAddr).then(|| view.operands(ptr.index()).slot().0)
}

/// Include lifetime markers among the writes. Any use beyond a direct memory address
/// disqualifies the whole slot, including uses of another SlotAddr naming the same slot.
fn slot_tag_history(view: View<'_>, alloc: Alloc<'_>) -> Vec<SlotTagHistory> {
    let mut slots = with alloc = alloc {
        Vec::from_elem(SlotTagHistory::default(), view.slots.len())
    };
    if slots.is_empty() {
        return slots;
    }
    let mut stack_observable = false;
    for (slot, rec) in slots.as_mut_slice().iter_mut().zip(view.slots) {
        slot.escapes = rec.kind == SlotKind::WorkgroupShared as u8;
    }
    for b in 0..view.blocks() as u32 {
        for inst in view.block(Block(b)) {
            let mut o = view.operands(inst);
            let mut written = None;
            let address = match view.op(inst) {
                Op::Load => Some(o.value()),
                Op::Store => {
                    let val = o.value();
                    if let Some(slot) = direct_slot(view, val) {
                        slots[slot as usize].escapes = true;
                    }
                    let ptr = o.value();
                    written = direct_slot(view, ptr);
                    Some(ptr)
                }
                Op::SlotLive | Op::SlotDead => {
                    written = Some(o.slot().0);
                    None
                }
                Op::Asm | Op::AsmBr | Op::StackPointer | Op::FrameAddress => {
                    stack_observable = true;
                    None
                }
                other_egraph_ops!() | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
                 | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
                 | Op::Ashr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select | Op::Zext
                 | Op::Sext | Op::Trunc | Op::Jump | Op::Br | Op::Switch | Op::Return => None,
            };
            if let Some(slot) = written {
                let history = &mut slots[slot as usize];
                let block = match history.last_write {
                    Some((previous, _)) if previous != b => NONE_U32,
                    Some(_) | None => b,
                };
                history.last_write = Some((block, inst));
            }
            view.each_value(inst, |v| {
                if address != Some(Value(v)) && let Some(slot) = direct_slot(view, Value(v)) {
                    slots[slot as usize].escapes = true;
                }
            });
        }
    }
    if stack_observable {
        for slot in slots.as_mut_slice() {
            slot.escapes = true;
        }
    }
    slots
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct SlotTag {
    slot: u32,
    offset: i32,
    ty: Ty,
}

fn slot_tag_load(view: View<'_>, inst: usize, slots: &[SlotTagHistory]) -> Option<SlotTag> {
    if view.op(inst) != Op::Load || view.flags(inst) != Flags::NONE {
        return None;
    }
    let ty = view.ty(Value(inst as u32));
    if !ty.is_scalar() || !ty.is_int() {
        return None;
    }
    let mut o = view.operands(inst);
    let slot = direct_slot(view, o.value())?;
    let offset = o.offset();
    let bytes = ty.bits(view.head.ptr_bits).div_ceil(8);
    let record = view.slots[slot as usize];
    if slots[slot as usize].escapes
        || offset < 0
        || u64::from(offset as u32) + u64::from(bytes) > u64::from(record.size)
    {
        return None;
    }
    if view.mem_attrs(inst).is_some_and(|attrs| {
        attrs.range != 0
            || attrs.bits != 0
            || attrs.pointee_align != 0
            || attrs.src_align != 0
            || attrs.align > record.align
            || u32::from(attrs.align) > (offset as u64).trailing_zeros()
    }) {
        return None;
    }
    Some(SlotTag { slot, offset, ty })
}

fn branch_slot_fact(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    slots: &[SlotTagHistory],
    source: u32,
    value: Value,
    const_val: u128,
) -> Option<ColoredFact> {
    let SlotTag { slot, offset, ty } = slot_tag_load(view, value.index(), slots)?;
    // The only writing block dominates the branch. Any path from that block to
    // a colored use must traverse the colored edge, refreshing the fact.
    let (writer, last) = slots[slot as usize].last_write?;
    if writer == NONE_U32
        || !cfg.dominates(writer, source)
        || !view.block(Block(source)).contains(&value.index())
        || (writer == source && last >= value.index())
    {
        return None;
    }
    Some(ColoredFact::SlotTagConst { slot, offset, const_val, width: ty.bits(view.head.ptr_bits) })
}

/// An overlapping write either supplies the whole tag or kills it.
fn slot_tag_write(view: View<'_>, inst: usize, tag: SlotTag) -> Option<Option<Value>> {
    let mut o = view.operands(inst);
    match view.op(inst) {
        Op::SlotLive | Op::SlotDead => (o.slot().0 == tag.slot).then_some(None),
        Op::Store => {
            let value = o.value();
            if direct_slot(view, o.value()) != Some(tag.slot) {
                return None;
            }
            let offset = o.offset();
            let ty = view.ty(value);
            if offset == tag.offset && ty == tag.ty {
                return Some(Some(value));
            }
            let bits = ty.bits(view.head.ptr_bits);
            if !ty.is_scalar() || bits == 0 {
                return Some(None);
            }
            let start = i64::from(offset);
            let end = start + i64::from(bits.div_ceil(8));
            let tag_start = i64::from(tag.offset);
            let tag_end = tag_start + i64::from(tag.ty.bits(view.head.ptr_bits).div_ceil(8));
            (start < tag_end && tag_start < end).then_some(None)
        }
        other_egraph_ops!() | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem
         | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Umin
         | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc
         | Op::Load | Op::Asm | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
         | Op::Return | Op::AsmBr => None,
    }
}

const MAX_TAG_PHIS: usize = 8;

/// One full CFG scan per candidate, capped independently of function size.
fn promote_enum_slot_tags<'a>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    limit: u32,
    alloc: Alloc<'a>,
) -> Result<Option<(Func<Alloc<'a>>, u32)>, StageBOptError> {
    if limit == 0 || view.slots.is_empty() || !view.ops.contains(&Op::Load.to_byte()) {
        return Ok(None);
    }
    let slots = guard_vec(slot_tag_history(view, alloc), alloc);
    let n = view.blocks();
    let mut nearest_merge = guard_vec(with alloc = alloc { Vec::from_elem(0u32, n) }, alloc);
    let mut phis = [(0u32, 0usize); MAX_TAG_PHIS];
    let mut phi_count = 0;
    let mut inputs = guard_vec(
        with alloc = alloc { Vec::from_elem([NONE_U32; MAX_TAG_PHIS], n) },
        alloc,
    );
    let mut replacements = guard_vec(
        with alloc = alloc { Vec::from_elem(u8::MAX, view.len()) },
        alloc,
    );
    let mut writes = guard_vec(
        with alloc = alloc { Vec::from_elem((usize::MAX, None::<Value>), n) },
        alloc,
    );
    let mut dirty = guard_vec(with alloc = alloc { Vec::from_elem(false, n) }, alloc);
    let mut work = guard_vec(with alloc = alloc { Vec::with_capacity(n) }, alloc);
    for &b in &cfg.rpo {
        if b != 0 {
            nearest_merge[b as usize] = if cfg.preds(b).len() >= 2
                && cfg.preds(b).iter().all(|&p| {
                    matches!(view.op(view.terminator(Block(p))), Op::Jump | Op::Br)
                })
            {
                b
            } else {
                nearest_merge[cfg.idom(b) as usize]
            };
        }
    }

    let mut attempts = limit.min(MAX_TAG_PHIS as u32);
    let mut promoted = 0;
    'candidates: for &b in &cfg.rpo {
        let merge = nearest_merge[b as usize];
        if merge == 0 {
            continue;
        }
        for inst in view.block(Block(b)) {
            if attempts == 0 || promoted == limit {
                break 'candidates;
            }
            if replacements[inst] != u8::MAX {
                continue;
            }
            let Some(tag) = slot_tag_load(view, inst, slots.as_slice()) else { continue };
            attempts -= 1;
            for &block in &cfg.rpo {
                let mut first = usize::MAX;
                let mut last_value = None;
                for at in view.block(Block(block)) {
                    if let Some(value) = slot_tag_write(view, at, tag) {
                        first = first.min(at);
                        last_value = value;
                    }
                }
                writes[block as usize] = (first, last_value);
            }
            if cfg.preds(merge).iter().any(|&p| writes[p as usize].1.is_none()) {
                continue;
            }

            // A write can poison successors until the next visit to the merge,
            // where the incoming edge supplies a fresh value.
            dirty.as_mut_slice().fill(false);
            for &block in &cfg.rpo {
                if writes[block as usize].0 != usize::MAX && cfg.dominates(merge, block) {
                    with alloc = alloc { work.push(block); }
                }
            }
            while let Some(block) = work.pop() {
                for &succ in cfg.succs(block) {
                    if succ != merge && cfg.dominates(merge, succ) && !dirty[succ as usize] {
                        dirty[succ as usize] = true;
                        with alloc = alloc { work.push(succ); }
                    }
                }
            }
            if dirty[b as usize] || inst >= writes[b as usize].0 {
                continue;
            }
            let phi = phi_count;
            phis[phi] = (merge, inst);
            phi_count += 1;
            for &pred in cfg.preds(merge) {
                let value = writes[pred as usize].1.expect("checked tag input");
                inputs[pred as usize][phi] = value.0;
            }
            for &block in &cfg.rpo {
                if dirty[block as usize] || !cfg.dominates(merge, block) {
                    continue;
                }
                for at in view.block(Block(block)).take_while(|&at| at < writes[block as usize].0) {
                    if replacements[at] == u8::MAX
                        && slot_tag_load(view, at, slots.as_slice()) == Some(tag)
                    {
                        replacements[at] = phi as u8;
                        promoted += 1;
                        if promoted == limit {
                            break 'candidates;
                        }
                    }
                }
            }
        }
    }
    if promoted == 0 {
        return Ok(None);
    }

    let mut writer = FuncWriter::from_tables(view, alloc);
    let mut blocks = guard_vec(with alloc = alloc { Vec::from_elem(NONE_U32, n) }, alloc);
    let mut values = guard_vec(with alloc = alloc { Vec::from_elem(NONE_U32, view.len()) }, alloc);
    let mut params = [NONE_U32; MAX_TAG_PHIS];
    let phis = &phis[..phi_count];
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(view.len() / 4 + 8) }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n + 8) }, alloc);
    for &b in &cfg.rpo {
        let block = Block(b);
        blocks[b as usize] = writer.begin_block(view.block_kind(block)).0;
        let params_end = view.params(block).end;
        for inst in view.block(block) {
            if inst == params_end {
                for (phi, &(merge, load)) in phis.iter().enumerate() {
                    if merge == b {
                        params[phi] = writer.param(view.ty(Value(load as u32)), view.locs[load]).0;
                    }
                }
            }
            let phi = replacements[inst];
            if phi != u8::MAX {
                values[inst] = params[phi as usize];
                continue;
            }
            let op = view.op(inst);
            if inst == view.terminator(block)
                && inputs[b as usize][..phi_count].iter().any(|&v| v != NONE_U32)
            {
                let mut o = view.operands(inst);
                let start = writer.func.extra.len();
                if op == Op::Br {
                    let cond = o.value();
                    writer.func.extra.push(values[cond.index()]);
                    if values[cond.index()] == NONE_U32 {
                        with alloc = alloc { val_fixups.push((FixupSite::Extra(start), cond.0)); }
                    }
                }
                let edge_count = if op == Op::Br { 2 } else { 1 };
                for _ in 0..edge_count {
                    let target = o.target();
                    let tags = phis.iter().zip(inputs[b as usize]).filter_map(|(&(merge, _), v)| {
                        (target.block.0 == merge).then_some(Value(v))
                    });
                    let at = writer.func.extra.len();
                    let dest = blocks[target.block.index()];
                    writer.func.extra.push(dest);
                    writer.func.extra.push((target.args.len() + tags.clone().count()) as u32);
                    if dest == NONE_U32 {
                        with alloc = alloc { blk_fixups.push((FixupSite::Extra(at), target.block.0)); }
                    }
                    for (i, arg) in target.args.iter().chain(tags).enumerate() {
                        let mapped = values[arg.index()];
                        writer.func.extra.push(mapped);
                        if mapped == NONE_U32 {
                            with alloc = alloc { val_fixups.push((FixupSite::Extra(at + 2 + i), arg.0)); }
                        }
                    }
                }
                writer.push_raw(op, view.flags(inst), Ty::NONE, start as u32, 0, view.locs[inst]);
                continue;
            }
            let value = writer.copy_inst_remapped(
                view, inst, None,
                |v| values[v as usize], |b| blocks[b as usize],
                |s| s, |r| r, |s| s, |a| a,
                |site, v| with alloc = alloc { val_fixups.push((site, v)); },
                |site, b| with alloc = alloc { blk_fixups.push((site, b)); },
            );
            values[inst] = value.0;
        }
    }
    for &(site, v) in val_fixups.as_slice() {
        writer.patch(site, values[v as usize]);
    }
    for &(site, b) in blk_fixups.as_slice() {
        writer.patch(site, blocks[b as usize]);
    }
    Ok(Some((writer.finish_verified("egraph_bce_tagphi")?, promoted)))
}

/// A path-scoped fact attached to one block color (strictly valid in `color` and all blocks
/// dominated by `color`, never mutating the uncolored base E-Graph or leaking to siblings/merges).
#[derive(Clone, Copy, Debug)]
enum ColoredFact {
    /// Path-local equality `val == const_val` (e.g. `if x == 0`, `match opt_tag { Some => ... }`).
    EqConst { val: u32, const_val: u128, width: u32 },
    SlotTagConst { slot: u32, offset: i32, const_val: u128, width: u32 },
    /// Path-local variable equality `a == b` (color-scoped e-class union).
    EqVar { a: u32, b: u32 },
    /// Path-local tightened known-bits & integer interval (e.g. `x < 8`, `(x & mask) == c`).
    RangeRefine { val: u32, refined: ValueFacts, width: u32 },
    /// Path-local relational guard `cond(lhs, rhs)` (e.g. `i < len`).
    Rel { cond: IntCond, lhs: u32, rhs: u32 },
}

/// Lightweight dominator-tree branch-color scope table stored in flat CSR `cap::Vec`s.
///
/// Each reachable block `b` owns color `b` whose parent is `cfg.idom(b)`. Querying at `at_block`
/// walks strictly along `at_block`'s dominator chain (`O(dom_depth)`), so sibling branches and
/// post-diamond merge blocks are isolated by construction.
struct ColoredBranchLayer {
    facts: Vec<ColoredFact>,
    /// CSR offsets of length `n_blocks + 1`: facts for block `b` live at `block_start[b]..block_start[b+1]`.
    block_start: Vec<u32>,
    /// Immediate dominator (`color_parent[0] = NONE_U32`).
    color_parent: Vec<u32>,
}

impl ColoredBranchLayer {
    fn drop_with_alloc(self, alloc: Alloc<'_>) {
        self.facts.drop_with(alloc);
        self.block_start.drop_with(alloc);
        self.color_parent.drop_with(alloc);
    }

    #[inline]
    fn facts_for_color(&self, block: u32) -> &[ColoredFact] {
        let b = block as usize;
        let start = self.block_start[b] as usize;
        let end = self.block_start[b + 1] as usize;
        &self.facts.as_slice()[start..end]
    }

    /// Visits every color scope active at `at_block` (walking up the dominator tree).
    /// Returns early as soon as `f` returns `true`.
    #[inline]
    fn for_each_active_color<P: EgraphBcePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        at_block: u32,
        mut f: impl FnMut(u32) -> bool,
    ) {
        let max_steps = self.color_parent.len();
        let mut cur = at_block;
        for _ in 0..max_steps {
            if (cur as usize) >= self.color_parent.len() {
                break;
            }
            if f(cur) {
                return;
            }
            let parent = self.color_parent[cur as usize];
            #[cfg(test)]
            if P::PLANT_LEAK_COLOR_ACROSS_BRANCHES && parent != NONE_U32 {
                // Planted-bug control: erroneously visit sibling branch colors sharing `parent`!
                for &sib in cfg.dom_children(parent) {
                    if sib != cur && (sib as usize) < self.color_parent.len() && f(sib) {
                        return;
                    }
                }
            }
            #[cfg(not(test))]
            let _ = cfg;
            if parent == NONE_U32 || parent == cur {
                break;
            }
            cur = parent;
        }
    }

    /// Harvests dominator-scoped colored facts from single-predecessor `Op::Br` edges and
    /// unique single-predecessor `Op::Switch` arms (`match` / enum tag guards).
    fn build(
        view: View<'_>,
        cfg: &CfgAnalysis<Alloc<'_>>,
        facts_table: &Soa<(u128, u128, u128, u128, i128, i128)>,
        slots: &[SlotTagHistory],
        fact_cap: usize,
        alloc: Alloc<'_>,
    ) -> Self {
        let n_blocks = view.blocks();
        let mut color_parent = with alloc = alloc { Vec::from_elem(NONE_U32, n_blocks) };
        for &b_u32 in &cfg.rpo {
            if b_u32 != 0 && (b_u32 as usize) < n_blocks {
                color_parent[b_u32 as usize] = cfg.idom(b_u32);
            }
        }

        let mut raw = guard_vec(with alloc = alloc { Vec::<(u32, ColoredFact)>::new() }, alloc);
        let push_raw = |raw: &mut Vec<(u32, ColoredFact)>, blk: u32, fact: ColoredFact| {
            if raw.len() < fact_cap && (blk as usize) < n_blocks {
                with alloc = alloc {
                    raw.push((blk, fact));
                }
            }
        };
        let push_slot = |raw: &mut Vec<(u32, ColoredFact)>, source, target, value, constant| {
            if let Some(fact) = branch_slot_fact(view, cfg, slots, source, value, constant) {
                push_raw(raw, target, fact);
            }
        };

        let (zs, os, umins, umaxs, smins, smaxs) = facts_table.columns();
        let read_base = |v: u32| -> ValueFacts {
            let i = v as usize;
            ValueFacts {
                zeros: zs[i],
                ones: os[i],
                umin: umins[i],
                umax: umaxs[i],
                smin: smins[i],
                smax: smaxs[i],
            }
        };

        for &b_u32 in &cfg.rpo {
            if raw.len() >= fact_cap {
                break;
            }
            let range = view.block(Block(b_u32));
            if range.is_empty() {
                continue;
            }
            let term = range.end - 1;
            match view.op(term) {
                Op::Br => {
                    let mut o = view.operands(term);
                    let cond_v = o.value();
                    let then_b = o.target().block.0;
                    let else_b = o.target().block.0;
                    if then_b == else_b {
                        continue;
                    }
                    if view.op(cond_v.index()) != Op::Icmp {
                        for (target, constant) in [(then_b, 1), (else_b, 0)] {
                            if cfg.preds(target).len() == 1 {
                                push_slot(&mut raw, b_u32, target, cond_v, constant);
                            }
                        }
                        continue;
                    }
                    let mut co = view.operands(cond_v.index());
                    let c = co.int_cond();
                    let lhs = co.value().0;
                    let rhs = co.value().0;
                    let lhs_ty = view.ty(Value(lhs));
                    if !lhs_ty.is_scalar() || !lhs_ty.is_int() {
                        continue;
                    }
                    let width = lhs_ty.bits(view.head.ptr_bits);
                    let wmask = width_mask(width);
                    let cl = const_int_of(view, lhs as usize).map(|(v, _)| v & wmask);
                    let cr = const_int_of(view, rhs as usize).map(|(v, _)| v & wmask);

                    for (target, eff_cond) in [(then_b, c), (else_b, invert_icmp(c))] {
                        if (target as usize) >= n_blocks || cfg.preds(target).len() != 1 {
                            continue;
                        }
                        push_raw(
                            &mut raw,
                            target,
                            ColoredFact::Rel { cond: eff_cond, lhs, rhs },
                        );

                        // Extract equality, constant, bitmask `(x & m) == k`, and interval facts.
                        if eff_cond == IntCond::Eq {
                            if let Some(cv) = cr {
                                push_slot(&mut raw, b_u32, target, Value(lhs), cv);
                            }
                            if let Some(cv) = cl {
                                push_slot(&mut raw, b_u32, target, Value(rhs), cv);
                            }
                            if let Some(cv) = cr {
                                if cl.is_none() {
                                    push_raw(
                                        &mut raw,
                                        target,
                                        ColoredFact::EqConst { val: lhs, const_val: cv, width },
                                    );
                                    // Bit-exact mask guard: `(x & m) == cv`.
                                    if view.op(lhs as usize) == Op::And {
                                        let mut ao = view.operands(lhs as usize);
                                        let a0 = ao.value().0;
                                        let a1 = ao.value().0;
                                        let (masked_x, m_opt) =
                                            if let Some((mc, _)) = const_int_of(view, a1 as usize) {
                                                (a0, Some(mc & wmask))
                                            } else if let Some((mc, _)) =
                                                const_int_of(view, a0 as usize)
                                            {
                                                (a1, Some(mc & wmask))
                                            } else {
                                                (a0, None)
                                            };
                                        if let Some(m) = m_opt {
                                            if (cv & !m) == 0 {
                                                let mut bit_delta = ValueFacts::top(width);
                                                bit_delta.ones = m & cv;
                                                bit_delta.zeros = (m & !cv) | !wmask;
                                                if let Some(ref_f) =
                                                    read_base(masked_x).meet(bit_delta, width)
                                                {
                                                    push_raw(
                                                        &mut raw,
                                                        target,
                                                        ColoredFact::RangeRefine {
                                                            val: masked_x,
                                                            refined: ref_f,
                                                            width,
                                                        },
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                            } else if let Some(cv) = cl {
                                push_raw(
                                    &mut raw,
                                    target,
                                    ColoredFact::EqConst { val: rhs, const_val: cv, width },
                                );
                            } else if lhs != rhs {
                                push_raw(&mut raw, target, ColoredFact::EqVar { a: lhs, b: rhs });
                            }
                        } else if let Some(cv) = cr {
                            if cl.is_none() {
                                if let Some(ref_f) =
                                    refine_facts_from_icmp_const(read_base(lhs), eff_cond, cv, width)
                                {
                                    push_raw(
                                        &mut raw,
                                        target,
                                        ColoredFact::RangeRefine { val: lhs, refined: ref_f, width },
                                    );
                                }
                            }
                        } else if let Some(cv) = cl {
                            if let Some(ref_f) = refine_facts_from_icmp_const(
                                read_base(rhs),
                                swap_icmp(eff_cond),
                                cv,
                                width,
                            ) {
                                push_raw(
                                    &mut raw,
                                    target,
                                    ColoredFact::RangeRefine { val: rhs, refined: ref_f, width },
                                );
                            }
                        } else {
                            // Two variables: propagate known interval endpoints across the guard.
                            let fb = read_base(rhs);
                            let fa = read_base(lhs);
                            if matches!(eff_cond, IntCond::Ult | IntCond::Ule) && fb.umax < wmask {
                                if let Some(refined) = refine_facts_from_icmp_const(fa, eff_cond, fb.umax, width) {
                                    push_raw(
                                        &mut raw,
                                        target,
                                        ColoredFact::RangeRefine { val: lhs, refined, width },
                                    );
                                }
                            }
                        }
                    }
                }
                Op::Switch => {
                    let mut o = view.operands(term);
                    let scrutinee = o.value();
                    let s_ty = view.ty(scrutinee);
                    if !s_ty.is_scalar() || !s_ty.is_int() {
                        continue;
                    }
                    let width = s_ty.bits(view.head.ptr_bits);
                    let wmask = width_mask(width);
                    let default_blk = o.target().block.0;

                    // Count target multiplicities so only arms with a unique constant case value
                    // receive `scrutinee == case_val`.
                    let mut target_hits =
                        guard_vec(with alloc = alloc { Vec::<(u32, u32)>::new() }, alloc);
                    let mut o_count = view.operands(term);
                    let sc = o_count.value();
                    let _ = o_count.target();
                    for (_, to) in o_count.cases(sc) {
                        let tb = to.block.0;
                        let mut found = false;
                        for pair in target_hits.as_mut_slice() {
                            if pair.0 == tb {
                                pair.1 = pair.1.saturating_add(1);
                                found = true;
                                break;
                            }
                        }
                        if !found && target_hits.len() < 64 {
                            with alloc = alloc {
                                target_hits.push((tb, 1));
                            }
                        }
                    }

                    for (words, to) in o.cases(scrutinee) {
                        let tb = to.block.0;
                        if (tb as usize) >= n_blocks
                            || tb == default_blk
                            || cfg.preds(tb).len() != 1
                        {
                            continue;
                        }
                        let mut unique = false;
                        for &(hb, cnt) in target_hits.as_slice() {
                            if hb == tb {
                                unique = cnt == 1;
                                break;
                            }
                        }
                        if !unique {
                            continue;
                        }
                        let case_val = words
                            .iter()
                            .rev()
                            .fold(0u128, |acc, &word| (acc << 32) | u128::from(word))
                            & wmask;
                        push_slot(&mut raw, b_u32, tb, scrutinee, case_val);
                        push_raw(
                            &mut raw,
                            tb,
                            ColoredFact::EqConst { val: scrutinee.0, const_val: case_val, width },
                        );
                    }
                }
                other_egraph_ops!() | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
                 | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
                 | Op::Ashr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select | Op::Zext
                 | Op::Sext | Op::Trunc | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Asm
                 | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Return | Op::AsmBr => {}
            }
        }

        // Pack into flat CSR layout indexed by block color.
        let mut counts = guard_vec(with alloc = alloc { Vec::from_elem(0u32, n_blocks) }, alloc);
        for &(blk, _) in raw.as_slice() {
            counts[blk as usize] += 1;
        }
        let mut block_start = with alloc = alloc { Vec::from_elem(0u32, n_blocks + 1) };
        let mut running = 0u32;
        for b in 0..n_blocks {
            block_start[b] = running;
            running += counts[b];
        }
        block_start[n_blocks] = running;

        let mut write_pos = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks) }, alloc);
        for b in 0..n_blocks {
            with alloc = alloc {
                write_pos.push(block_start[b]);
            }
        }
        let dummy = ColoredFact::EqVar { a: 0, b: 0 };
        let mut facts = with alloc = alloc { Vec::from_elem(dummy, running as usize) };
        for &(blk, fact) in raw.as_slice() {
            let idx = write_pos[blk as usize] as usize;
            write_pos[blk as usize] += 1;
            facts[idx] = fact;
        }

        Self { facts, block_start, color_parent }
    }

    fn slot_const_in_color<P: EgraphBcePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        block: u32,
        tag: SlotTag,
        width: u32,
        fuel: &mut usize,
    ) -> Option<u128> {
        let mut result = None;
        self.for_each_active_color::<P>(cfg, block, |color| {
            let facts = self.facts_for_color(color);
            let cost = facts.len() + 1;
            if *fuel < cost {
                *fuel = 0;
                return true;
            }
            *fuel -= cost;
            for &fact in facts {
                if let ColoredFact::SlotTagConst { slot, offset, const_val, width: fact_width } = fact
                    && slot == tag.slot && offset == tag.offset && fact_width == width
                {
                    result = Some(const_val);
                    return true;
                }
            }
            false
        });
        result
    }

    /// Checks whether `a` and `b` are provably equal inside `at_block`'s color scope
    /// (zero-alloc bounded BFS over active `ColoredFact::EqVar` equalities).
    fn vars_equal_in_color<P: EgraphBcePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        at_block: u32,
        a: u32,
        b: u32,
    ) -> bool {
        if a == b {
            return true;
        }
        let mut visited = [NONE_U32; 8];
        visited[0] = a;
        let mut count = 1usize;
        let mut head = 0usize;
        while head < count && head < 4 {
            let cur = visited[head];
            head += 1;
            let mut found = false;
            self.for_each_active_color::<P>(cfg, at_block, |col| {
                for &fact in self.facts_for_color(col) {
                    if let ColoredFact::EqVar { a: ea, b: eb } = fact {
                        let next = if ea == cur {
                            Some(eb)
                        } else if eb == cur {
                            Some(ea)
                        } else {
                            None
                        };
                        if let Some(nv) = next {
                            if nv == b {
                                found = true;
                                return true;
                            }
                            let mut seen = false;
                            for &v in &visited[..count] {
                                if v == nv {
                                    seen = true;
                                    break;
                                }
                            }
                            if !seen && count < visited.len() {
                                visited[count] = nv;
                                count += 1;
                            }
                        }
                    }
                }
                false
            });
            if found {
                return true;
            }
        }
        false
    }

    /// Returns a constant value for `v` provable strictly inside `at_block`'s color scope
    /// (direct `EqConst` or via 1-hop `EqVar` equality).
    fn const_in_color<P: EgraphBcePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        at_block: u32,
        v: u32,
    ) -> Option<(u128, u32)> {
        let mut direct: Option<(u128, u32)> = None;
        self.for_each_active_color::<P>(cfg, at_block, |col| {
            for &fact in self.facts_for_color(col) {
                if let ColoredFact::EqConst { val, const_val, width } = fact {
                    if val == v {
                        direct = Some((const_val, width));
                        return true;
                    }
                }
            }
            false
        });
        if direct.is_some() {
            return direct;
        }
        // Check 1-hop `EqVar` companions.
        let mut via_eq: Option<(u128, u32)> = None;
        self.for_each_active_color::<P>(cfg, at_block, |col| {
            for &fact in self.facts_for_color(col) {
                if let ColoredFact::EqConst { val, const_val, width } = fact {
                    if val != v && self.vars_equal_in_color::<P>(cfg, at_block, v, val) {
                        via_eq = Some((const_val, width));
                        return true;
                    }
                }
            }
            false
        });
        via_eq
    }

    /// Refines `base` for `v` by intersecting all active `EqConst` and `RangeRefine` facts along
    /// `at_block`'s dominator chain. Returns `(refined_facts, refined_by_color)`.
    fn facts_in_color<P: EgraphBcePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        at_block: u32,
        v: u32,
        base: ValueFacts,
        width: u32,
    ) -> (ValueFacts, bool) {
        let mut cur = base;
        let mut changed = false;
        self.for_each_active_color::<P>(cfg, at_block, |col| {
            for &fact in self.facts_for_color(col) {
                match fact {
                    ColoredFact::EqConst { val, const_val, width: fw }
                        if fw == width
                            && (val == v || self.vars_equal_in_color::<P>(cfg, at_block, v, val)) =>
                    {
                        if let Some(next) = cur.meet(ValueFacts::constant(const_val, width), width)
                        {
                            if next != cur {
                                cur = next;
                                changed = true;
                            }
                        }
                    }
                    ColoredFact::RangeRefine { val, refined, width: fw }
                        if fw == width
                            && (val == v || self.vars_equal_in_color::<P>(cfg, at_block, v, val)) =>
                    {
                        if let Some(next) = cur.meet(refined, width) {
                            if next != cur {
                                cur = next;
                                changed = true;
                            }
                        }
                    }
                    ColoredFact::EqConst { .. } | ColoredFact::RangeRefine { .. }
                    | ColoredFact::SlotTagConst { .. } | ColoredFact::EqVar { .. } | ColoredFact::Rel { .. } => {}
                }
            }
            false
        });
        (cur, changed)
    }

    /// Attempts to prove `cond(lhs, rhs)` strictly inside `at_block`'s color scope using
    /// color-scoped equalities, known-bits/interval refinements, and branch-guard relations.
    #[expect(
        clippy::too_many_arguments,
        reason = "bounded dominator-scoped colored proof query"
    )]
    fn prove_icmp_in_color<P: EgraphBcePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        at_block: u32,
        cond: IntCond,
        lhs: u32,
        rhs: u32,
        base_a: ValueFacts,
        base_b: ValueFacts,
        width: u32,
        rel_fuel: &mut usize,
    ) -> Option<bool> {
        // 1. Colored variable equivalence: `a == b` in this color scope.
        if lhs != rhs && self.vars_equal_in_color::<P>(cfg, at_block, lhs, rhs) {
            return Some(matches!(
                cond,
                IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge
            ));
        }

        // 2. Colored known-bits & interval refinement.
        let (ca, used_a) = self.facts_in_color::<P>(cfg, at_block, lhs, base_a, width);
        let (cb, used_b) = self.facts_in_color::<P>(cfg, at_block, rhs, base_b, width);
        if used_a || used_b {
            if let Some(res) = prove_icmp_from_facts(cond, ca, cb) {
                return Some(res);
            }
        }

        // 3. Dominator-scoped relational branch guards (with colored `EqVar` transfer).
        let mut proven: Option<bool> = None;
        self.for_each_active_color::<P>(cfg, at_block, |col| {
            for &fact in self.facts_for_color(col) {
                if *rel_fuel == 0 {
                    return true;
                }
                if let ColoredFact::Rel { cond: fc, lhs: fl, rhs: fr } = fact {
                    *rel_fuel -= 1;
                    if let Some(res) = rel_implies::<P>(fc, fl, fr, cond, lhs, rhs) {
                        proven = Some(res);
                        return true;
                    }
                    // Colored e-class transfer: if `fl == lhs` (or `fr == rhs`) in this color.
                    let norm_l = if fl != lhs && self.vars_equal_in_color::<P>(cfg, at_block, fl, lhs)
                    {
                        lhs
                    } else if fl != rhs && self.vars_equal_in_color::<P>(cfg, at_block, fl, rhs) {
                        rhs
                    } else {
                        fl
                    };
                    let norm_r = if fr != rhs && self.vars_equal_in_color::<P>(cfg, at_block, fr, rhs)
                    {
                        rhs
                    } else if fr != lhs && self.vars_equal_in_color::<P>(cfg, at_block, fr, lhs) {
                        lhs
                    } else {
                        fr
                    };
                    if norm_l != fl || norm_r != fr {
                        if let Some(res) = rel_implies::<P>(fc, norm_l, norm_r, cond, lhs, rhs) {
                            proven = Some(res);
                            return true;
                        }
                    }
                }
            }
            false
        });
        proven
    }
}

/// Checks whether a relational fact `(f_lhs f_cond f_rhs)` directly implies `query_cond(q_lhs, q_rhs)`.
fn rel_implies<P: EgraphBcePlantPolicy>(
    f_cond: IntCond,
    f_lhs: u32,
    f_rhs: u32,
    q_cond: IntCond,
    q_lhs: u32,
    q_rhs: u32,
) -> Option<bool> {
    // Normalize swapped direction.
    let (fc, fl, fr) = if f_lhs == q_lhs && f_rhs == q_rhs {
        (f_cond, f_lhs, f_rhs)
    } else if f_lhs == q_rhs && f_rhs == q_lhs {
        (swap_icmp(f_cond), f_rhs, f_lhs)
    } else {
        return None;
    };
    let _ = (fl, fr);
    if fc == q_cond {
        return Some(true);
    }
    if invert_icmp(fc) == q_cond {
        return Some(false);
    }
    #[cfg(test)]
    if P::PLANT_UNSOUND_BCE {
        if matches!((fc, q_cond), (IntCond::Ule, IntCond::Ult) | (IntCond::Sle, IntCond::Slt)) {
            return Some(true);
        }
        if matches!((fc, q_cond), (IntCond::Ule, IntCond::Uge) | (IntCond::Sle, IntCond::Sge)) {
            return Some(false);
        }
    }
    match (fc, q_cond) {
        // Strict inequality implies non-strict and inequality.
        (IntCond::Ult, IntCond::Ule | IntCond::Ne) => Some(true),
        (IntCond::Ult, IntCond::Ugt | IntCond::Eq) => Some(false),
        (IntCond::Ugt, IntCond::Uge | IntCond::Ne) => Some(true),
        (IntCond::Ugt, IntCond::Ult | IntCond::Eq) => Some(false),
        (IntCond::Slt, IntCond::Sle | IntCond::Ne) => Some(true),
        (IntCond::Slt, IntCond::Sgt | IntCond::Eq) => Some(false),
        (IntCond::Sgt, IntCond::Sge | IntCond::Ne) => Some(true),
        (IntCond::Sgt, IntCond::Slt | IntCond::Eq) => Some(false),
        (IntCond::Eq, IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge) => Some(true),
        (IntCond::Eq, IntCond::Ult | IntCond::Ugt | IntCond::Slt | IntCond::Sgt) => Some(false),
        (IntCond::Ne | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge, _)
        | (IntCond::Eq, IntCond::Eq | IntCond::Ne)
        | (IntCond::Ult, IntCond::Ult | IntCond::Uge)
        | (IntCond::Ugt, IntCond::Ugt | IntCond::Ule)
        | (IntCond::Slt, IntCond::Slt | IntCond::Sge)
        | (IntCond::Sgt, IntCond::Sgt | IntCond::Sle)
        | (IntCond::Ult | IntCond::Ugt, IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge)
        | (IntCond::Slt | IntCond::Sgt, IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge) => None,
    }
}

/// Checks if a block is a trap/panic/unreachable sink (bounds-check failure target).
fn is_trap_or_panic_block(view: View<'_>, block: u32) -> bool {
    let range = view.block(Block(block));
    if range.is_empty() {
        return false;
    }
    let term = range.end - 1;
    if matches!(view.op(term), Op::Trap | Op::Unreachable) {
        return true;
    }
    for inst in range.start..range.end {
        if view.op(inst) == Op::Call && view.flags(inst).contains(Flags::COLD) {
            return true;
        }
    }
    false
}

#[inline]
fn push_rel_fact(out: &mut Vec<RelFact>, fact: RelFact, fact_cap: usize, alloc: Alloc<'_>) {
    if out.len() < fact_cap {
        with alloc = alloc {
            out.push(fact);
        }
    }
}

/// Collects dominating relational facts from `Op::Assume` and countable SCEV induction-variable
/// loops (`iv = 0..limit`, `iv += step`), consulting `colored` for transitive `bce_hoist`
/// (`limit <= len => iv < len`), bounded by `fact_cap`.
fn collect_relational_facts<P: EgraphBcePlantPolicy>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    facts_table: &Soa<(u128, u128, u128, u128, i128, i128)>,
    colored: &ColoredBranchLayer,
    fact_cap: usize,
    alloc: Alloc<'_>,
) -> Vec<RelFact> {
    let mut out = with alloc = alloc { Vec::new() };

    for &b_u32 in &cfg.rpo {
        if out.len() >= fact_cap {
            break;
        }
        let range = view.block(Block(b_u32));
        if range.is_empty() {
            continue;
        }
        // 1. Harvest `Op::Assume(icmp(cond, a, b))` scoped strictly AFTER `inst`.
        for inst in range.start..range.end {
            if view.op(inst) == Op::Assume {
                let mut o = view.operands(inst);
                let cond_v = o.value();
                if view.op(cond_v.index()) == Op::Icmp {
                    let mut co = view.operands(cond_v.index());
                    let c = co.int_cond();
                    let lhs = co.value().0;
                    let rhs = co.value().0;
                    push_rel_fact(
                        &mut out,
                        RelFact {
                            dom_block: b_u32,
                            after_inst: Some(inst),
                            cond: c,
                            lhs,
                            rhs,
                            from_colored_branch: false,
                        },
                        fact_cap,
                        alloc,
                    );
                }
            }
        }
    }

    // 2. Harvest SCEV loop-trip induction variable bounds (`iv in 0..limit`) and transitive
    //    `limit <= len => iv < len` (`bce_hoist`) over both `Op::Assume` and dominating branch colors.
    let loops = cfg.loops(alloc);
    let mut scan_budget = fact_cap.saturating_mul(4);
    for &h in &cfg.rpo {
        if out.len() >= fact_cap || scan_budget == 0 {
            break;
        }
        if !loops.is_header(h) {
            continue;
        }
        let h_term = view.terminator(Block(h));
        if view.op(h_term) != Op::Br {
            continue;
        }
        let mut o = view.operands(h_term);
        let cond_v = o.value();
        let then_b = o.target().block.0;
        let else_b = o.target().block.0;
        if then_b == else_b || view.op(cond_v.index()) != Op::Icmp {
            continue;
        }
        let mut co = view.operands(cond_v.index());
        let cond = co.int_cond();
        let lhs = co.value().0;
        let rhs = co.value().0;

        // Check if `lhs` is a header block parameter.
        let h_params = view.params(Block(h));
        if !(lhs as usize >= h_params.start && (lhs as usize) < h_params.end) {
            continue;
        }
        let (body_b, eff_cond) = if matches!(cond, IntCond::Ult | IntCond::Slt)
            && cfg.preds(then_b).len() == 1
        {
            (then_b, cond)
        } else if matches!(cond, IntCond::Uge | IntCond::Sge) && cfg.preds(else_b).len() == 1 {
            (else_b, invert_icmp(cond))
        } else {
            continue;
        };

        let (_, _, _, _, smins, _) = facts_table.columns();
        let iv_nonneg = smins[lhs as usize] >= 0;
        let lim_nonneg = smins[rhs as usize] >= 0;
        if eff_cond == IntCond::Slt && iv_nonneg && lim_nonneg {
            push_rel_fact(
                &mut out,
                RelFact {
                    dom_block: body_b,
                    after_inst: None,
                    cond: IntCond::Ult,
                    lhs,
                    rhs,
                    from_colored_branch: false,
                },
                fact_cap,
                alloc,
            );
        }
        if eff_cond == IntCond::Ult && iv_nonneg && lim_nonneg {
            push_rel_fact(
                &mut out,
                RelFact {
                    dom_block: body_b,
                    after_inst: None,
                    cond: IntCond::Slt,
                    lhs,
                    rhs,
                    from_colored_branch: false,
                },
                fact_cap,
                alloc,
            );
        }

        let match_transitive = |fc: IntCond, fl: u32, fr: u32| -> Option<(IntCond, u32)> {
            if fl == rhs
                && matches!(fc, IntCond::Ule | IntCond::Ult | IntCond::Eq)
                && eff_cond == IntCond::Ult
            {
                Some((IntCond::Ult, fr))
            } else if fr == rhs
                && matches!(fc, IntCond::Uge | IntCond::Ugt | IntCond::Eq)
                && eff_cond == IntCond::Ult
            {
                Some((IntCond::Ult, fl))
            } else if fl == rhs
                && matches!(fc, IntCond::Sle | IntCond::Slt | IntCond::Eq)
                && eff_cond == IntCond::Slt
            {
                Some((IntCond::Slt, fr))
            } else {
                None
            }
        };

        // Transitive BCE hoist from `Op::Assume` facts dominating `h`.
        let existing_len = out.len();
        for idx in 0..existing_len {
            if out.len() >= fact_cap || scan_budget == 0 {
                break;
            }
            scan_budget -= 1;
            let f = out[idx];
            let doms_term = if f.dom_block == h {
                f.after_inst.is_none_or(|ai| ai < h_term)
            } else {
                cfg.strictly_dominates(f.dom_block, h)
            };
            if !doms_term {
                continue;
            }
            if let Some((tc, len_v)) = match_transitive(f.cond, f.lhs, f.rhs) {
                push_rel_fact(
                    &mut out,
                    RelFact {
                        dom_block: body_b,
                        after_inst: None,
                        cond: tc,
                        lhs,
                        rhs: len_v,
                        from_colored_branch: f.from_colored_branch,
                    },
                    fact_cap,
                    alloc,
                );
            }
        }

        // Transitive BCE hoist from colored branch guards dominating `h`.
        let mut hoisted = guard_vec(with alloc = alloc { Vec::<(IntCond, u32)>::new() }, alloc);
        colored.for_each_active_color::<P>(cfg, h, |col| {
            for &fact in colored.facts_for_color(col) {
                if scan_budget == 0 {
                    return true;
                }
                if let ColoredFact::Rel { cond: fc, lhs: fl, rhs: fr } = fact {
                    scan_budget -= 1;
                    if let Some(pair) = match_transitive(fc, fl, fr) {
                        if hoisted.len() < 16 {
                            with alloc = alloc {
                                hoisted.push(pair);
                            }
                        }
                    }
                }
            }
            false
        });
        for &(tc, len_v) in hoisted.as_slice() {
            push_rel_fact(
                &mut out,
                RelFact {
                    dom_block: body_b,
                    after_inst: None,
                    cond: tc,
                    lhs,
                    rhs: len_v,
                    from_colored_branch: true,
                },
                fact_cap,
                alloc,
            );
        }
    }

    out
}

/// Queries whether `cond(lhs, rhs)` at `(at_block, at_inst)` is provably constant `true`/`false`
/// from known-bits, intervals, dominating `Op::Assume`/SCEV facts, or the colored branch-fact
/// layer. Returns `Some((proven_bool, used_colored_branch_fact))`.
#[expect(
    clippy::too_many_arguments,
    reason = "bounded relational + colored branch + known-bits proof query"
)]
fn prove_icmp_at<P: EgraphBcePlantPolicy>(
    cfg: &CfgAnalysis<Alloc<'_>>,
    facts_table: &Soa<(u128, u128, u128, u128, i128, i128)>,
    rel_facts: &[RelFact],
    colored: &ColoredBranchLayer,
    rel_fuel: &mut usize,
    at_block: u32,
    at_inst: usize,
    cond: IntCond,
    lhs: u32,
    rhs: u32,
    width: u32,
) -> Option<(bool, bool)> {
    if lhs == rhs {
        return Some((
            matches!(
                cond,
                IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge
            ),
            false,
        ));
    }
    let (zs, os, umins, umaxs, smins, smaxs) = facts_table.columns();
    let fa = ValueFacts {
        zeros: zs[lhs as usize],
        ones: os[lhs as usize],
        umin: umins[lhs as usize],
        umax: umaxs[lhs as usize],
        smin: smins[lhs as usize],
        smax: smaxs[lhs as usize],
    };
    let fb = ValueFacts {
        zeros: zs[rhs as usize],
        ones: os[rhs as usize],
        umin: umins[rhs as usize],
        umax: umaxs[rhs as usize],
        smin: smins[rhs as usize],
        smax: smaxs[rhs as usize],
    };
    if let Some(res) = prove_icmp_from_facts(cond, fa, fb) {
        return Some((res, false));
    }
    for f in rel_facts {
        if *rel_fuel == 0 {
            return None;
        }
        *rel_fuel -= 1;
        let doms = if f.dom_block == at_block {
            f.after_inst.is_none_or(|ai| at_inst > ai)
        } else {
            cfg.strictly_dominates(f.dom_block, at_block)
        };
        if doms {
            if let Some(res) = rel_implies::<P>(f.cond, f.lhs, f.rhs, cond, lhs, rhs) {
                return Some((res, f.from_colored_branch));
            }
        }
    }
    if let Some(res) = colored.prove_icmp_in_color::<P>(
        cfg, at_block, cond, lhs, rhs, fa, fb, width, rel_fuel,
    ) {
        return Some((res, true));
    }
    None
}

// ---------------------------------------------------------------------------
// Bounded Acyclic E-Graph (AEGraph) Algebraic Simplifier
// ---------------------------------------------------------------------------

/// Simplified rewrite action chosen for one original instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RewritePlan {
    /// Keep original instruction unchanged.
    Keep,
    /// Replace every use with an existing dominating SSA value `old_val`.
    Alias(u32),
    /// Replace with an integer constant of the instruction's result type.
    ConstInt(u128),
    /// Replace with `op(old_lhs, const_rhs)` (e.g., `x * 2^k -> x << k`, `x % 2^k -> x & (2^k-1)`,
    /// `(x + c1) + c2 -> x + (c1 + c2)`, `(x << k1) << k2 -> x << (k1 + k2)`).
    BinaryWithConst { op: Op, lhs: u32, rhs_const: u128 },
    /// Replace with `op(old_lhs, old_rhs)` (e.g., De Morgan `~(~x & ~y) -> x | y`).
    Binary { op: Op, lhs: u32, rhs: u32 },
    RebasedMem { base: Value, offset: i32 },
    SliceCmp { nonzero: bool, constant_len: Option<u128> },
    SwitchLut(u8),
    /// Replace with a general zero-TCB verified declarative `DataRule` RHS DAG (`rule_data.rs`).
    DataRule(crate::stage_b::rule_data::MatchedRhs),
}

fn slicecmp_tail(view: View<'_>, a: Value, b: Value, len: Value) -> bool {
    let adjusts_by_one = |value: Value, op| {
        if view.op(value.index()) != op {
            return false;
        }
        let mut o = view.operands(value.index());
        o.value();
        const_int_of(view, o.value().index()).is_some_and(|(c, _)| c == 1)
    };
    adjusts_by_one(a, Op::PtrAdd) && adjusts_by_one(b, Op::PtrAdd) && adjusts_by_one(len, Op::Sub)
}

/// Ends the current block and starts its continuation with the memcmp result as a parameter.
fn lower_slicecmp_fast_guards(
    writer: &mut FuncWriter<'_>,
    a: Value,
    b: Value,
    len: Value,
    len_ty: Ty,
    constant_len: Option<u128>,
    nonzero: bool,
    kind: BlockKind,
    loc: u32,
) -> Value {
    let byte = Block(writer.func.block_starts.len() as u32);
    let tail_check = Block(byte.0 + 1);
    let tail_call = Block(byte.0 + 2);
    let join = Block(byte.0 + 3);
    let zero = writer.iconst(Ty::I32, 0, loc);
    if nonzero {
        writer.jump(byte, &[], loc);
    } else {
        let len_zero = writer.iconst(len_ty, 0, loc);
        let empty = writer.icmp(IntCond::Eq, len, len_zero, loc);
        writer.br(Flags::NONE, empty, join, &[zero], byte, &[], loc);
    }

    writer.begin_block(kind);
    let first_a = writer.load(Ty::I8, Flags::NONE, a, 0, 0, loc);
    let first_b = writer.load(Ty::I8, Flags::NONE, b, 0, 0, loc);
    let wide_a = writer.unary(Op::Zext, Flags::NONE, Ty::I32, first_a, loc);
    let wide_b = writer.unary(Op::Zext, Flags::NONE, Ty::I32, first_b, loc);
    let diff = writer.binary(Op::Sub, Flags::NONE, Ty::I32, wide_a, wide_b, loc);
    let mismatch = writer.icmp(IntCond::Ne, diff, zero, loc);
    writer.br(Flags::NONE, mismatch, join, &[diff], tail_check, &[], loc);

    writer.begin_block(kind);
    let one = writer.iconst(len_ty, 1, loc);
    let single = writer.icmp(IntCond::Eq, len, one, loc);
    writer.br(Flags::NONE, single, join, &[zero], tail_call, &[], loc);

    writer.begin_block(kind);
    let ptr_ty = Ty::int(writer.ptr_bits()).expect("verified pointer width");
    let step = writer.iconst(ptr_ty, 1, loc);
    let a_tail = writer.ptr_add(Flags::NONE, a, step, loc);
    let b_tail = writer.ptr_add(Flags::NONE, b, step, loc);
    let rem = match constant_len {
        Some(c) => writer.iconst(len_ty, c - 1, loc),
        None => writer.binary(Op::Sub, Flags::NONE, len_ty, len, one, loc),
    };
    let operands = writer.func.extra.len() as u32;
    writer.func.extra.extend_from_slice(&[a_tail.0, b_tail.0, rem.0]);
    let result = writer.push_raw(Op::Memcmp, Flags::NONE, Ty::I32, operands, 0, loc);
    writer.jump(join, &[result], loc);

    writer.begin_block(kind);
    writer.param(Ty::I32, loc)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LutShape {
    Int(Ty),
    Str,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct LutOutcome {
    target: Option<Block>,
    shape: LutShape,
}

#[derive(Clone, Copy)]
struct LutEntry {
    reference: Option<u32>,
    integer: u64,
}

#[derive(Clone, Copy)]
struct DenseSwitch {
    min: u128,
    span: u32,
    outcome: LutOutcome,
    fill: LutEntry,
}

fn lut_case_key(words: &[u32]) -> u128 {
    words.iter().rev().fold(0, |key, &word| (key << 32) | u128::from(word))
}

fn lut_outcome_values(
    view: View<'_>,
    target: Option<Block>,
    args: Values<'_>,
) -> Option<(LutOutcome, LutEntry)> {
    let (shape, entry) = match args.len() {
        1 => {
            let value = args.get(0);
            let ty = view.ty(value);
            let (integer, width) = const_int_of(view, value.index())?;
            if !matches!(width, 8 | 16 | 32 | 64) {
                return None;
            }
            (LutShape::Int(ty), LutEntry { reference: None, integer: integer as u64 })
        }
        2 => {
            let ptr = args.get(0);
            let len = args.get(1);
            if view.op(ptr.index()) != Op::DataAddr {
                return None;
            }
            let reference = view.operands(ptr.index()).reference().0;
            let (integer, width) = const_int_of(view, len.index())?;
            if width != view.head.ptr_bits || view.refs.get(reference as usize).is_none() {
                return None;
            }
            (LutShape::Str, LutEntry { reference: Some(reference), integer: integer as u64 })
        }
        0 | 3.. => return None,
    };
    Some((LutOutcome { target, shape }, entry))
}

fn lut_arm(view: View<'_>, edge: Target<'_>) -> Option<(LutOutcome, LutEntry)> {
    if !edge.args.is_empty() {
        return lut_outcome_values(view, Some(edge.block), edge.args);
    }
    let range = view.block(edge.block);
    let term = range.end - 1;
    if range.len() > 3
        || !(range.start..term)
            .all(|at| matches!(view.op(at), Op::Iconst | Op::IconstWide | Op::DataAddr))
    {
        return None;
    }
    let mut operands = view.operands(term);
    match view.op(term) {
        Op::Jump => {
            let target = operands.target();
            lut_outcome_values(view, Some(target.block), target.args)
        }
        Op::Return => lut_outcome_values(view, None, operands.values()),
        other_egraph_ops!() | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem
         | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Umin
         | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc
         | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Asm | Op::FrameAddress
         | Op::StackPointer | Op::Br | Op::Switch | Op::AsmBr => None,
    }
}

fn dense_switch_lut(view: View<'_>, inst: usize, live_out: &[bool]) -> Option<DenseSwitch> {
    let mut o = view.operands(inst);
    let scrutinee = o.value();
    let width = view.ty(scrutinee).bits(view.head.ptr_bits);
    if width > 64 {
        return None;
    }
    let default = o.target();
    let cases = o.cases(scrutinee);
    let mut count = 0u32;
    let mut min = u128::MAX;
    let mut max = 0;
    for (words, _) in cases {
        count += 1;
        if count > 256 {
            return None;
        }
        let key = lut_case_key(words);
        min = min.min(key);
        max = max.max(key);
    }
    if count < 3 || max - min >= 256 {
        return None;
    }
    let span = (max - min + 1) as u32;
    if count * 4 < span * 3 {
        return None;
    }
    let arm = |target: Target<'_>| {
        // A bypassed block cannot keep defining a value used along the new edge.
        if target.args.is_empty() && live_out[target.block.index()] {
            return None;
        }
        lut_arm(view, target)
    };
    let mut arms = cases.map(|(_, target)| arm(target));
    let (outcome, first) = arms.next()??;
    if !arms.all(|arm| arm.is_some_and(|(other, _)| other == outcome)) {
        return None;
    }
    let fill = if count == span {
        first
    } else {
        let (other, fill) = lut_arm(view, default)?;
        if other != outcome {
            return None;
        }
        fill
    };
    Some(DenseSwitch { min, span, outcome, fill })
}

fn emit_lut_data(
    view: View<'_>,
    cases: blaze_lir::op::Cases<'_>,
    lut: DenseSwitch,
    writer: &mut FuncWriter<'_>,
) -> (u32, u32, u32) {
    let ptr_bytes = view.head.ptr_bits / 8;
    let (elem_bytes, stride) = match lut.outcome.shape {
        LutShape::Int(ty) => {
            let bytes = ty.bits(view.head.ptr_bits) / 8;
            (bytes, bytes)
        }
        LutShape::Str => (ptr_bytes, 2 * ptr_bytes),
    };
    let mut entries = [lut.fill; 256];
    for (words, target) in cases {
        entries[(lut_case_key(words) - lut.min) as usize] =
            lut_arm(view, target).expect("matched LUT arm").1;
    }
    let bytes_first = writer.func.data_bytes.len() as u32;
    let relocs_first = writer.func.data_relocs.len() as u32;
    let positions_first = writer.func.data_positions.len() as u32;
    for (i, entry) in entries[..lut.span as usize].iter().enumerate() {
        if let Some(target) = entry.reference {
            for _ in 0..ptr_bytes {
                writer.func.data_bytes.push(0);
            }
            writer.func.data_relocs.push(DataRelocRec { addend: 0, offset: i as u32 * stride, target });
        }
        writer.func.data_bytes.extend_from_slice(&entry.integer.to_le_bytes()[..elem_bytes as usize]);
    }
    let data = writer.func.datas.len() as u32;
    let relocs_len = writer.func.data_relocs.len() as u32 - relocs_first;
    writer.func.datas.push(DataRec {
        bytes_first,
        bytes_len: lut.span * stride,
        relocs_first,
        relocs_len,
        align: elem_bytes.trailing_zeros(),
        positions_first,
        positions_len: 0,
    });
    let reference = writer.func.refs.len() as u32;
    writer.func.refs.push(RefRec { place: data, kind: RefKind::Data as u32 });
    (reference, stride, ptr_bytes)
}

fn lower_dense_switch_luts(
    view: View<'_>,
    inst: usize,
    lut: DenseSwitch,
    writer: &mut FuncWriter<'_>,
    map_value: impl Fn(Value) -> Value,
    block_map: &[u32],
    blk_fixups: &mut Vec<(FixupSite, u32)>,
    kind: BlockKind,
) {
    let alloc = writer.alloc();
    let mut o = view.operands(inst);
    let scrutinee = o.value();
    let default = o.target();
    let (reference, stride, ptr_bytes) = emit_lut_data(view, o.cases(scrutinee), lut, writer);
    let loc = view.locs[inst];
    let ty = view.ty(scrutinee);
    let bits = ty.bits(view.head.ptr_bits);
    let ptr_ty = Ty::int(view.head.ptr_bits).expect("verified pointer width");
    let min = writer.iconst(ty, lut.min, loc);
    let idx = writer.binary(Op::Sub, Flags::NONE, ty, map_value(scrutinee), min, loc);
    let table = Block(writer.func.block_starts.len() as u32);
    if u128::from(lut.span) > width_mask(bits) {
        // The entire scrutinee domain is in the table, so its span needs no encoding.
        writer.jump(table, &[], loc);
    } else {
        let span = writer.iconst(ty, u128::from(lut.span), loc);
        let in_bounds = writer.icmp(IntCond::Ult, idx, span, loc);
        let mut args = guard_vec(
            with alloc = alloc { Vec::with_capacity(default.args.len()) },
            alloc,
        );
        with alloc = alloc { args.extend_from_iter(default.args.iter().map(&map_value)); }
        let mapped = block_map[default.block.index()];
        let (_, site) = writer.br(
            Flags::NONE, in_bounds, table, &[], Block(mapped), args.as_slice(), loc,
        );
        if mapped == NONE_U32 {
            with alloc = alloc { blk_fixups.push((FixupSite::Extra(site), default.block.0)); }
        }
    }

    writer.begin_block(kind);
    let idx = match bits.cmp(&view.head.ptr_bits) {
        core::cmp::Ordering::Less => writer.unary(Op::Zext, Flags::NONE, ptr_ty, idx, loc),
        core::cmp::Ordering::Greater => writer.unary(Op::Trunc, Flags::NONE, ptr_ty, idx, loc),
        core::cmp::Ordering::Equal => idx,
    };
    let shift = writer.iconst(ptr_ty, u128::from(stride.trailing_zeros()), loc);
    let offset = writer.binary(Op::Shl, Flags::NONE, ptr_ty, idx, shift, loc);
    let base = writer.push_raw(Op::DataAddr, Flags::NONE, Ty::PTR, reference, 0, loc);
    let addr = writer.ptr_add(Flags::NONE, base, offset, loc);
    let (values, len) = match lut.outcome.shape {
        LutShape::Int(elem_ty) => {
            let value = writer.load(elem_ty, Flags::NONE, addr, 0, 0, loc);
            ([value, value], 1)
        }
        LutShape::Str => {
            let ptr = writer.load(Ty::PTR, Flags::NONE, addr, 0, 0, loc);
            let len = writer.load(ptr_ty, Flags::NONE, addr, ptr_bytes as i32, 0, loc);
            ([ptr, len], 2)
        }
    };
    let values = &values[..len];
    if let Some(target) = lut.outcome.target {
        let mapped = block_map[target.index()];
        let site = writer.jump(Block(mapped), values, loc);
        if mapped == NONE_U32 {
            with alloc = alloc { blk_fixups.push((FixupSite::Extra(site), target.0)); }
        }
    } else {
        writer.ret(values, loc);
    }
}

struct EgraphRuleEnv<'v, 'a, P: EgraphBcePlantPolicy> {
    view: View<'v>,
    cfg: &'v CfgAnalysis<Alloc<'a>>,
    facts: &'v Soa<(u128, u128, u128, u128, i128, i128)>,
    colored: &'v ColoredBranchLayer,
    plans: &'v [RewritePlan],
    block: u32,
    _plant: core::marker::PhantomData<P>,
}

impl<P: EgraphBcePlantPolicy> crate::stage_b::rule_data::RuleMatchEnv for EgraphRuleEnv<'_, '_, P> {
    fn resolve_alias(&self, v: u32) -> u32 {
        resolve_alias(v, self.plans)
    }

    fn resolve_const(&self, v: u32) -> (Option<(u128, u32)>, bool) {
        if let Some(base) = resolve_const(self.view, v, self.plans) {
            (Some(base), false)
        } else if let Some(col_c) = self.colored.const_in_color::<P>(self.cfg, self.block, v) {
            (Some(col_c), true)
        } else {
            (None, false)
        }
    }

    fn vars_equal(&self, a: u32, b: u32) -> (bool, bool) {
        if a == b {
            (true, false)
        } else if self.colored.vars_equal_in_color::<P>(self.cfg, self.block, a, b) {
            (true, true)
        } else {
            (false, false)
        }
    }

    fn is_nonzero(&self, v: u32) -> (bool, bool) {
        let rv = resolve_alias(v, self.plans) as usize;
        let (zs, os, umins, umaxs, smins, smaxs) = self.facts.columns();
        if umins[rv] >= 1 || os[rv] != 0 {
            return (true, false);
        }
        let ty = self.view.ty(Value(rv as u32));
        if !ty.is_scalar() || !ty.is_int() {
            return (false, false);
        }
        let w = ty.bits(self.view.head.ptr_bits);
        let base = ValueFacts {
            zeros: zs[rv],
            ones: os[rv],
            umin: umins[rv],
            umax: umaxs[rv],
            smin: smins[rv],
            smax: smaxs[rv],
        };
        let (cf, used) = self.colored.facts_in_color::<P>(self.cfg, self.block, rv as u32, base, w);
        (cf.umin >= 1 || cf.ones != 0, used)
    }

    fn is_nonnegative(&self, v: u32) -> (bool, bool) {
        let rv = resolve_alias(v, self.plans) as usize;
        let (zs, os, umins, umaxs, smins, smaxs) = self.facts.columns();
        if smins[rv] >= 0 {
            return (true, false);
        }
        let ty = self.view.ty(Value(rv as u32));
        if !ty.is_scalar() || !ty.is_int() {
            return (false, false);
        }
        let w = ty.bits(self.view.head.ptr_bits);
        let base = ValueFacts {
            zeros: zs[rv],
            ones: os[rv],
            umin: umins[rv],
            umax: umaxs[rv],
            smin: smins[rv],
            smax: smaxs[rv],
        };
        let (cf, used) = self.colored.facts_in_color::<P>(self.cfg, self.block, rv as u32, base, w);
        (cf.smin >= 0, used)
    }

    fn inspect_binconst(&self, v: u32) -> Option<(Op, u32, u128)> {
        let rv = resolve_alias(v, self.plans);
        match self.plans[rv as usize] {
            RewritePlan::BinaryWithConst { op, lhs, rhs_const } => Some((op, lhs, rhs_const)),
            RewritePlan::Keep | RewritePlan::Alias(_) | RewritePlan::ConstInt(_)
            | RewritePlan::Binary { .. } | RewritePlan::RebasedMem { .. } | RewritePlan::SliceCmp { .. }
            | RewritePlan::SwitchLut(_) | RewritePlan::DataRule(_) => None,
        }
    }
}

struct EgraphVerifiedEnv<'v, 'a, P: EgraphBcePlantPolicy> {
    view: View<'v>,
    cfg: &'v CfgAnalysis<Alloc<'a>>,
    colored: &'v ColoredBranchLayer,
    rel_facts: &'v [RelFact],
    plans: &'v [RewritePlan],
    block: u32,
    inst: usize,
    _plant: core::marker::PhantomData<P>,
}

impl<P: EgraphBcePlantPolicy> crate::stage_b::verified_rules::VerifiedRuleEnv
    for EgraphVerifiedEnv<'_, '_, P>
{
    fn resolve_alias(&self, v: u32) -> u32 {
        resolve_alias(v, self.plans)
    }

    fn resolve_const(&self, v: u32) -> (Option<(u128, u32)>, bool) {
        if let Some(base) = resolve_const(self.view, v, self.plans) {
            (Some(base), false)
        } else if let Some(col_c) = self.colored.const_in_color::<P>(self.cfg, self.block, v) {
            (Some(col_c), true)
        } else {
            (None, false)
        }
    }

    fn vars_equal(&self, a: u32, b: u32) -> (bool, bool) {
        if a == b {
            (true, false)
        } else if self.colored.vars_equal_in_color::<P>(self.cfg, self.block, a, b) {
            (true, true)
        } else {
            (false, false)
        }
    }

    fn match_binary_const(&self, v: u32, expected_op: Op) -> Option<(u32, u128)> {
        match_binary_const(self.view, v, expected_op, self.plans)
    }

    fn is_assumed_ult(&self, lhs: u32, rhs: u32) -> (bool, bool) {
        // `Op::Assume` facts are pushed first in `collect_relational_facts`; cap scan to O(1)
        // per comparison so unmatched `Ult` ops never incur quadratic work.
        for f in self.rel_facts.iter().take(64) {
            if f.cond != IntCond::Ult {
                continue;
            }
            let dom_ok = if f.dom_block == self.block {
                f.after_inst.is_none_or(|ai| self.inst > ai)
            } else {
                self.cfg.dominates(f.dom_block, self.block)
            };
            if !dom_ok {
                continue;
            }
            let fl = resolve_alias(f.lhs, self.plans);
            let fr = resolve_alias(f.rhs, self.plans);
            if fl == lhs && fr == rhs {
                return (true, f.from_colored_branch);
            }
        }
        (false, false)
    }
}

/// Deterministic fixed-seed hash for Acyclic E-Graph hashconsing (Rule 25).
#[inline]
fn hash_enode(op: u8, ty: u16, a: u32, b: u32, c: u32) -> u64 {
    let mut h = 0x9e37_79b9_7f4a_7c15u64;
    h ^= u64::from(op) | (u64::from(ty) << 8) | (u64::from(a) << 24);
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= (h >> 30) ^ u64::from(b) ^ (u64::from(c) << 32);
    h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
    h ^ (h >> 31)
}

/// Bounded linear-time Acyclic E-Graph table stored in `blaze_own::cap::Soa`.
struct BoundedAeGraph {
    /// Columns: `(op_byte, ty_raw, lhs_inst, rhs_inst, third_inst, rep_inst)`.
    nodes: Soa<(u8, u16, u32, u32, u32, u32)>,
    /// Open-addressed hashcons table storing `node_idx + 1` (`0` = empty).
    buckets: Vec<u32>,
    mask: usize,
    max_nodes: usize,
}

impl BoundedAeGraph {
    fn new(max_nodes: usize, alloc: Alloc<'_>) -> Self {
        let cap_pow2 = (max_nodes.saturating_mul(2).max(64)).next_power_of_two();
        with alloc = alloc {
            Self {
                nodes: Soa::with_capacity(max_nodes.min(1024)),
                buckets: Vec::from_elem(0u32, cap_pow2),
                mask: cap_pow2 - 1,
                max_nodes,
            }
        }
    }

    fn drop_with_alloc(self, alloc: Alloc<'_>) {
        self.nodes.drop_with(alloc);
        self.buckets.drop_with(alloc);
    }

    /// Inserts or looks up a pure expression node, returning an existing dominating SSA
    /// representative if hashcons hits (GVN / CSE), or recording `inst` as canonical.
    fn intern(
        &mut self,
        op: Op,
        ty: Ty,
        a: u32,
        b: u32,
        c: u32,
        inst: u32,
        cfg: &CfgAnalysis<Alloc<'_>>,
        block_of: &[u32],
        alloc: Alloc<'_>,
    ) -> Option<u32> {
        let (na, nb) = if is_commutative(op) && a > b { (b, a) } else { (a, b) };
        let op_b = op.to_byte();
        let ty_w = ty.0;
        let mut slot = (hash_enode(op_b, ty_w, na, nb, c) as usize) & self.mask;
        let mut empty_slot: Option<usize> = None;
        let (ops, tys, lhs, rhs, third, reps) = self.nodes.columns();
        for _ in 0..8 {
            let entry = self.buckets[slot];
            if entry == 0 {
                empty_slot = Some(slot);
                break;
            }
            let idx = (entry - 1) as usize;
            if ops[idx] == op_b
                && tys[idx] == ty_w
                && lhs[idx] == na
                && rhs[idx] == nb
                && third[idx] == c
            {
                let rep = reps[idx];
                let rep_b = block_of[rep as usize];
                let inst_b = block_of[inst as usize];
                let rep_doms = if rep_b == inst_b {
                    rep < inst
                } else {
                    cfg.dominates(rep_b, inst_b)
                };
                if rep_doms {
                    return Some(rep);
                }
            }
            slot = (slot + 1) & self.mask;
        }
        let Some(insert_slot) = empty_slot else {
            return None;
        };
        if self.nodes.len() >= self.max_nodes {
            return None;
        }
        let node_idx = self.nodes.len() as u32;
        with alloc = alloc {
            self.nodes.push((op_b, ty_w, na, nb, c, inst));
        }
        self.buckets[insert_slot] = node_idx + 1;
        None
    }
}

#[inline]
const fn is_commutative(op: Op) -> bool {
    matches!(
        op,
        Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Umin | Op::Umax | Op::Smin | Op::Smax
    )
}

#[inline]
const fn is_pure_egraph_op(op: Op) -> bool {
    matches!(
        op,
        Op::Add
            | Op::Sub
            | Op::Mul
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax
            | Op::Neg
            | Op::Not
            | Op::Zext
            | Op::Sext
            | Op::Trunc
            | Op::Select
    )
}

/// Evaluates a non-trapping scalar binary integer op at `width` bits.
fn fold_binary_int(op: Op, a: u128, b: u128, width: u32) -> Option<u128> {
    let m = width_mask(width);
    let ua = a & m;
    let ub = b & m;
    let sa = sign_extend(ua, width);
    let sb = sign_extend(ub, width);
    let res = match op {
        Op::Add => ua.wrapping_add(ub),
        Op::Sub => ua.wrapping_sub(ub),
        Op::Mul => ua.wrapping_mul(ub),
        Op::And => ua & ub,
        Op::Or => ua | ub,
        Op::Xor => ua ^ ub,
        Op::Shl => ua.wrapping_shl((ub as u32) & (width - 1)),
        Op::Lshr => ua.wrapping_shr((ub as u32) & (width - 1)),
        Op::Ashr => (sa.wrapping_shr((ub as u32) & (width - 1))) as u128,
        Op::Udiv => {
            if ub == 0 {
                return None;
            }
            ua / ub
        }
        Op::Urem => {
            if ub == 0 {
                return None;
            }
            ua % ub
        }
        Op::Sdiv => {
            let (smin, _) = signed_bounds(width);
            if sb == 0 || (sa == smin && sb == -1) {
                return None;
            }
            (sa / sb) as u128
        }
        Op::Srem => {
            let (smin, _) = signed_bounds(width);
            if sb == 0 || (sa == smin && sb == -1) {
                return None;
            }
            (sa % sb) as u128
        }
        Op::Umin => ua.min(ub),
        Op::Umax => ua.max(ub),
        Op::Smin => sa.min(sb) as u128,
        Op::Smax => sa.max(sb) as u128,
        other_egraph_ops!() | Op::Neg | Op::Not | Op::Icmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc
         | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Asm | Op::FrameAddress
         | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::AsmBr => return None,
    };
    Some(res & m)
}

/// Resolves an operand through existing `Alias` chains in `plans`.
fn resolve_alias(mut v: u32, plans: &[RewritePlan]) -> u32 {
    for _ in 0..8 {
        let RewritePlan::Alias(next) = plans[v as usize] else { break };
        if next == v { break; }
        v = next;
    }
    v
}

/// Returns a constant value for `v` if `v` is an `Iconst`/`IconstWide` or planned `ConstInt`.
fn resolve_const(view: View<'_>, v: u32, plans: &[RewritePlan]) -> Option<(u128, u32)> {
    let rv = resolve_alias(v, plans);
    if let RewritePlan::ConstInt(c) = plans[rv as usize] {
        let ty = view.ty(Value(rv));
        if ty.is_scalar() && ty.is_int() {
            return Some((c, ty.bits(view.head.ptr_bits)));
        }
    }
    const_int_of(view, rv as usize)
}

/// Extracts `(inner_var, const_operand)` if `inst` is a `BinaryWithConst` or `op(x, const)`.
fn match_binary_const(
    view: View<'_>,
    v: u32,
    expected_op: Op,
    plans: &[RewritePlan],
) -> Option<(u32, u128)> {
    let rv = resolve_alias(v, plans);
    if let RewritePlan::BinaryWithConst { op, lhs, rhs_const } = plans[rv as usize] {
        if op == expected_op {
            return Some((resolve_alias(lhs, plans), rhs_const));
        }
        return None;
    }
    if view.op(rv as usize) != expected_op {
        return None;
    }
    let mut o = view.operands(rv as usize);
    let a = resolve_alias(o.value().0, plans);
    let b = resolve_alias(o.value().0, plans);
    if let Some((cb, _)) = resolve_const(view, b, plans) {
        return Some((a, cb));
    }
    if is_commutative(expected_op) {
        if let Some((ca, _)) = resolve_const(view, a, plans) {
            return Some((b, ca));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Treewidth / Statewalk DP Exact DAG + Effect Extraction (Bounded tw <= 6)
// ---------------------------------------------------------------------------

const MAX_BAG_SIZE: usize = MAX_EXTRACTION_TREEWIDTH + 1;
const MAX_BAG_STATES: usize = 1 << MAX_BAG_SIZE;
const MAX_SEP_STATES: usize = 1 << MAX_EXTRACTION_TREEWIDTH;
const MAX_COMP_CLASSES: usize = 48;
const MAX_BLOCK_CLASSES: usize = 128;
const MAX_ALTS_PER_CLASS: usize = 4;
const INF_COST: u32 = u32::MAX / 4;
const NONE_U16: u16 = u16::MAX;
const NONE_U8: u8 = u8::MAX;

/// Operand referenced by a multi-choice E-Graph alternative inside a single basic block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DpOperand {
    /// SSA value already materialized outside the block's multi-choice E-Graph (dominating block,
    /// block parameter, load/call, constant, or non-egraph instruction defined earlier in block).
    External(u32),
    /// Internal e-class inside the current block's [`BlockDpPlan`].
    Class(u16),
}

/// One candidate e-node inside a [`DpEClass`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DpNodeAlt {
    /// Binary op combining two operands (e.g. `Add(Class(c_shl1), External(x))`).
    Bin { op: Op, lhs: DpOperand, rhs: DpOperand, node_cost: u32 },
    /// Binary op with an immediate integer constant (e.g. `Shl(x, 1)`, `Mul(x, 3)`).
    BinConst { op: Op, lhs: DpOperand, rhs_const: u128, node_cost: u32 },
}

impl DpNodeAlt {
    #[inline]
    const fn node_cost(self) -> u32 {
        match self {
            Self::Bin { node_cost, .. } | Self::BinConst { node_cost, .. } => node_cost,
        }
    }

    /// Returns up to 2 child internal e-class IDs referenced by this alternative.
    #[inline]
    const fn child_classes(self) -> (Option<u16>, Option<u16>) {
        match self {
            Self::Bin { lhs, rhs, .. } => {
                let c0 = match lhs {
                    DpOperand::Class(c) => Some(c),
                    DpOperand::External(_) => None,
                };
                let c1 = match rhs {
                    DpOperand::Class(c) => Some(c),
                    DpOperand::External(_) => None,
                };
                (c0, c1)
            }
            Self::BinConst { lhs, .. } => {
                let c0 = match lhs {
                    DpOperand::Class(c) => Some(c),
                    DpOperand::External(_) => None,
                };
                (c0, None)
            }
        }
    }
}

/// One e-class in a basic block's acyclic multi-choice E-Graph.
#[derive(Clone, Copy, Debug)]
struct DpEClass {
    ty: Ty,
    loc: u32,
    /// First original instruction in this block mapped to this e-class (`NONE_U32` if synthesized).
    first_inst: u32,
    /// `true` if any instruction in this e-class feeds an effectful/non-egraph op or exits the block.
    is_root: bool,
    alts: [DpNodeAlt; MAX_ALTS_PER_CLASS],
    alt_count: u8,
}

impl DpEClass {
    fn new(ty: Ty, loc: u32, first_inst: u32, first_alt: DpNodeAlt) -> Self {
        Self {
            ty,
            loc,
            first_inst,
            is_root: false,
            alts: [first_alt; MAX_ALTS_PER_CLASS],
            alt_count: 1,
        }
    }

    fn push_alt(&mut self, alt: DpNodeAlt) {
        let cnt = self.alt_count as usize;
        for existing in &self.alts[..cnt] {
            if *existing == alt {
                return;
            }
        }
        if cnt < MAX_ALTS_PER_CLASS {
            self.alts[cnt] = alt;
            self.alt_count += 1;
        }
    }
}

/// CPU latency/size cost of a pure scalar integer binary op for global DAG extraction.
#[inline]
const fn op_dag_cost(op: Op) -> u32 {
    match op {
        Op::Mul => 3,
        Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => 12,
        other_egraph_ops!() | Op::Add | Op::Sub | Op::Neg | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl
         | Op::Lshr | Op::Ashr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select
         | Op::Zext | Op::Sext | Op::Trunc | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Asm
         | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::AsmBr => 2,
    }
}

#[inline]
const fn is_dp_pure_binop(op: Op) -> bool {
    matches!(
        op,
        Op::Add
            | Op::Sub
            | Op::Mul
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax
    )
}

#[inline]
const fn is_dp_associative(op: Op) -> bool {
    matches!(op, Op::Add | Op::And | Op::Or | Op::Xor)
}

#[inline]
fn canonical_bin_operands(op: Op, a: DpOperand, b: DpOperand) -> (DpOperand, DpOperand) {
    if !is_commutative(op) {
        return (a, b);
    }
    let key = |o: DpOperand| -> (u8, u32) {
        match o {
            DpOperand::External(v) => (0, v),
            DpOperand::Class(c) => (1, u32::from(c)),
        }
    };
    if key(a) > key(b) { (b, a) } else { (a, b) }
}

/// Extracted optimal DAG plan for one basic block.
struct BlockDpPlan {
    block_start_inst: usize,
    /// Maps `(inst - block_start_inst)` -> e-class ID (`NONE_U16` if not in multi-choice E-Graph).
    inst_to_class: Vec<u16>,
    classes: Vec<DpEClass>,
    /// `true` iff this e-class belongs to a component rewritten by Treewidth DP / DAG extraction.
    in_dp_component: Vec<bool>,
    /// `true` iff this e-class is materialized in the optimal extracted DAG.
    selected: Vec<bool>,
    /// Chosen alternative index in `classes[c].alts[..alt_count]`.
    chosen_alt: Vec<u8>,
}

impl BlockDpPlan {
    fn drop_with_alloc(self, alloc: Alloc<'_>) {
        self.inst_to_class.drop_with(alloc);
        self.classes.drop_with(alloc);
        self.in_dp_component.drop_with(alloc);
        self.selected.drop_with(alloc);
        self.chosen_alt.drop_with(alloc);
    }
}

/// Finds an existing e-class containing `target_alt` (with matching `ty`).
fn find_class_with_alt(classes: &[DpEClass], ty: Ty, target_alt: DpNodeAlt) -> Option<u16> {
    for (idx, cls) in classes.iter().enumerate() {
        if cls.ty != ty {
            continue;
        }
        for &alt in &cls.alts[..cls.alt_count as usize] {
            if alt == target_alt {
                return Some(idx as u16);
            }
        }
    }
    None
}

/// Checks if `start` can reach `target` through current e-class child links (guards acyclicity).
fn class_can_reach(classes: &[DpEClass], start: u16, target: u16) -> bool {
    if start == target {
        return true;
    }
    let mut visited = [false; MAX_BLOCK_CLASSES];
    let mut stack = [0u16; MAX_BLOCK_CLASSES];
    let mut sp = 0usize;
    if (start as usize) >= MAX_BLOCK_CLASSES {
        return true;
    }
    visited[start as usize] = true;
    stack[sp] = start;
    sp += 1;
    while sp > 0 {
        sp -= 1;
        let cur = stack[sp] as usize;
        let cls = &classes[cur];
        for &alt in &cls.alts[..cls.alt_count as usize] {
            let (c0, c1) = alt.child_classes();
            for ch in [c0, c1].into_iter().flatten() {
                if ch == target {
                    return true;
                }
                if (ch as usize) < MAX_BLOCK_CLASSES && !visited[ch as usize] {
                    visited[ch as usize] = true;
                    if sp < MAX_BLOCK_CLASSES {
                        stack[sp] = ch;
                        sp += 1;
                    }
                }
            }
        }
    }
    false
}

/// Interns or reuses a helper e-class for `alt` (e.g. `Shl(x, 1)` or `Add(a, b)`).
fn intern_helper_class(
    classes: &mut Vec<DpEClass>,
    ty: Ty,
    loc: u32,
    alt: DpNodeAlt,
    alloc: Alloc<'_>,
) -> Option<u16> {
    if let Some(existing) = find_class_with_alt(classes.as_slice(), ty, alt) {
        return Some(existing);
    }
    if classes.len() >= MAX_BLOCK_CLASSES {
        return None;
    }
    let id = classes.len() as u16;
    let mut cls = DpEClass::new(ty, loc, NONE_U32, alt);
    // Unify `Shl(x, 1)` and `Add(x, x)` ONLY for width > 1 (for `i1`, LIR masks shift count
    // `1 & 0 == 0` so `shl i1 x, 1 == x`, whereas `add i1 x, x == 0`).
    if ty.bits(64) > 1 {
        if let DpNodeAlt::BinConst { op: Op::Shl, lhs, rhs_const: 1, .. } = alt {
            cls.push_alt(DpNodeAlt::Bin {
                op: Op::Add,
                lhs,
                rhs: lhs,
                node_cost: op_dag_cost(Op::Add),
            });
        }
    }
    with alloc = alloc {
        classes.push(cls);
    }
    Some(id)
}

/// Bottom-up greedy local tree-cost extraction on one component, returning `(selected, chosen_alt,
/// true_deduplicated_dag_cost)` as the exact baseline for Treewidth DP comparison.
fn solve_component_tree_greedy(
    classes: &[DpEClass],
    comp: &[u16],
    global_to_local: &[u8; MAX_BLOCK_CLASSES],
) -> ([bool; MAX_COMP_CLASSES], [u8; MAX_COMP_CLASSES], u32) {
    let n = comp.len();
    let mut tree_cost = [INF_COST; MAX_COMP_CLASSES];
    let mut chosen_alt = [0u8; MAX_COMP_CLASSES];

    // Relax local tree costs over the acyclic DAG (at most `n` passes, converges in 1-3 passes).
    for _ in 0..n {
        let mut changed = false;
        for li in 0..n {
            let cls = &classes[comp[li] as usize];
            let mut best_c = INF_COST;
            let mut best_a = 0u8;
            for ai in 0..cls.alt_count as usize {
                let alt = cls.alts[ai];
                let mut c = alt.node_cost();
                let (c0, c1) = alt.child_classes();
                let mut ok = true;
                for ch in [c0, c1].into_iter().flatten() {
                    let lch = global_to_local[ch as usize];
                    if lch == NONE_U8 {
                        ok = false;
                        break;
                    }
                    let cc = tree_cost[lch as usize];
                    if cc >= INF_COST {
                        ok = false;
                        break;
                    }
                    c = c.saturating_add(cc);
                }
                if ok && c < best_c {
                    best_c = c;
                    best_a = ai as u8;
                }
            }
            if best_c != tree_cost[li] || best_a != chosen_alt[li] {
                tree_cost[li] = best_c;
                chosen_alt[li] = best_a;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Walk reachable selected nodes from component roots to compute true deduplicated DAG cost.
    let mut selected = [false; MAX_COMP_CLASSES];
    let mut stack = [0usize; MAX_COMP_CLASSES];
    let mut sp = 0usize;
    for li in 0..n {
        if classes[comp[li] as usize].is_root && !selected[li] {
            selected[li] = true;
            stack[sp] = li;
            sp += 1;
        }
    }
    while sp > 0 {
        sp -= 1;
        let li = stack[sp];
        let cls = &classes[comp[li] as usize];
        let alt = cls.alts[chosen_alt[li] as usize];
        let (c0, c1) = alt.child_classes();
        for ch in [c0, c1].into_iter().flatten() {
            let lch = global_to_local[ch as usize] as usize;
            if lch < n && !selected[lch] {
                selected[lch] = true;
                stack[sp] = lch;
                sp += 1;
            }
        }
    }

    let mut dag_cost = 0u32;
    for li in 0..n {
        if selected[li] {
            let cls = &classes[comp[li] as usize];
            dag_cost = dag_cost.saturating_add(cls.alts[chosen_alt[li] as usize].node_cost());
        }
    }
    (selected, chosen_alt, dag_cost)
}

/// Exact Bottom-Up Treewidth / Statewalk DP DAG extractor for bounded-treewidth (`<= 6`)
/// connected components.
///
/// Guarantees:
/// - Every selected e-class `c` has at least one chosen alternative whose children are ALL selected.
/// - Every root e-class is selected.
/// - Each selected e-class's `node_cost` is charged **exactly once** at its unique `owner_bag[c]`,
///   optimizing true deduplicated shared-subexpression DAG cost globally (zero ILP solver!).
/// - Returns `None` if the component exceeds [`MAX_EXTRACTION_TREEWIDTH`] (caller records fallback).
fn solve_component_treewidth_dp(
    classes: &[DpEClass],
    comp: &[u16],
    global_to_local: &[u8; MAX_BLOCK_CLASSES],
    alloc: Alloc<'_>,
) -> Option<([bool; MAX_COMP_CLASSES], [u8; MAX_COMP_CLASSES], u32)> {
    let n = comp.len();
    if n == 0 || n > MAX_COMP_CLASSES {
        return None;
    }

    // 1. Build primal clique graph: for each e-class `li`, form a clique over `{li} U all_children(li)`.
    let mut adj = [0u64; MAX_COMP_CLASSES];
    let mut clique_of = [0u64; MAX_COMP_CLASSES];
    for li in 0..n {
        let cls = &classes[comp[li] as usize];
        let mut mask = 1u64 << li;
        for ai in 0..cls.alt_count as usize {
            let (c0, c1) = cls.alts[ai].child_classes();
            for ch in [c0, c1].into_iter().flatten() {
                let lch = global_to_local[ch as usize];
                if lch == NONE_U8 || (lch as usize) >= n {
                    return None;
                }
                mask |= 1u64 << lch;
            }
        }
        if (mask.count_ones() as usize) > MAX_BAG_SIZE {
            return None;
        }
        clique_of[li] = mask;
        let mut rem = mask;
        while rem != 0 {
            let u = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            adj[u] |= mask & !(1u64 << u);
        }
    }

    // 2. Min-Degree elimination with hard width cap `MAX_EXTRACTION_TREEWIDTH` (`6`).
    let mut work_adj = adj;
    let mut alive_mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let mut bag_verts = [[0u8; MAX_BAG_SIZE]; MAX_COMP_CLASSES];
    let mut bag_len = [0u8; MAX_COMP_CLASSES];
    let mut bag_mask = [0u64; MAX_COMP_CLASSES];
    let mut elim_step = [NONE_U8; MAX_COMP_CLASSES];

    for step in 0..n {
        let mut best_v = NONE_U8;
        let mut best_deg = usize::MAX;
        let mut scan = alive_mask;
        while scan != 0 {
            let v = scan.trailing_zeros() as usize;
            scan &= scan - 1;
            let deg = (work_adj[v] & alive_mask).count_ones() as usize;
            if deg < best_deg {
                best_deg = deg;
                best_v = v as u8;
                if deg == 0 {
                    break;
                }
            }
        }
        if best_v == NONE_U8 || best_deg > MAX_EXTRACTION_TREEWIDTH {
            return None;
        }
        let v = best_v as usize;
        let nbrs = work_adj[v] & alive_mask;
        elim_step[v] = step as u8;
        bag_verts[step][0] = v as u8;
        let mut len = 1usize;
        let mut rem = nbrs;
        while rem != 0 {
            let u = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            bag_verts[step][len] = u as u8;
            len += 1;
        }
        bag_len[step] = len as u8;
        bag_mask[step] = (1u64 << v) | nbrs;

        // Fill edges among surviving neighbors of `v`.
        let mut fill = nbrs;
        while fill != 0 {
            let u = fill.trailing_zeros() as usize;
            fill &= fill - 1;
            work_adj[u] |= nbrs & !(1u64 << u);
        }
        alive_mask &= !(1u64 << v);
    }

    // 3. Connect elimination tree: parent of `step` is the earliest later-eliminated vertex in `B_step \ {v}`.
    let mut parent_bag = [NONE_U8; MAX_COMP_CLASSES];
    for step in 0..n {
        let len = bag_len[step] as usize;
        let mut earliest = NONE_U8;
        for j in 1..len {
            let u = bag_verts[step][j] as usize;
            let es = elim_step[u];
            if es < earliest {
                earliest = es;
            }
        }
        parent_bag[step] = earliest;
    }

    // 4. Assign unique `owner_bag[li]` containing `{li} U all_children(li)`.
    let mut owner_bag = [NONE_U8; MAX_COMP_CLASSES];
    for li in 0..n {
        let mut rem = clique_of[li];
        let mut first_step = NONE_U8;
        while rem != 0 {
            let u = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            if elim_step[u] < first_step {
                first_step = elim_step[u];
            }
        }
        if first_step == NONE_U8 || (bag_mask[first_step as usize] & clique_of[li]) != clique_of[li]
        {
            return None;
        }
        owner_bag[li] = first_step;
    }

    // 5. Bottom-Up Statewalk DP in elimination order `step = 0..n` (valid post-order since `parent > step`).
    let mut dp = guard_vec(
        with alloc = alloc { Vec::from_elem([INF_COST; MAX_BAG_STATES], n) },
        alloc,
    );
    let mut child_best_bit = guard_vec(
        with alloc = alloc { Vec::from_elem([0u8; MAX_SEP_STATES], n) },
        alloc,
    );

    // Helper: position of vertex `v` inside `bag_verts[step][..len]`.
    let pos_in_bag = |step: usize, v: u8| -> Option<u8> {
        let len = bag_len[step] as usize;
        for j in 0..len {
            if bag_verts[step][j] == v {
                return Some(j as u8);
            }
        }
        None
    };

    for step in 0..n {
        let len = bag_len[step] as usize;
        let num_states = 1usize << len;

        // Precompute root-bit mask and list of e-classes owned by `step`.
        let mut root_bits = 0usize;
        for j in 0..len {
            let li = bag_verts[step][j] as usize;
            if classes[comp[li] as usize].is_root {
                root_bits |= 1usize << j;
            }
        }
        let mut owned = [0u8; MAX_BAG_SIZE];
        let mut owned_pos = [0u8; MAX_BAG_SIZE];
        let mut owned_cnt = 0usize;
        for j in 0..len {
            let li = bag_verts[step][j] as usize;
            if owner_bag[li] as usize == step {
                owned[owned_cnt] = li as u8;
                owned_pos[owned_cnt] = j as u8;
                owned_cnt += 1;
            }
        }

        // Local cost for each valid bag state `mask`.
        for mask in 0..num_states {
            if (mask & root_bits) != root_bits {
                continue;
            }
            let mut cost = 0u32;
            let mut valid = true;
            for k in 0..owned_cnt {
                let li = owned[k] as usize;
                let bit = owned_pos[k] as usize;
                if ((mask >> bit) & 1) == 0 {
                    continue;
                }
                let cls = &classes[comp[li] as usize];
                let mut best_alt_cost = INF_COST;
                for ai in 0..cls.alt_count as usize {
                    let alt = cls.alts[ai];
                    let (c0, c1) = alt.child_classes();
                    let mut children_set = true;
                    for ch in [c0, c1].into_iter().flatten() {
                        let lch = global_to_local[ch as usize];
                        let Some(p) = pos_in_bag(step, lch) else {
                            children_set = false;
                            break;
                        };
                        if ((mask >> p) & 1) == 0 {
                            children_set = false;
                            break;
                        }
                    }
                    if children_set && alt.node_cost() < best_alt_cost {
                        best_alt_cost = alt.node_cost();
                    }
                }
                if best_alt_cost >= INF_COST {
                    valid = false;
                    break;
                }
                cost = cost.saturating_add(best_alt_cost);
            }
            if valid {
                dp[step][mask] = cost;
            }
        }

        // Merge every child bag `ch` whose `parent_bag[ch] == step`.
        for ch in 0..step {
            if parent_bag[ch] as usize != step {
                continue;
            }
            let ch_len = bag_len[ch] as usize;
            let sep_len = ch_len.saturating_sub(1);
            let sep_states = 1usize << sep_len;

            // Project `dp[ch]` over forgotten vertex `bag_verts[ch][0]` (bit 0).
            let mut sep_best = [INF_COST; MAX_SEP_STATES];
            for sep_idx in 0..sep_states {
                let c0 = dp[ch][sep_idx << 1];
                let c1 = dp[ch][(sep_idx << 1) | 1];
                if c1 < c0 {
                    sep_best[sep_idx] = c1;
                    child_best_bit[ch][sep_idx] = 1;
                } else {
                    sep_best[sep_idx] = c0;
                    child_best_bit[ch][sep_idx] = 0;
                }
            }

            // Map each separator vertex `bag_verts[ch][1..ch_len]` to its bit in parent bag `step`.
            let mut map_to_parent = [0u8; MAX_EXTRACTION_TREEWIDTH];
            for j in 0..sep_len {
                let v = bag_verts[ch][j + 1];
                let Some(p) = pos_in_bag(step, v) else {
                    return None;
                };
                map_to_parent[j] = p;
            }

            for p_mask in 0..num_states {
                let cur = dp[step][p_mask];
                if cur >= INF_COST {
                    continue;
                }
                let mut sep_idx = 0usize;
                for j in 0..sep_len {
                    if ((p_mask >> map_to_parent[j]) & 1) != 0 {
                        sep_idx |= 1usize << j;
                    }
                }
                let add = sep_best[sep_idx];
                if add >= INF_COST {
                    dp[step][p_mask] = INF_COST;
                } else {
                    dp[step][p_mask] = cur.saturating_add(add);
                }
            }
        }
    }

    // 6. Top-Down Backtracking from root bag(s) (`step = n-1` down to `0`).
    let mut chosen_mask = [0u8; MAX_COMP_CLASSES];
    let mut total_opt_cost = 0u32;
    for step in (0..n).rev() {
        let len = bag_len[step] as usize;
        let num_states = 1usize << len;
        let p = parent_bag[step];
        if p == NONE_U8 {
            let mut best_m = 0usize;
            let mut best_c = INF_COST;
            for mask in 0..num_states {
                if dp[step][mask] < best_c {
                    best_c = dp[step][mask];
                    best_m = mask;
                }
            }
            if best_c >= INF_COST {
                return None;
            }
            chosen_mask[step] = best_m as u8;
            total_opt_cost = total_opt_cost.saturating_add(best_c);
        } else {
            let p_step = p as usize;
            let p_mask = usize::from(chosen_mask[p_step]);
            let sep_len = len.saturating_sub(1);
            let mut sep_idx = 0usize;
            for j in 0..sep_len {
                let v = bag_verts[step][j + 1];
                let Some(pb) = pos_in_bag(p_step, v) else {
                    return None;
                };
                if ((p_mask >> pb) & 1) != 0 {
                    sep_idx |= 1usize << j;
                }
            }
            let fbit = usize::from(child_best_bit[step][sep_idx]);
            chosen_mask[step] = ((sep_idx << 1) | fbit) as u8;
        }
    }

    // Extract `(selected, chosen_alt)` for every e-class from its unique `owner_bag`.
    let mut selected = [false; MAX_COMP_CLASSES];
    let mut chosen_alt = [0u8; MAX_COMP_CLASSES];
    for li in 0..n {
        let ob = owner_bag[li] as usize;
        let mask = usize::from(chosen_mask[ob]);
        let Some(bit) = pos_in_bag(ob, li as u8) else {
            return None;
        };
        if ((mask >> bit) & 1) == 0 {
            continue;
        }
        selected[li] = true;
        let cls = &classes[comp[li] as usize];
        let mut best_c = INF_COST;
        let mut best_a = 0u8;
        for ai in 0..cls.alt_count as usize {
            let alt = cls.alts[ai];
            let (c0, c1) = alt.child_classes();
            let mut ok = true;
            for ch in [c0, c1].into_iter().flatten() {
                let lch = global_to_local[ch as usize];
                let Some(p) = pos_in_bag(ob, lch) else {
                    ok = false;
                    break;
                };
                if ((mask >> p) & 1) == 0 {
                    ok = false;
                    break;
                }
            }
            if ok && alt.node_cost() < best_c {
                best_c = alt.node_cost();
                best_a = ai as u8;
            }
        }
        if best_c >= INF_COST {
            return None;
        }
        chosen_alt[li] = best_a;
    }

    Some((selected, chosen_alt, total_opt_cost))
}

/// Builds a basic block's acyclic multi-choice E-Graph and extracts globally optimal shared DAGs
/// via bounded Treewidth / Statewalk DP (`tw <= 6`), updating `stats`.
/// Returns `Some(BlockDpPlan)` only if at least one component has a multi-choice DP extraction
/// that improves DAG cost or selects a rewritten e-node.
fn build_and_extract_block_dp<'a>(
    view: View<'_>,
    b_u32: u32,
    plans: &[RewritePlan],
    used_outside_block: &[bool],
    stats: &mut EgraphBceStats,
    alloc: Alloc<'a>,
) -> Option<BlockDpPlan> {
    let range = view.block(Block(b_u32));
    let b_len = range.len();
    if b_len < 2 {
        return None;
    }

    let mut inst_to_class = with alloc = alloc { Vec::from_elem(NONE_U16, b_len) };
    let mut classes = with alloc = alloc { Vec::<DpEClass>::new() };

    let resolve_opnd = |old_v: u32, inst_to_class: &[u16]| -> DpOperand {
        let rv = resolve_alias(old_v, plans);
        if range.contains(&(rv as usize)) {
            let c = inst_to_class[rv as usize - range.start];
            if c != NONE_U16 {
                return DpOperand::Class(c);
            }
        }
        DpOperand::External(rv)
    };

    // 1. Populate pure scalar integer binary ops in block order with algebraic alternatives.
    for inst in range.start..range.end {
        if classes.len() >= MAX_BLOCK_CLASSES {
            break;
        }
        let ty = view.ty(Value(inst as u32));
        if !ty.is_scalar() || !ty.is_int() {
            continue;
        }
        let width = ty.bits(view.head.ptr_bits);
        let wmask = width_mask(width);
        let loc = view.locs[inst];
        let local_idx = inst - range.start;

        // Decode either a Step-3 `BinaryWithConst` or an unrewritten pure binary instruction.
        let (eff_op, lhs_opnd, rhs_opnd, rhs_const_opt) = match plans[inst] {
            RewritePlan::BinaryWithConst { op, lhs, rhs_const } if is_dp_pure_binop(op) => {
                let lo = resolve_opnd(lhs, inst_to_class.as_slice());
                (op, lo, DpOperand::External(NONE_U32), Some(rhs_const & wmask))
            }
            RewritePlan::Keep => {
                let op = view.op(inst);
                if !is_dp_pure_binop(op) {
                    continue;
                }
                let mut o = view.operands(inst);
                let a = resolve_alias(o.value().0, plans);
                let b = resolve_alias(o.value().0, plans);
                let ca = resolve_const(view, a, plans).map(|(c, _)| c & wmask);
                let cb = resolve_const(view, b, plans).map(|(c, _)| c & wmask);
                if let Some(c) = cb {
                    (op, resolve_opnd(a, inst_to_class.as_slice()), DpOperand::External(NONE_U32), Some(c))
                } else if is_commutative(op) && ca.is_some() {
                    (
                        op,
                        resolve_opnd(b, inst_to_class.as_slice()),
                        DpOperand::External(NONE_U32),
                        ca,
                    )
                } else {
                    let lo = resolve_opnd(a, inst_to_class.as_slice());
                    let ro = resolve_opnd(b, inst_to_class.as_slice());
                    let (cl, cr) = canonical_bin_operands(op, lo, ro);
                    (op, cl, cr, None)
                }
            }
            RewritePlan::BinaryWithConst { .. } | RewritePlan::Alias(_) | RewritePlan::ConstInt(_)
            | RewritePlan::Binary { .. } | RewritePlan::RebasedMem { .. } | RewritePlan::SliceCmp { .. }
            | RewritePlan::SwitchLut(_) | RewritePlan::DataRule(_) => continue,
        };

        let primary_alt = if let Some(rc) = rhs_const_opt {
            DpNodeAlt::BinConst { op: eff_op, lhs: lhs_opnd, rhs_const: rc, node_cost: op_dag_cost(eff_op) }
        } else {
            DpNodeAlt::Bin { op: eff_op, lhs: lhs_opnd, rhs: rhs_opnd, node_cost: op_dag_cost(eff_op) }
        };

        // Check if this exact expression (or canonical equivalent `Add(x, x) == Shl(x, 1)` for
        // `width > 1`) already exists in the block's E-Graph!
        let mut cid_opt = find_class_with_alt(classes.as_slice(), ty, primary_alt);
        if cid_opt.is_none()
            && width > 1
            && eff_op == Op::Add
            && rhs_const_opt.is_none()
            && lhs_opnd == rhs_opnd
        {
            let shl1 = DpNodeAlt::BinConst {
                op: Op::Shl,
                lhs: lhs_opnd,
                rhs_const: 1,
                node_cost: op_dag_cost(Op::Shl),
            };
            cid_opt = find_class_with_alt(classes.as_slice(), ty, shl1);
        }

        let cid = if let Some(existing) = cid_opt {
            classes[existing as usize].push_alt(primary_alt);
            if classes[existing as usize].first_inst == NONE_U32 {
                classes[existing as usize].first_inst = inst as u32;
            }
            existing
        } else {
            let id = classes.len() as u16;
            let mut cls = DpEClass::new(ty, loc, inst as u32, primary_alt);
            // Unify `Shl(x, 1)` <-> `Add(x, x)` strictly for `width > 1`.
            if eff_op == Op::Shl && rhs_const_opt == Some(1) && width > 1 {
                cls.push_alt(DpNodeAlt::Bin {
                    op: Op::Add,
                    lhs: lhs_opnd,
                    rhs: lhs_opnd,
                    node_cost: op_dag_cost(Op::Add),
                });
            } else if eff_op == Op::Add && rhs_const_opt.is_none() && lhs_opnd == rhs_opnd && width > 1 {
                cls.push_alt(DpNodeAlt::BinConst {
                    op: Op::Shl,
                    lhs: lhs_opnd,
                    rhs_const: 1,
                    node_cost: op_dag_cost(Op::Shl),
                });
            }
            with alloc = alloc {
                classes.push(cls);
            }
            id
        };
        inst_to_class[local_idx] = cid;

        // Add algebraic strength-reduction alternatives so Treewidth DP can exploit DAG sharing:
        // - `Mul(x, 3) <-> Add(Shl(x, 1), x)`
        // - `Mul(x, 5) <-> Add(Shl(x, 2), x)`
        // - `Mul(x, 6) <-> Shl(Mul(x, 3), 1)` & `Add(Shl(x, 2), Shl(x, 1))`
        // - `Mul(x, 7) <-> Sub(Shl(x, 3), x)`
        // - `Mul(x, 9) <-> Add(Shl(x, 3), x)`
        // - `Mul(x, 10) <-> Shl(Mul(x, 5), 1)`
        if eff_op == Op::Mul {
            if let Some(rc) = rhs_const_opt {
                match rc {
                    3 if width > 1 => {
                        let shl1 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 1,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let Some(c_2x) = intern_helper_class(&mut classes, ty, loc, shl1, alloc) {
                            if !class_can_reach(classes.as_slice(), c_2x, cid) {
                                let (a, b) = canonical_bin_operands(Op::Add, DpOperand::Class(c_2x), lhs_opnd);
                                classes[cid as usize].push_alt(DpNodeAlt::Bin {
                                    op: Op::Add,
                                    lhs: a,
                                    rhs: b,
                                    node_cost: op_dag_cost(Op::Add),
                                });
                            }
                        }
                    }
                    5 if width > 2 => {
                        let shl2 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 2,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let Some(c_4x) = intern_helper_class(&mut classes, ty, loc, shl2, alloc) {
                            if !class_can_reach(classes.as_slice(), c_4x, cid) {
                                let (a, b) = canonical_bin_operands(Op::Add, DpOperand::Class(c_4x), lhs_opnd);
                                classes[cid as usize].push_alt(DpNodeAlt::Bin {
                                    op: Op::Add,
                                    lhs: a,
                                    rhs: b,
                                    node_cost: op_dag_cost(Op::Add),
                                });
                            }
                        }
                    }
                    6 if width > 2 => {
                        let mul3 = DpNodeAlt::BinConst {
                            op: Op::Mul,
                            lhs: lhs_opnd,
                            rhs_const: 3,
                            node_cost: op_dag_cost(Op::Mul),
                        };
                        if let Some(c_3x) = find_class_with_alt(classes.as_slice(), ty, mul3) {
                            if !class_can_reach(classes.as_slice(), c_3x, cid) {
                                classes[cid as usize].push_alt(DpNodeAlt::BinConst {
                                    op: Op::Shl,
                                    lhs: DpOperand::Class(c_3x),
                                    rhs_const: 1,
                                    node_cost: op_dag_cost(Op::Shl),
                                });
                            }
                        }
                        let shl1 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 1,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        let shl2 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 2,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let (Some(c_2x), Some(c_4x)) = (
                            intern_helper_class(&mut classes, ty, loc, shl1, alloc),
                            intern_helper_class(&mut classes, ty, loc, shl2, alloc),
                        ) {
                            if !class_can_reach(classes.as_slice(), c_2x, cid)
                                && !class_can_reach(classes.as_slice(), c_4x, cid)
                            {
                                let (a, b) = canonical_bin_operands(
                                    Op::Add,
                                    DpOperand::Class(c_4x),
                                    DpOperand::Class(c_2x),
                                );
                                classes[cid as usize].push_alt(DpNodeAlt::Bin {
                                    op: Op::Add,
                                    lhs: a,
                                    rhs: b,
                                    node_cost: op_dag_cost(Op::Add),
                                });
                            }
                        }
                    }
                    7 if width > 3 => {
                        let shl3 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 3,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let Some(c_8x) = intern_helper_class(&mut classes, ty, loc, shl3, alloc) {
                            if !class_can_reach(classes.as_slice(), c_8x, cid) {
                                classes[cid as usize].push_alt(DpNodeAlt::Bin {
                                    op: Op::Sub,
                                    lhs: DpOperand::Class(c_8x),
                                    rhs: lhs_opnd,
                                    node_cost: op_dag_cost(Op::Sub),
                                });
                            }
                        }
                    }
                    9 if width > 3 => {
                        let shl3 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 3,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let Some(c_8x) = intern_helper_class(&mut classes, ty, loc, shl3, alloc) {
                            if !class_can_reach(classes.as_slice(), c_8x, cid) {
                                let (a, b) = canonical_bin_operands(Op::Add, DpOperand::Class(c_8x), lhs_opnd);
                                classes[cid as usize].push_alt(DpNodeAlt::Bin {
                                    op: Op::Add,
                                    lhs: a,
                                    rhs: b,
                                    node_cost: op_dag_cost(Op::Add),
                                });
                            }
                        }
                    }
                    10 if width > 2 => {
                        let mul5 = DpNodeAlt::BinConst {
                            op: Op::Mul,
                            lhs: lhs_opnd,
                            rhs_const: 5,
                            node_cost: op_dag_cost(Op::Mul),
                        };
                        if let Some(c_5x) = find_class_with_alt(classes.as_slice(), ty, mul5) {
                            if !class_can_reach(classes.as_slice(), c_5x, cid) {
                                classes[cid as usize].push_alt(DpNodeAlt::BinConst {
                                    op: Op::Shl,
                                    lhs: DpOperand::Class(c_5x),
                                    rhs_const: 1,
                                    node_cost: op_dag_cost(Op::Shl),
                                });
                            }
                        }
                    }
                    0.. => {}
                }
            }
        }

        // Distributivity factoring: `Add/Sub(Mul(a, k), Mul(b, k)) <-> Mul(Add/Sub(a, b), k)`.
        if matches!(eff_op, Op::Add | Op::Sub) && rhs_const_opt.is_none() {
            if let (DpOperand::Class(cl), DpOperand::Class(cr)) = (lhs_opnd, rhs_opnd) {
                let alt_l = classes[cl as usize].alts[0];
                let alt_r = classes[cr as usize].alts[0];
                match (alt_l, alt_r) {
                    (
                        DpNodeAlt::BinConst { op: Op::Mul, lhs: a, rhs_const: k1, .. },
                        DpNodeAlt::BinConst { op: Op::Mul, lhs: b, rhs_const: k2, .. },
                    ) if k1 == k2 => {
                        let (na, nb) = canonical_bin_operands(eff_op, a, b);
                        let inner_alt = DpNodeAlt::Bin {
                            op: eff_op,
                            lhs: na,
                            rhs: nb,
                            node_cost: op_dag_cost(eff_op),
                        };
                        if let Some(c_ab) = intern_helper_class(&mut classes, ty, loc, inner_alt, alloc) {
                            if !class_can_reach(classes.as_slice(), c_ab, cid) {
                                classes[cid as usize].push_alt(DpNodeAlt::BinConst {
                                    op: Op::Mul,
                                    lhs: DpOperand::Class(c_ab),
                                    rhs_const: k1,
                                    node_cost: op_dag_cost(Op::Mul),
                                });
                            }
                        }
                    }
                    (
                        DpNodeAlt::Bin { op: Op::Mul, lhs: a1, rhs: a2, .. },
                        DpNodeAlt::Bin { op: Op::Mul, lhs: b1, rhs: b2, .. },
                    ) => {
                        let shared = if a2 == b2 {
                            Some((a1, b1, a2))
                        } else if a1 == b1 {
                            Some((a2, b2, a1))
                        } else if a1 == b2 {
                            Some((a2, b1, a1))
                        } else if a2 == b1 {
                            Some((a1, b2, a2))
                        } else {
                            None
                        };
                        if let Some((x, y, k)) = shared {
                            let (nx, ny) = canonical_bin_operands(eff_op, x, y);
                            let inner_alt = DpNodeAlt::Bin {
                                op: eff_op,
                                lhs: nx,
                                rhs: ny,
                                node_cost: op_dag_cost(eff_op),
                            };
                            if let Some(c_xy) =
                                intern_helper_class(&mut classes, ty, loc, inner_alt, alloc)
                            {
                                if !class_can_reach(classes.as_slice(), c_xy, cid) {
                                    let (ml, mr) =
                                        canonical_bin_operands(Op::Mul, DpOperand::Class(c_xy), k);
                                    classes[cid as usize].push_alt(DpNodeAlt::Bin {
                                        op: Op::Mul,
                                        lhs: ml,
                                        rhs: mr,
                                        node_cost: op_dag_cost(Op::Mul),
                                    });
                                }
                            }
                        }
                    }
                    (DpNodeAlt::BinConst { .. } | DpNodeAlt::Bin { .. }, _) => {}
                }
            }
        }

        // Associative reassociation sharing when `op(b, c)` or `op(a, c)` is ALREADY live in block.
        if is_dp_associative(eff_op) && rhs_const_opt.is_none() {
            for (inner_opnd, outer_opnd) in [(lhs_opnd, rhs_opnd), (rhs_opnd, lhs_opnd)] {
                if let DpOperand::Class(inner_c) = inner_opnd {
                    if let DpNodeAlt::Bin { op: inner_op, lhs: a, rhs: b, .. } =
                        classes[inner_c as usize].alts[0]
                    {
                        if inner_op == eff_op {
                            for (other_in, keep_in) in [(b, a), (a, b)] {
                                let (p0, p1) = canonical_bin_operands(eff_op, other_in, outer_opnd);
                                let probe = DpNodeAlt::Bin {
                                    op: eff_op,
                                    lhs: p0,
                                    rhs: p1,
                                    node_cost: op_dag_cost(eff_op),
                                };
                                if let Some(existing_c) =
                                    find_class_with_alt(classes.as_slice(), ty, probe)
                                {
                                    if !class_can_reach(classes.as_slice(), existing_c, cid) {
                                        let (nl, nr) = canonical_bin_operands(
                                            eff_op,
                                            keep_in,
                                            DpOperand::Class(existing_c),
                                        );
                                        classes[cid as usize].push_alt(DpNodeAlt::Bin {
                                            op: eff_op,
                                            lhs: nl,
                                            rhs: nr,
                                            node_cost: op_dag_cost(eff_op),
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let n_classes = classes.len();
    if n_classes == 0 {
        inst_to_class.drop_with(alloc);
        classes.drop_with(alloc);
        return None;
    }

    // 2. Mark roots (values escaping the block or feeding effectful / non-egraph instructions).
    for inst in range.start..range.end {
        let local_idx = inst - range.start;
        let my_c = inst_to_class[local_idx];
        if my_c != NONE_U16 && used_outside_block[inst] {
            classes[my_c as usize].is_root = true;
        }
        if my_c == NONE_U16 {
            // Effectful/terminator/non-egraph consumer pins its pure operands as roots!
            view.each_value(inst, |old_v| {
                let rv = resolve_alias(old_v, plans);
                if range.contains(&(rv as usize)) {
                    let oc = inst_to_class[rv as usize - range.start];
                    if oc != NONE_U16 {
                        classes[oc as usize].is_root = true;
                    }
                }
            });
        }
    }

    // 3. Find e-classes reachable from roots, then partition into undirected connected components.
    let mut reachable_cls = [false; MAX_BLOCK_CLASSES];
    let mut rstack = [0u16; MAX_BLOCK_CLASSES];
    let mut rsp = 0usize;
    for c in 0..n_classes {
        if classes[c].is_root {
            reachable_cls[c] = true;
            rstack[rsp] = c as u16;
            rsp += 1;
        }
    }
    while rsp > 0 {
        rsp -= 1;
        let cur = rstack[rsp] as usize;
        for ai in 0..classes[cur].alt_count as usize {
            let (c0, c1) = classes[cur].alts[ai].child_classes();
            for ch in [c0, c1].into_iter().flatten() {
                if !reachable_cls[ch as usize] {
                    reachable_cls[ch as usize] = true;
                    rstack[rsp] = ch;
                    rsp += 1;
                }
            }
        }
    }

    let mut in_dp_component = with alloc = alloc { Vec::from_elem(false, n_classes) };
    let mut selected = with alloc = alloc { Vec::from_elem(false, n_classes) };
    let mut chosen_alt = with alloc = alloc { Vec::from_elem(0u8, n_classes) };
    let mut comp_visited = [false; MAX_BLOCK_CLASSES];
    let mut any_dp_active = false;

    for seed in 0..n_classes {
        if !reachable_cls[seed] || comp_visited[seed] {
            continue;
        }
        // BFS undirected connected component over reachable e-classes.
        let mut comp = [0u16; MAX_BLOCK_CLASSES];
        let mut comp_len = 0usize;
        comp_visited[seed] = true;
        comp[comp_len] = seed as u16;
        comp_len += 1;
        let mut head = 0usize;
        let mut has_multi_choice = false;
        while head < comp_len {
            let cur = comp[head] as usize;
            head += 1;
            if classes[cur].alt_count >= 2 {
                has_multi_choice = true;
            }
            // Outgoing edges.
            for ai in 0..classes[cur].alt_count as usize {
                let (c0, c1) = classes[cur].alts[ai].child_classes();
                for ch in [c0, c1].into_iter().flatten() {
                    if reachable_cls[ch as usize] && !comp_visited[ch as usize] {
                        comp_visited[ch as usize] = true;
                        comp[comp_len] = ch;
                        comp_len += 1;
                    }
                }
            }
            // Incoming edges from other reachable classes.
            for other in 0..n_classes {
                if !reachable_cls[other] || comp_visited[other] {
                    continue;
                }
                let mut touches = false;
                for ai in 0..classes[other].alt_count as usize {
                    let (c0, c1) = classes[other].alts[ai].child_classes();
                    if c0 == Some(cur as u16) || c1 == Some(cur as u16) {
                        touches = true;
                        break;
                    }
                }
                if touches {
                    comp_visited[other] = true;
                    comp[comp_len] = other as u16;
                    comp_len += 1;
                }
            }
        }

        if !has_multi_choice {
            continue;
        }

        // Only solve components that fit in `MAX_COMP_CLASSES`; otherwise record fallback explicitly.
        if comp_len > MAX_COMP_CLASSES {
            stats.treewidth_dp_fallbacks = stats.treewidth_dp_fallbacks.saturating_add(1);
            continue;
        }

        let mut global_to_local = [NONE_U8; MAX_BLOCK_CLASSES];
        for li in 0..comp_len {
            global_to_local[comp[li] as usize] = li as u8;
        }
        let (greedy_sel, greedy_alt, greedy_dag_cost) =
            solve_component_tree_greedy(classes.as_slice(), &comp[..comp_len], &global_to_local);

        match solve_component_treewidth_dp(
            classes.as_slice(),
            &comp[..comp_len],
            &global_to_local,
            alloc,
        ) {
            Some((dp_sel, dp_alt, dp_dag_cost)) => {
                stats.treewidth_dp_extractions = stats.treewidth_dp_extractions.saturating_add(1);
                let (win_sel, win_alt, saved) = if dp_dag_cost <= greedy_dag_cost {
                    (dp_sel, dp_alt, greedy_dag_cost - dp_dag_cost)
                } else {
                    (greedy_sel, greedy_alt, 0)
                };
                stats.treewidth_dp_cost_saved = stats.treewidth_dp_cost_saved.saturating_add(saved);
                // Commit extracted component whenever DP saves DAG cost or selects any non-0 alt.
                let mut any_non_orig = saved > 0;
                for li in 0..comp_len {
                    if win_sel[li] && win_alt[li] != 0 {
                        any_non_orig = true;
                        break;
                    }
                    if !win_sel[li] && classes[comp[li] as usize].first_inst != NONE_U32 {
                        any_non_orig = true;
                        break;
                    }
                }
                if any_non_orig {
                    any_dp_active = true;
                    for li in 0..comp_len {
                        let gc = comp[li] as usize;
                        in_dp_component[gc] = true;
                        selected[gc] = win_sel[li];
                        chosen_alt[gc] = win_alt[li];
                    }
                }
            }
            None => {
                stats.treewidth_dp_fallbacks = stats.treewidth_dp_fallbacks.saturating_add(1);
            }
        }
    }

    if !any_dp_active {
        inst_to_class.drop_with(alloc);
        classes.drop_with(alloc);
        in_dp_component.drop_with(alloc);
        selected.drop_with(alloc);
        chosen_alt.drop_with(alloc);
        return None;
    }

    // Any pure e-class unreachable from roots is dead inside this block; mark it skipped so no
    // dead consumer can fall through to Step-6 copy and reference an unselected DP e-class.
    for c in 0..n_classes {
        if !reachable_cls[c] {
            in_dp_component[c] = true;
            selected[c] = false;
        }
    }

    Some(BlockDpPlan {
        block_start_inst: range.start,
        inst_to_class,
        classes,
        in_dp_component,
        selected,
        chosen_alt,
    })
}

/// Lazily emits `root_cid` (and any un-emitted child e-classes in topological post-order) into
/// `writer`, caching each materialized e-class in `dp_emitted` so shared subexpressions emit ONCE.
#[expect(
    clippy::too_many_arguments,
    reason = "topological DAG emitter updating value map and fixup list"
)]
fn emit_dp_class(
    plan: &BlockDpPlan,
    root_cid: u16,
    dp_emitted: &mut [u32],
    writer: &mut FuncWriter<'_>,
    val_map: &[u32],
    plans: &[RewritePlan],
    val_fixups: &mut Vec<(FixupSite, u32)>,
    alloc: Alloc<'_>,
) -> u32 {
    if dp_emitted[root_cid as usize] != NONE_U32 {
        return dp_emitted[root_cid as usize];
    }
    let mut stack = [0u16; MAX_BLOCK_CLASSES];
    let mut sp = 0usize;
    stack[sp] = root_cid;
    sp += 1;

    while sp > 0 {
        let cid = stack[sp - 1] as usize;
        if dp_emitted[cid] != NONE_U32 {
            sp -= 1;
            continue;
        }
        let cls = &plan.classes[cid];
        let alt = cls.alts[plan.chosen_alt[cid] as usize];
        let (c0, c1) = alt.child_classes();
        let mut pushed_child = false;
        for ch in [c0, c1].into_iter().flatten() {
            if dp_emitted[ch as usize] == NONE_U32 && sp < MAX_BLOCK_CLASSES {
                stack[sp] = ch;
                sp += 1;
                pushed_child = true;
            }
        }
        if pushed_child {
            continue;
        }

        sp -= 1;
        let emitted_v = match alt {
            DpNodeAlt::Bin { op, lhs, rhs, .. } => {
                let (lv, l_fix) = match lhs {
                    DpOperand::Class(ch) => (dp_emitted[ch as usize], NONE_U32),
                    DpOperand::External(ov) => {
                        let rv = resolve_alias(ov, plans);
                        (val_map[rv as usize], rv)
                    }
                };
                let (rv_val, r_fix) = match rhs {
                    DpOperand::Class(ch) => (dp_emitted[ch as usize], NONE_U32),
                    DpOperand::External(ov) => {
                        let rv = resolve_alias(ov, plans);
                        (val_map[rv as usize], rv)
                    }
                };
                let extra_pos = writer.func.extra.len();
                let v = writer.binary(op, Flags::NONE, cls.ty, Value(lv), Value(rv_val), cls.loc);
                if lv == NONE_U32 && l_fix != NONE_U32 {
                    with alloc = alloc {
                        val_fixups.push((FixupSite::Extra(extra_pos), l_fix));
                    }
                }
                if rv_val == NONE_U32 && r_fix != NONE_U32 {
                    with alloc = alloc {
                        val_fixups.push((FixupSite::Extra(extra_pos + 1), r_fix));
                    }
                }
                v.0
            }
            DpNodeAlt::BinConst { op, lhs, rhs_const, .. } => {
                let (lv, l_fix) = match lhs {
                    DpOperand::Class(ch) => (dp_emitted[ch as usize], NONE_U32),
                    DpOperand::External(ov) => {
                        let rv = resolve_alias(ov, plans);
                        (val_map[rv as usize], rv)
                    }
                };
                let c_val = writer.iconst(cls.ty, rhs_const, cls.loc);
                let extra_pos = writer.func.extra.len();
                let v = writer.binary(op, Flags::NONE, cls.ty, Value(lv), c_val, cls.loc);
                if lv == NONE_U32 && l_fix != NONE_U32 {
                    with alloc = alloc {
                        val_fixups.push((FixupSite::Extra(extra_pos), l_fix));
                    }
                }
                v.0
            }
        };
        dp_emitted[cid] = emitted_v;
    }

    dp_emitted[root_cid as usize]
}

/// Runs the bounded Acyclic E-Graph algebraic simplifier + colored branch-fact BCE +
/// exact Treewidth / Statewalk DP DAG extraction pass (production policy: zero planted bugs).
pub fn optimize_egraph_and_bce<'a>(
    view: View<'_>,
    fuel: EgraphBceFuel,
    alloc: Alloc<'a>,
) -> Result<EgraphBceOutput<'a>, StageBOptError> {
    optimize_egraph_and_bce_with_policy::<NoBcePlant>(view, fuel, alloc)
}

/// Parameterized entry point allowing DST planted-bug controls (`NoBcePlant` vs `UnsoundBcePlant`).
pub(crate) fn optimize_egraph_and_bce_with_policy<'a, P: EgraphBcePlantPolicy>(
    view: View<'_>,
    fuel: EgraphBceFuel,
    alloc: Alloc<'a>,
) -> Result<EgraphBceOutput<'a>, StageBOptError> {
    let (output, stats) = egraph_changes::<P>(view, fuel, alloc)?;
    Ok(EgraphBceOutput {
        changed: output.is_some(),
        func: output.unwrap_or_else(|| view.to_func_in(alloc)),
        stats,
    })
}

pub(super) fn egraph_changes<'a, P: EgraphBcePlantPolicy>(
    view: View<'_>,
    fuel: EgraphBceFuel,
    alloc: Alloc<'a>,
) -> super::PassResult<'a, EgraphBceStats> {
    verify_in(view, alloc).map_err(|error| StageBOptError::Verify {
        pass: "egraph_bce_entry",
        error,
    })?;

    let cpu = !Conv::from_byte(view.sig(SigId(view.head.sig)).conv).is_some_and(Conv::is_gpu);
    let initial_cfg = CfgAnalysis::build(&view, alloc);
    let promoted = if cpu {
        promote_enum_slot_tags(view, &initial_cfg, fuel.max_rewrites, alloc)?
    } else {
        None
    };
    let tagphi_promoted = promoted.as_ref().map_or(0, |(_, count)| *count);
    let view = promoted.as_ref().map_or(view, |(func, _)| func.view());
    let promoted_cfg = promoted.as_ref().map(|_| CfgAnalysis::build(&view, alloc));
    let cfg = promoted_cfg.as_ref().unwrap_or(&initial_cfg);
    let n_insts = view.len();
    let n_blocks = view.blocks();
    if n_insts == 0 || n_blocks == 0 {
        return Ok((None, EgraphBceStats::default()));
    }

    let mut block_of = guard_vec(with alloc = alloc { Vec::from_elem(0u32, n_insts) }, alloc);
    for b in 0..n_blocks {
        let range = view.block(Block(b as u32));
        for inst in range.start..range.end {
            block_of[inst] = b as u32;
        }
    }

    // 1. Monotone Known-Bits + Unsigned/Signed Interval Dataflow in SoA storage (O(rounds * N)).
    let mut facts_soa = LinearGuard::new(
        with alloc = alloc {
            Soa::<(u128, u128, u128, u128, i128, i128)>::with_capacity(n_insts)
        },
        move |s| s.drop_with(alloc),
    );
    for inst in 0..n_insts {
        let ty = view.ty(Value(inst as u32));
        let w = if ty.is_scalar() && ty.is_int() { ty.bits(view.head.ptr_bits) } else { 64 };
        let top = ValueFacts::top(w);
        with alloc = alloc {
            facts_soa.push((top.zeros, top.ones, top.umin, top.umax, top.smin, top.smax));
        }
    }

    // Track incoming edge arguments for block parameters so loop IVs get sound init/step facts.
    for _round in 0..fuel.max_dataflow_rounds.max(1) {
        let mut changed = false;
        for &b_u32 in &cfg.rpo {
            let range = view.block(Block(b_u32));
            for inst in range.start..range.end {
                let ty = view.ty(Value(inst as u32));
                if !ty.is_scalar() || !ty.is_int() {
                    continue;
                }
                let op = view.op(inst);
                if op == Op::Param {
                    continue;
                }
                let next = transfer_op(view, inst, &facts_soa);
                let (zs, os, umins, umaxs, smins, smaxs) = facts_soa.columns_mut();
                if zs[inst] != next.zeros
                    || os[inst] != next.ones
                    || umins[inst] != next.umin
                    || umaxs[inst] != next.umax
                    || smins[inst] != next.smin
                    || smaxs[inst] != next.smax
                {
                    zs[inst] = next.zeros;
                    os[inst] = next.ones;
                    umins[inst] = next.umin;
                    umaxs[inst] = next.umax;
                    smins[inst] = next.smin;
                    smaxs[inst] = next.smax;
                    changed = true;
                }
            }
        }
        // Join incoming edge arguments into non-entry block parameters (sound widening on backedges).
        for &b_u32 in &cfg.rpo {
            if b_u32 == 0 {
                continue;
            }
            let p_range = view.params(Block(b_u32));
            if p_range.is_empty() {
                continue;
            }
            for p_idx in 0..p_range.len() {
                let p_inst = p_range.start + p_idx;
                let ty = view.ty(Value(p_inst as u32));
                if !ty.is_scalar() || !ty.is_int() {
                    continue;
                }
                let w = ty.bits(view.head.ptr_bits);
                let mut acc: Option<ValueFacts> = None;
                let mut all_valid = true;
                for &pred in cfg.preds(b_u32) {
                    let term = view.terminator(Block(pred));
                    let mut found_edge = false;
                    let mut edge_arg: Option<u32> = None;
                    match view.op(term) {
                        Op::Jump => {
                            let mut o = view.operands(term);
                            let t = o.target();
                            if t.block.0 == b_u32 && p_idx < t.args.len() {
                                found_edge = true;
                                edge_arg = Some(t.args.get(p_idx).0);
                            }
                        }
                        Op::Br => {
                            let mut o = view.operands(term);
                            let _ = o.value();
                            let t1 = o.target();
                            let t2 = o.target();
                            if t1.block.0 == b_u32 && p_idx < t1.args.len() {
                                found_edge = true;
                                edge_arg = Some(t1.args.get(p_idx).0);
                            }
                            if t2.block.0 == b_u32 && p_idx < t2.args.len() {
                                found_edge = true;
                                let v = t2.args.get(p_idx);
                                let (zs, os, umins, umaxs, smins, smaxs) = facts_soa.columns();
                                let fv = ValueFacts {
                                    zeros: zs[v.index()],
                                    ones: os[v.index()],
                                    umin: umins[v.index()],
                                    umax: umaxs[v.index()],
                                    smin: smins[v.index()],
                                    smax: smaxs[v.index()],
                                };
                                acc = Some(match acc {
                                    None => fv,
                                    Some(cur) => cur.join(fv, w),
                                });
                            }
                        }
                        other_egraph_ops!() | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
                         | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
                         | Op::Ashr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select
                         | Op::Zext | Op::Sext | Op::Trunc | Op::SlotLive | Op::SlotDead | Op::Load
                         | Op::Store | Op::Asm | Op::FrameAddress | Op::StackPointer | Op::Switch
                         | Op::Return | Op::AsmBr => {
                            all_valid = false;
                        }
                    }
                    if !found_edge {
                        all_valid = false;
                        break;
                    }
                    if let Some(arg) = edge_arg {
                        let (zs, os, umins, umaxs, smins, smaxs) = facts_soa.columns();
                        let mut fv = ValueFacts {
                            zeros: zs[arg as usize],
                            ones: os[arg as usize],
                            umin: umins[arg as usize],
                            umax: umaxs[arg as usize],
                            smin: smins[arg as usize],
                            smax: smaxs[arg as usize],
                        };
                        // Preserve non-negativity across a loop backedge ONLY when the increment
                        // carries `Flags::NSW` (promising no signed wraparound) with positive step.
                        if cfg.dominates(b_u32, pred)
                            && view.op(arg as usize) == Op::Add
                            && view.flags(arg as usize).contains(Flags::NSW)
                        {
                            let mut ao = view.operands(arg as usize);
                            let a0 = ao.value().0;
                            let a1 = ao.value().0;
                            let step_c = if a0 == p_inst as u32 {
                                const_int_of(view, a1 as usize).map(|(c, cw)| sign_extend(c, cw))
                            } else if a1 == p_inst as u32 {
                                const_int_of(view, a0 as usize).map(|(c, cw)| sign_extend(c, cw))
                            } else {
                                None
                            };
                            if let Some(step) = step_c {
                                if step > 0 && acc.is_some_and(|a| a.smin >= 0) {
                                    let (_, smax_b) = signed_bounds(w);
                                    fv = ValueFacts {
                                        zeros: !width_mask(w),
                                        ones: 0,
                                        umin: acc.map_or(0, |a| a.umin),
                                        umax: width_mask(w),
                                        smin: acc.map_or(0, |a| a.smin),
                                        smax: smax_b,
                                    }
                                    .tighten(w);
                                }
                            }
                        }
                        acc = Some(match acc {
                            None => fv,
                            Some(cur) => cur.join(fv, w),
                        });
                    }
                }
                if all_valid {
                    if let Some(joined) = acc {
                        let (zs, os, umins, umaxs, smins, smaxs) = facts_soa.columns_mut();
                        if zs[p_inst] != joined.zeros
                            || os[p_inst] != joined.ones
                            || umins[p_inst] != joined.umin
                            || umaxs[p_inst] != joined.umax
                            || smins[p_inst] != joined.smin
                            || smaxs[p_inst] != joined.smax
                        {
                            zs[p_inst] = joined.zeros;
                            os[p_inst] = joined.ones;
                            umins[p_inst] = joined.umin;
                            umaxs[p_inst] = joined.umax;
                            smins[p_inst] = joined.smin;
                            smaxs[p_inst] = joined.smax;
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 2. Build Dominator-Scoped Colored Branch-Fact Layer + Relational/SCEV loop-trip bounds.
    let fact_cap = (n_blocks.saturating_mul(6)).min(fuel.max_total_enodes as usize).min(4096);
    let slots = guard_vec(slot_tag_history(view, alloc), alloc);
    let colored = LinearGuard::new(
        ColoredBranchLayer::build(view, cfg, &facts_soa, slots.as_slice(), fact_cap, alloc),
        move |layer| layer.drop_with_alloc(alloc),
    );
    let rel_facts = guard_vec(
        collect_relational_facts::<P>(view, cfg, &facts_soa, &colored, fact_cap, alloc),
        alloc,
    );
    let mut rel_fuel = (fuel.max_rewrites as usize).saturating_mul(16).max(256);

    // 3. Single RPO dominator-order Bounded Acyclic E-Graph rewrite + Colored BCE pass (strictly O(N)).
    let max_nodes = (n_insts.saturating_mul(fuel.max_enodes_per_inst as usize))
        .min(fuel.max_total_enodes as usize);
    let mut egraph = LinearGuard::new(
        BoundedAeGraph::new(max_nodes, alloc),
        move |eg| eg.drop_with_alloc(alloc),
    );
    let mut plans = guard_vec(
        with alloc = alloc { Vec::from_elem(RewritePlan::Keep, n_insts) },
        alloc,
    );
    // Branch fold decisions: `NONE_U32` = keep `Br`, `0` = fold to `then`, `1` = fold to `else`.
    let mut br_fold = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_blocks) },
        alloc,
    );

    let mut stats = EgraphBceStats { tagphi_promoted, ..EgraphBceStats::default() };
    let mut rewrites_left = fuel.max_rewrites - tagphi_promoted;
    let mut slot_fuel = (fuel.max_rewrites as usize).saturating_mul(16);
    let mut bumps = guard_vec(
        with alloc = alloc { Vec::from_elem(None::<(Value, i32)>, 0) },
        alloc,
    );
    let mut luts = [None; 8];
    let mut lut_count = 0;
    let mut slicecmp_count = 0;
    let lut_enabled = cpu && view.ops.contains(&Op::Switch.to_byte())
        && view.data_bytes.len() <= u32::MAX as usize - luts.len() * 256 * 16
        && view.data_relocs.len() <= u32::MAX as usize - luts.len() * 256
        && view.data_positions.len() <= u32::MAX as usize
        && view.datas.len().max(view.refs.len()) <= u32::MAX as usize - luts.len();
    let mut live_out = guard_vec(
        with alloc = alloc { Vec::from_elem(false, if lut_enabled { n_blocks } else { 0 }) },
        alloc,
    );
    if lut_enabled {
        for inst in 0..n_insts {
            view.each_value(inst, |v| {
                let source = block_of[v as usize] as usize;
                if source != block_of[inst] as usize {
                    live_out[source] = true;
                }
            });
        }
    }
    for &b_u32 in &cfg.rpo {
        let range = view.block(Block(b_u32));
        let loop_params = if cfg.preds(b_u32).iter().any(|&p| cfg.dominates(b_u32, p)) {
            view.params(Block(b_u32))
        } else {
            range.start..range.start
        };
        with alloc = alloc { bumps.resize(loop_params.len(), None); }
        bumps.as_mut_slice().fill(None);
        for inst in range.start..range.end {
            let op = view.op(inst);
            let ty = view.ty(Value(inst as u32));
            let is_scalar_int = ty.is_scalar() && ty.is_int();

            // Check if a rewrite is available within fuel budget.
            let mut chosen = RewritePlan::Keep;
            let mut used_color = false;
            if rewrites_left > 0 && is_scalar_int && !matches!(op, Op::Param | Op::Iconst | Op::IconstWide) {
                let width = ty.bits(view.head.ptr_bits);
                let wmask = width_mask(width);
                let mut o = view.operands(inst);

                // Resolve a constant either globally or strictly within `b_u32`'s branch color.
                let resolve_c = |v: u32, plans: &[RewritePlan]| -> (Option<(u128, u32)>, bool) {
                    if let Some(base) = resolve_const(view, v, plans) {
                        (Some(base), false)
                    } else if let Some(col_c) = colored.const_in_color::<P>(cfg, b_u32, v) {
                        (Some(col_c), true)
                    } else {
                        (None, false)
                    }
                };

                // Constant folding & tag-phi load promotion run before pattern rewrites.
                match op {
                    Op::Load if slot_fuel != 0 => {
                        if let Some(tag) = slot_tag_load(view, inst, slots.as_slice())
                            && let Some(value) = colored.slot_const_in_color::<P>(
                                cfg, b_u32, tag, width, &mut slot_fuel,
                            )
                        {
                            chosen = RewritePlan::ConstInt(value);
                            used_color = true;
                            stats.tagphi_promoted += 1;
                        }
                    }
                    Op::Add
                    | Op::Sub
                    | Op::Mul
                    | Op::Udiv
                    | Op::Sdiv
                    | Op::Urem
                    | Op::Srem
                    | Op::And
                    | Op::Or
                    | Op::Xor
                    | Op::Shl
                    | Op::Lshr
                    | Op::Ashr
                    | Op::Umin
                    | Op::Umax
                    | Op::Smin
                    | Op::Smax => {
                        let a = resolve_alias(o.value().0, &plans);
                        let b = resolve_alias(o.value().0, &plans);
                        let (ca_opt, ca_col) = resolve_c(a, &plans);
                        let (cb_opt, cb_col) = resolve_c(b, &plans);
                        if let (Some((va, _)), Some((vb, _))) = (ca_opt, cb_opt) {
                            if let Some(folded) = fold_binary_int(op, va, vb, width) {
                                chosen = RewritePlan::ConstInt(folded);
                                used_color = ca_col || cb_col;
                            }
                        }
                    }
                    Op::Neg => {
                        let a = resolve_alias(o.value().0, &plans);
                        let (ca_opt, ca_col) = resolve_c(a, &plans);
                        if let Some((va, _)) = ca_opt {
                            chosen = RewritePlan::ConstInt(va.wrapping_neg() & wmask);
                            used_color = ca_col;
                        }
                    }
                    Op::Not => {
                        let a = resolve_alias(o.value().0, &plans);
                        let (ca_opt, ca_col) = resolve_c(a, &plans);
                        if let Some((va, _)) = ca_opt {
                            chosen = RewritePlan::ConstInt((!va) & wmask);
                            used_color = ca_col;
                        }
                    }
                    Op::Zext | Op::Sext | Op::Trunc => {
                        let a = resolve_alias(o.value().0, &plans);
                        let (ca_opt, ca_col) = resolve_c(a, &plans);
                        if let Some((va, src_w)) = ca_opt {
                            let val = if op == Op::Sext {
                                (sign_extend(va, src_w) as u128) & wmask
                            } else {
                                va & wmask
                            };
                            chosen = RewritePlan::ConstInt(val);
                            used_color = ca_col;
                        } else if op == Op::Trunc
                            && matches!(view.op(a as usize), Op::Zext | Op::Sext)
                        {
                            let mut ao = view.operands(a as usize);
                            let inner = resolve_alias(ao.value().0, &plans);
                            if view.ty(Value(inner)) == ty {
                                chosen = RewritePlan::Alias(inner);
                            }
                        }
                    }
                    Op::Icmp => {
                        let cond = o.int_cond();
                        let a = resolve_alias(o.value().0, &plans);
                        let b = resolve_alias(o.value().0, &plans);
                        let a_ty = view.ty(Value(a));
                        if a_ty.is_scalar() && a_ty.is_int() {
                            let cmp_w = a_ty.bits(view.head.ptr_bits);
                            let (ca_opt, ca_col) = resolve_c(a, &plans);
                            let (cb_opt, cb_col) = resolve_c(b, &plans);
                            if let (Some((va, _)), Some((vb, _))) = (ca_opt, cb_opt) {
                                chosen = RewritePlan::ConstInt(u128::from(eval_icmp(
                                    cond, va, vb, cmp_w,
                                )));
                                used_color = ca_col || cb_col;
                            }
                        }
                    }
                    other_egraph_ops!() | Op::Select | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store
                     | Op::Asm | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
                     | Op::Return | Op::AsmBr => {}
                }

                // Unified Lean-4-verified rewrite table (30 rules from `BlazeSemantics.RewriteVerify.verifiedRules`).
                if chosen == RewritePlan::Keep {
                    let verified_env = EgraphVerifiedEnv::<P> {
                        view,
                        cfg,
                        colored: &colored,
                        rel_facts: rel_facts.as_slice(),
                        plans: &plans,
                        block: b_u32,
                        inst,
                        _plant: core::marker::PhantomData,
                    };
                    if let Some(hit) =
                        crate::stage_b::verified_rules::apply_verified_rules(view, inst, &verified_env)
                    {
                        chosen = match hit.action {
                            crate::stage_b::verified_rules::VerifiedRewriteAction::Alias(v) => {
                                RewritePlan::Alias(v)
                            }
                            crate::stage_b::verified_rules::VerifiedRewriteAction::ConstInt(c) => {
                                RewritePlan::ConstInt(c)
                            }
                            crate::stage_b::verified_rules::VerifiedRewriteAction::BinaryWithConst {
                                op,
                                lhs,
                                rhs_const,
                            } => RewritePlan::BinaryWithConst { op, lhs, rhs_const },
                            crate::stage_b::verified_rules::VerifiedRewriteAction::Binary {
                                op,
                                lhs,
                                rhs,
                            } => RewritePlan::Binary { op, lhs, rhs },
                        };
                        used_color |= hit.used_color;
                        stats.verified_rules_applied =
                            stats.verified_rules_applied.saturating_add(1);
                    }
                }

                // Remaining non-duplicate identities, known-bits masks, Icmp prover, and GVN.
                if chosen == RewritePlan::Keep {
                    let mut o = view.operands(inst);
                    match op {
                        Op::Add
                        | Op::Sub
                        | Op::Mul
                        | Op::Udiv
                        | Op::Sdiv
                        | Op::Urem
                        | Op::Srem
                        | Op::And
                        | Op::Or
                        | Op::Xor
                        | Op::Shl
                        | Op::Lshr
                        | Op::Ashr
                        | Op::Umin
                        | Op::Umax
                        | Op::Smin
                        | Op::Smax => {
                            let a = resolve_alias(o.value().0, &plans);
                            let b = resolve_alias(o.value().0, &plans);
                            let (ca_opt, ca_col) = resolve_c(a, &plans);
                            let (cb_opt, cb_col) = resolve_c(b, &plans);
                            let ca = ca_opt.map(|(c, _)| c);
                            let cb = cb_opt.map(|(c, _)| c);

                            let (lhs, rhs, rconst, rconst_col) =
                                if is_commutative(op) && ca.is_some() && cb.is_none() {
                                    (b, a, ca, ca_col)
                                } else {
                                    (a, b, cb, cb_col)
                                };

                            // Identities outside the 30-rule Lean table + known-bits mask elim.
                            match (op, rconst) {
                                (Op::Or | Op::Shl | Op::Lshr | Op::Ashr, Some(0)) => {
                                    chosen = RewritePlan::Alias(lhs);
                                    used_color = rconst_col;
                                }
                                (Op::Udiv, Some(1)) => {
                                    chosen = RewritePlan::Alias(lhs);
                                    used_color = rconst_col;
                                }
                                (Op::Urem, Some(1)) => {
                                    chosen = RewritePlan::ConstInt(0);
                                    used_color = rconst_col;
                                }
                                (Op::And, Some(c)) if c == wmask => {
                                    chosen = RewritePlan::Alias(lhs);
                                    used_color = rconst_col;
                                }
                                (Op::And, Some(m)) => {
                                    let (zs, os, umins, umaxs, smins, smaxs) = facts_soa.columns();
                                    if ((zs[lhs as usize] | m) & wmask) == wmask {
                                        chosen = RewritePlan::Alias(lhs);
                                        used_color = rconst_col;
                                    } else {
                                        let base_f = ValueFacts {
                                            zeros: zs[lhs as usize],
                                            ones: os[lhs as usize],
                                            umin: umins[lhs as usize],
                                            umax: umaxs[lhs as usize],
                                            smin: smins[lhs as usize],
                                            smax: smaxs[lhs as usize],
                                        };
                                        let (cf, c_used) = colored.facts_in_color::<P>(
                                            cfg, b_u32, lhs, base_f, width,
                                        );
                                        if c_used && ((cf.zeros | m) & wmask) == wmask {
                                            chosen = RewritePlan::Alias(lhs);
                                            used_color = true;
                                        }
                                    }
                                }
                                (Op::And, None)
                                | (Op::Or | Op::Shl | Op::Lshr | Op::Ashr, None | Some(1..))
                                | (Op::Udiv | Op::Urem, None | Some(0 | 2..))
                                | (other_egraph_ops!() | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Sdiv
                                    | Op::Srem | Op::Xor | Op::Not | Op::Umin | Op::Umax | Op::Smin | Op::Smax
                                    | Op::Icmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc | Op::SlotLive
                                    | Op::SlotDead | Op::Load | Op::Store | Op::Asm | Op::FrameAddress
                                    | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::AsmBr, _) => {}
                            }

                            // Min/max self-operand identities (not in the 30-rule Lean table).
                            if chosen == RewritePlan::Keep
                                && matches!(op, Op::Umin | Op::Umax | Op::Smin | Op::Smax)
                            {
                                let same_in_color = lhs != rhs
                                    && colored.vars_equal_in_color::<P>(cfg, b_u32, lhs, rhs);
                                if lhs == rhs || same_in_color {
                                    chosen = RewritePlan::Alias(lhs);
                                    if same_in_color {
                                        used_color = true;
                                    }
                                }
                            }

                            // Constant reassociations outside the 30-rule Lean table.
                            if chosen == RewritePlan::Keep {
                                if let Some(c2) = rconst {
                                    match op {
                                        Op::Sub => {
                                            if let Some((x, c1)) =
                                                match_binary_const(view, lhs, Op::Add, &plans)
                                            {
                                                let diff = c1.wrapping_sub(c2) & wmask;
                                                chosen = if diff == 0 {
                                                    RewritePlan::Alias(x)
                                                } else {
                                                    RewritePlan::BinaryWithConst {
                                                        op: Op::Add,
                                                        lhs: x,
                                                        rhs_const: diff,
                                                    }
                                                };
                                                used_color = rconst_col;
                                            }
                                        }
                                        Op::Mul => {
                                            if let Some((x, c1)) =
                                                match_binary_const(view, lhs, Op::Mul, &plans)
                                            {
                                                let prod = c1.wrapping_mul(c2) & wmask;
                                                chosen = if prod == 0 {
                                                    RewritePlan::ConstInt(0)
                                                } else if prod == 1 {
                                                    RewritePlan::Alias(x)
                                                } else if prod.is_power_of_two()
                                                    && prod.trailing_zeros() < width
                                                {
                                                    RewritePlan::BinaryWithConst {
                                                        op: Op::Shl,
                                                        lhs: x,
                                                        rhs_const: u128::from(
                                                            prod.trailing_zeros(),
                                                        ),
                                                    }
                                                } else {
                                                    RewritePlan::BinaryWithConst {
                                                        op: Op::Mul,
                                                        lhs: x,
                                                        rhs_const: prod,
                                                    }
                                                };
                                                used_color = rconst_col;
                                            }
                                        }
                                        Op::And => {
                                            if let Some((x, c1)) =
                                                match_binary_const(view, lhs, Op::And, &plans)
                                            {
                                                let m = (c1 & c2) & wmask;
                                                chosen = if m == 0 {
                                                    RewritePlan::ConstInt(0)
                                                } else if m == wmask {
                                                    RewritePlan::Alias(x)
                                                } else {
                                                    RewritePlan::BinaryWithConst {
                                                        op: Op::And,
                                                        lhs: x,
                                                        rhs_const: m,
                                                    }
                                                };
                                                used_color = rconst_col;
                                            }
                                        }
                                        Op::Or => {
                                            if let Some((x, c1)) =
                                                match_binary_const(view, lhs, Op::Or, &plans)
                                            {
                                                let m = (c1 | c2) & wmask;
                                                chosen = if m == wmask {
                                                    RewritePlan::ConstInt(wmask)
                                                } else {
                                                    RewritePlan::BinaryWithConst {
                                                        op: Op::Or,
                                                        lhs: x,
                                                        rhs_const: m,
                                                    }
                                                };
                                                used_color = rconst_col;
                                            }
                                        }
                                        Op::Xor => {
                                            if let Some((x, c1)) =
                                                match_binary_const(view, lhs, Op::Xor, &plans)
                                            {
                                                let m = (c1 ^ c2) & wmask;
                                                chosen = if m == 0 {
                                                    RewritePlan::Alias(x)
                                                } else {
                                                    RewritePlan::BinaryWithConst {
                                                        op: Op::Xor,
                                                        lhs: x,
                                                        rhs_const: m,
                                                    }
                                                };
                                                used_color = rconst_col;
                                            }
                                        }
                                        other_egraph_ops!() | Op::Add | Op::Neg | Op::Udiv | Op::Sdiv
                                         | Op::Urem | Op::Srem | Op::Not | Op::Shl | Op::Lshr | Op::Ashr
                                         | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp
                                         | Op::Select | Op::Zext | Op::Sext | Op::Trunc | Op::SlotLive
                                         | Op::SlotDead | Op::Load | Op::Store | Op::Asm | Op::FrameAddress
                                         | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return
                                         | Op::AsmBr => {}
                                    }
                                }
                            }

                            // Hashcons / GVN lookup in bounded AEGraph.
                            if chosen == RewritePlan::Keep && is_pure_egraph_op(op) {
                                if let Some(rep) = egraph.intern(
                                    op,
                                    ty,
                                    a,
                                    b,
                                    NONE_U32,
                                    inst as u32,
                                    cfg,
                                    &block_of,
                                    alloc,
                                ) {
                                    chosen = RewritePlan::Alias(rep);
                                }
                            }
                        }
                        Op::Icmp => {
                            let cond = o.int_cond();
                            let a = resolve_alias(o.value().0, &plans);
                            let b = resolve_alias(o.value().0, &plans);
                            let a_ty = view.ty(Value(a));
                            if a_ty.is_scalar() && a_ty.is_int() {
                                let cmp_w = a_ty.bits(view.head.ptr_bits);
                                if let Some((res, col_hit)) = prove_icmp_at::<P>(
                                    cfg,
                                    &facts_soa,
                                    &rel_facts,
                                    &colored,
                                    &mut rel_fuel,
                                    b_u32,
                                    inst,
                                    cond,
                                    a,
                                    b,
                                    cmp_w,
                                ) {
                                    chosen = RewritePlan::ConstInt(u128::from(res));
                                    used_color = col_hit;
                                }
                            }
                        }
                        other_egraph_ops!() | Op::Neg | Op::Not | Op::Select | Op::Zext | Op::Sext
                         | Op::Trunc | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Asm
                         | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
                         | Op::Return | Op::AsmBr => {}
                    }
                }

                // Declarative zero-TCB verified DataRules (`crates/blaze-emit/src/stage_b/rules.blzrules`).
                if chosen == RewritePlan::Keep {
                    let env = EgraphRuleEnv::<P> {
                        view,
                        cfg,
                        facts: &facts_soa,
                        colored: &colored,
                        plans: &plans,
                        block: b_u32,
                        _plant: core::marker::PhantomData,
                    };
                    if let Some(hit) = crate::stage_b::rule_data::match_first_rule(
                        &crate::stage_b::rule_data::SHIPPED_RULES,
                        view,
                        inst,
                        &env,
                    ) {
                        chosen = match hit.outcome {
                            crate::stage_b::rule_data::DataRuleMatch::Alias(v) => RewritePlan::Alias(v),
                            crate::stage_b::rule_data::DataRuleMatch::ConstInt(c) => RewritePlan::ConstInt(c),
                            crate::stage_b::rule_data::DataRuleMatch::BinaryWithConst { op, lhs, rhs_const } => {
                                RewritePlan::BinaryWithConst { op, lhs, rhs_const }
                            }
                            crate::stage_b::rule_data::DataRuleMatch::Emit(rhs) => RewritePlan::DataRule(rhs),
                        };
                        used_color |= hit.used_color;
                    }
                }
            }

            if rewrites_left > 0 && chosen == RewritePlan::Keep {
                let mut o = view.operands(inst);
                match op {
                    Op::PtrAdd if !loop_params.is_empty() => {
                        let ptr = o.value();
                        let step = o.value();
                        if loop_params.contains(&ptr.index())
                            && let Some((bits, width)) = const_int_of(view, step.index())
                            && let Ok(delta) = i32::try_from(sign_extend(bits, width))
                            && delta != 0
                        {
                            bumps[ptr.index() - loop_params.start] = Some((Value(inst as u32), delta));
                        }
                    }
                    Op::Load | Op::Store if !loop_params.is_empty() => {
                        if op == Op::Store {
                            o.value();
                        }
                        let ptr = o.value();
                        let offset = o.offset();
                        if loop_params.contains(&ptr.index())
                            && let Some((base, delta)) = bumps[ptr.index() - loop_params.start]
                            && let Some(offset) = offset.checked_sub(delta)
                        {
                            chosen = RewritePlan::RebasedMem { base, offset };
                        }
                    }
                    Op::Memcmp if cpu && slicecmp_count < 8 => {
                        let (a, b, len) = (o.value(), o.value(), o.value());
                        let constant_len = const_int_of(view, len.index()).map(|(c, _)| c);
                        if !constant_len.is_some_and(|c| c <= 16) && !slicecmp_tail(view, a, b, len) {
                            let width = view.ty(len).bits(view.head.ptr_bits);
                            let (zs, os, umins, umaxs, smins, smaxs) = facts_soa.columns();
                            let i = len.index();
                            let base = ValueFacts {
                                zeros: zs[i], ones: os[i], umin: umins[i], umax: umaxs[i],
                                smin: smins[i], smax: smaxs[i],
                            };
                            let nonzero = base.umin >= 1
                                || colored.facts_in_color::<P>(cfg, b_u32, len.0, base, width)
                                    .0.umin >= 1;
                            chosen = RewritePlan::SliceCmp { nonzero, constant_len };
                            slicecmp_count += 1;
                        }
                    }
                    Op::Switch if lut_enabled && lut_count < luts.len() => {
                        if let Some(lut) = dense_switch_lut(view, inst, live_out.as_slice()) {
                            luts[lut_count] = Some(lut);
                            chosen = RewritePlan::SwitchLut(lut_count as u8);
                            lut_count += 1;
                        }
                    }
                    other_egraph_ops!() | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
                     | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
                     | Op::Ashr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select
                     | Op::Zext | Op::Sext | Op::Trunc | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store
                     | Op::Asm | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
                     | Op::Return | Op::AsmBr => {}
                }
            }

            if chosen != RewritePlan::Keep {
                plans[inst] = chosen;
                rewrites_left = rewrites_left.saturating_sub(1);
                if !matches!(chosen, RewritePlan::RebasedMem { .. }) {
                    stats.egraph_rewrites_applied += 1;
                }
                if used_color {
                    stats.colored_branch_facts_used =
                        stats.colored_branch_facts_used.saturating_add(1);
                }
            }
        }

        // 4. Bounds-check elimination on block terminator `Op::Br`.
        let term = range.end - 1;
        if rewrites_left > 0 && view.op(term) == Op::Br {
            let mut o = view.operands(term);
            let cond_v = resolve_alias(o.value().0, &plans);
            let then_b = o.target().block.0;
            let else_b = o.target().block.0;

            let proven = match resolve_const(view, cond_v, &plans) {
                Some((cv, _)) => Some((cv != 0, false)),
                None => {
                    if let Some((cv, _)) = colored.const_in_color::<P>(cfg, b_u32, cond_v) {
                        Some((cv != 0, true))
                    } else if view.op(cond_v as usize) == Op::Icmp {
                        let mut co = view.operands(cond_v as usize);
                        let cond = co.int_cond();
                        let a = resolve_alias(co.value().0, &plans);
                        let b = resolve_alias(co.value().0, &plans);
                        let a_ty = view.ty(Value(a));
                        if a_ty.is_scalar() && a_ty.is_int() {
                            prove_icmp_at::<P>(
                                cfg,
                                &facts_soa,
                                &rel_facts,
                                &colored,
                                &mut rel_fuel,
                                b_u32,
                                term,
                                cond,
                                a,
                                b,
                                a_ty.bits(view.head.ptr_bits),
                            )
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
            };

            if let Some((dir, col_hit)) = proven {
                let live_idx = if dir { 0u32 } else { 1u32 };
                let dead_block = if dir { else_b } else { then_b };
                br_fold[b_u32 as usize] = live_idx;
                rewrites_left = rewrites_left.saturating_sub(1);
                if col_hit {
                    stats.colored_branch_facts_used =
                        stats.colored_branch_facts_used.saturating_add(1);
                }
                if is_trap_or_panic_block(view, dead_block) || then_b != else_b {
                    stats.bce_checks_eliminated = stats.bce_checks_eliminated.saturating_add(1);
                }
            }
        }
    }

    // 5. Recompute reachable blocks after BCE branch folding so dead trap blocks are pruned.
    let mut reachable = guard_vec(with alloc = alloc { Vec::from_elem(false, n_blocks) }, alloc);
    let mut work = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks) }, alloc);
    reachable[0] = true;
    with alloc = alloc {
        work.push(0u32);
    }
    while let Some(b) = work.pop() {
        let term = view.terminator(Block(b));
        let fold = br_fold[b as usize];
        if view.op(term) == Op::Br && fold != NONE_U32 {
            let mut o = view.operands(term);
            let _ = o.value();
            let t0 = o.target().block.0;
            let t1 = o.target().block.0;
            let chosen_target = if fold == 0 { t0 } else { t1 };
            if !reachable[chosen_target as usize] {
                reachable[chosen_target as usize] = true;
                with alloc = alloc {
                    work.push(chosen_target);
                }
            }
        } else {
            for &succ in cfg.succs(b) {
                if !reachable[succ as usize] {
                    reachable[succ as usize] = true;
                    with alloc = alloc {
                        work.push(succ);
                    }
                }
            }
        }
    }

    // 5b. Treewidth / Statewalk DP Exact DAG + Effect Extraction on reachable blocks.
    let mut used_outside_block =
        guard_vec(with alloc = alloc { Vec::from_elem(false, n_insts) }, alloc);
    for &b_u32 in &cfg.rpo {
        if !reachable[b_u32 as usize] {
            continue;
        }
        let range = view.block(Block(b_u32));
        for inst in range.start..range.end {
            view.each_value(inst, |old_v| {
                let rv = resolve_alias(old_v, &plans);
                if block_of[rv as usize] != b_u32 {
                    used_outside_block[rv as usize] = true;
                }
            });
        }
    }

    let mut dp_plans_raw = with alloc = alloc { Vec::<Option<BlockDpPlan>>::with_capacity(n_blocks) };
    for _ in 0..n_blocks {
        with alloc = alloc {
            dp_plans_raw.push(None);
        }
    }
    let mut dp_plans = LinearGuard::new(dp_plans_raw, move |mut v| {
        for slot in v.as_mut_slice() {
            if let Some(p) = blaze_own::take_option(slot) {
                p.drop_with_alloc(alloc);
            }
        }
        v.drop_with(alloc);
    });
    let mut any_dp_rewrite = false;
    for &b_u32 in &cfg.rpo {
        if !reachable[b_u32 as usize] {
            continue;
        }
        if let Some(dp_plan) = build_and_extract_block_dp(
            view,
            b_u32,
            plans.as_slice(),
            used_outside_block.as_slice(),
            &mut stats,
            alloc,
        ) {
            if let Some(old) = blaze_own::replace_linear(&mut dp_plans[b_u32 as usize], Some(dp_plan)) {
                old.drop_with_alloc(alloc);
            }
            any_dp_rewrite = true;
        }
    }

    if rewrites_left == fuel.max_rewrites - tagphi_promoted && !any_dp_rewrite {
        return Ok((promoted.map(|(func, _)| func), stats));
    }

    // 6. Rebuild verified Stage B `Func` in layout order over reachable blocks with fixups.
    let mut writer = FuncWriter::from_tables(view, alloc);
    let mut block_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_blocks) },
        alloc,
    );
    let mut val_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_insts) },
        alloc,
    );
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_insts / 4 + 8) }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks + 8) }, alloc);

    for &b_u32 in &cfg.rpo {
        let b = b_u32 as usize;
        if !reachable[b] {
            continue;
        }
        let new_b = writer.begin_block(view.block_kind(Block(b_u32)));
        block_map[b] = new_b.0;
        let continuation_kind = if view.block_kind(Block(b_u32)) == BlockKind::Cold {
            BlockKind::Cold
        } else {
            BlockKind::Normal
        };

        let range = view.block(Block(b_u32));
        let mut dp_emitted = [NONE_U32; MAX_BLOCK_CLASSES];

        for inst in range.start..range.end {
            // Handle folded `Br` -> unconditional `Jump`.
            if inst == range.end - 1 && view.op(inst) == Op::Br && br_fold[b] != NONE_U32 {
                let mut o = view.operands(inst);
                let _ = o.value();
                let t0 = o.target();
                let t1 = o.target();
                let chosen = if br_fold[b] == 0 { t0 } else { t1 };
                let target_old = chosen.block.0;
                let mut mapped_args = guard_vec(
                    with alloc = alloc { Vec::with_capacity(chosen.args.len()) },
                    alloc,
                );
                let mut arg_old_ids = guard_vec(
                    with alloc = alloc { Vec::with_capacity(chosen.args.len()) },
                    alloc,
                );
                for arg in chosen.args.iter() {
                    let ra = resolve_alias(arg.0, &plans);
                    with alloc = alloc {
                        mapped_args.push(Value(val_map[ra as usize]));
                        arg_old_ids.push(ra);
                    }
                }
                let mapped_blk = block_map[target_old as usize];
                let extra_at = writer.jump(
                    Block(mapped_blk),
                    mapped_args.as_slice(),
                    view.locs[inst],
                );
                if mapped_blk == NONE_U32 {
                    with alloc = alloc {
                        blk_fixups.push((FixupSite::Extra(extra_at), target_old));
                    }
                }
                for (k, &old_v) in arg_old_ids.as_slice().iter().enumerate() {
                    if val_map[old_v as usize] == NONE_U32 {
                        with alloc = alloc {
                            val_fixups.push((FixupSite::Extra(extra_at + 2 + k), old_v));
                        }
                    }
                }
                continue;
            }

            // If this instruction belongs to an extracted Treewidth DP component, emit lazily in
            // topological order (shared subexpressions emit once; unselected dead ops are skipped).
            if let Some(dp_plan) = dp_plans[b].as_ref() {
                let cid = dp_plan.inst_to_class[inst - dp_plan.block_start_inst];
                if cid != NONE_U16 && dp_plan.in_dp_component[cid as usize] {
                    if dp_plan.selected[cid as usize] {
                        let new_v = emit_dp_class(
                            dp_plan,
                            cid,
                            &mut dp_emitted,
                            &mut writer,
                            val_map.as_slice(),
                            plans.as_slice(),
                            &mut val_fixups,
                            alloc,
                        );
                        val_map[inst] = new_v;
                    }
                    continue;
                }
            }

            let ty = view.ty(Value(inst as u32));
            let loc = view.locs[inst];
            let map_value = |v: Value| Value(val_map[resolve_alias(v.0, &plans) as usize]);
            match plans[inst] {
                RewritePlan::Alias(target) => {
                    let rt = resolve_alias(target, &plans);
                    val_map[inst] = val_map[rt as usize];
                }
                RewritePlan::ConstInt(c) => {
                    let v = writer.iconst(ty, c, loc);
                    val_map[inst] = v.0;
                }
                RewritePlan::BinaryWithConst { op, lhs, rhs_const } => {
                    let rl = resolve_alias(lhs, &plans);
                    let c_val = writer.iconst(ty, rhs_const, loc);
                    let lhs_mapped = val_map[rl as usize];
                    let extra_pos = writer.func.extra.len();
                    let v = writer.binary(op, Flags::NONE, ty, Value(lhs_mapped), c_val, loc);
                    if lhs_mapped == NONE_U32 {
                        with alloc = alloc {
                            val_fixups.push((FixupSite::Extra(extra_pos), rl));
                        }
                    }
                    val_map[inst] = v.0;
                }
                RewritePlan::Binary { op, lhs, rhs } => {
                    let rl = resolve_alias(lhs, &plans);
                    let rr = resolve_alias(rhs, &plans);
                    let lhs_mapped = val_map[rl as usize];
                    let rhs_mapped = val_map[rr as usize];
                    let extra_pos = writer.func.extra.len();
                    let v = writer.binary(
                        op,
                        Flags::NONE,
                        ty,
                        Value(lhs_mapped),
                        Value(rhs_mapped),
                        loc,
                    );
                    if lhs_mapped == NONE_U32 {
                        with alloc = alloc {
                            val_fixups.push((FixupSite::Extra(extra_pos), rl));
                        }
                    }
                    if rhs_mapped == NONE_U32 {
                        with alloc = alloc {
                            val_fixups.push((FixupSite::Extra(extra_pos + 1), rr));
                        }
                    }
                    val_map[inst] = v.0;
                }
                RewritePlan::RebasedMem { base, offset } => {
                    let ptr = map_value(base);
                    let flags = view.flags(inst);
                    let attrs = view.attrs[inst];
                    let v = if view.op(inst) == Op::Load {
                        writer.load(ty, flags, ptr, offset, attrs, loc)
                    } else {
                        let value = map_value(view.operands(inst).value());
                        writer.store(flags, value, ptr, offset, attrs, loc)
                    };
                    val_map[inst] = v.0;
                    stats.bump_rewrites += 1;
                    stats.egraph_rewrites_applied += 1;
                }
                RewritePlan::SliceCmp { nonzero, constant_len } => {
                    let mut o = view.operands(inst);
                    let (a, b, len) = (o.value(), o.value(), o.value());
                    let value = lower_slicecmp_fast_guards(
                        &mut writer, map_value(a), map_value(b), map_value(len),
                        view.ty(len), constant_len, nonzero, continuation_kind, loc,
                    );
                    val_map[inst] = value.0;
                    stats.slicecmp_inlined += 1;
                }
                RewritePlan::SwitchLut(index) => {
                    lower_dense_switch_luts(
                        view, inst, luts[index as usize].expect("planned switch LUT"), &mut writer,
                        map_value, block_map.as_slice(), &mut blk_fixups, continuation_kind,
                    );
                    stats.switch_lut_emitted += 1;
                }
                RewritePlan::DataRule(rhs) => {
                    let mut push_fixup = |site: FixupSite, old_v: u32| {
                        with alloc = alloc {
                            val_fixups.push((site, old_v));
                        }
                    };
                    val_map[inst] = crate::stage_b::rule_data::emit_matched_rhs(
                        rhs,
                        ty,
                        loc,
                        &mut writer,
                        val_map.as_slice(),
                        |v| resolve_alias(v, &plans),
                        &mut push_fixup,
                    );
                }
                RewritePlan::Keep => {
                    let v = writer.copy_inst_remapped(
                        view,
                        inst,
                        None,
                        |old_v| {
                            let rv = resolve_alias(old_v, &plans);
                            val_map[rv as usize]
                        },
                        |old_b| block_map[old_b as usize],
                        |s| s,
                        |r| r,
                        |s| s,
                        |a| a,
                        |site, old_v| {
                            let rv = resolve_alias(old_v, &plans);
                            with alloc = alloc {
                                val_fixups.push((site, rv));
                            }
                        },
                        |site, old_b| {
                            with alloc = alloc {
                                blk_fixups.push((site, old_b));
                            }
                        },
                    );
                    val_map[inst] = v.0;
                }
            }
        }
    }

    for &(site, old_v) in val_fixups.as_slice() {
        let mapped = val_map[old_v as usize];
        if mapped == NONE_U32 {
            return Err(StageBOptError::Malformed {
                pass: "egraph_bce",
                detail: "unresolved forward value after rewrite",
            });
        }
        writer.patch(site, mapped);
    }
    for &(site, old_b) in blk_fixups.as_slice() {
        let mapped = block_map[old_b as usize];
        if mapped == NONE_U32 {
            return Err(StageBOptError::Malformed {
                pass: "egraph_bce",
                detail: "unresolved forward block after rewrite",
            });
        }
        writer.patch(site, mapped);
    }

    let func = writer.finish_verified("egraph_bce")?;
    Ok((Some(func), stats))
}
