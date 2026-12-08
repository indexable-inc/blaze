//! Strictly bounded linear-time Acyclic E-Graph algebraic simplifier + bit-exact known-bits,
//! integer interval, and SCEV loop-trip bounds-check elimination (`bce_hoist` / `bce_eliminated`).
//!
//! Compile-time complexity is strictly bounded to O(N) by deterministic per-instruction and
//! total e-node/rewrite fuel caps (`EgraphBceFuel`). All analysis tables are stored in
//! zero-stored-allocator `blaze_own::cap::Soa` / `blaze_own::cap::Vec` with `using alloc`.
#![blaze::sans_io]

use blaze_lir::cfg::CfgAnalysis;
use blaze_lir::{Block, Flags, Func, IntCond, Op, Ty, Value, View, verify_in};
use blaze_own::cap::{Soa, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

use super::{
    FixupSite, FuncWriter, NONE_U32, StageBOptError, const_int_of, eval_icmp, guard_vec,
    invert_icmp, sign_extend, swap_icmp, width_mask,
};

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

/// Telemetry counters returned by [`optimize_egraph_and_bce`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EgraphBceStats {
    pub egraph_rewrites_applied: u32,
    pub bce_checks_eliminated: u32,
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
}

/// Production policy: zero planted bugs.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct NoBcePlant;

impl EgraphBcePlantPolicy for NoBcePlant {
    #[cfg(test)]
    const PLANT_UNSOUND_BCE: bool = false;
}

/// Test-only planted-bug control: mis-proves `i <= len` as `i < len`.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct UnsoundBcePlant;

#[cfg(test)]
impl EgraphBcePlantPolicy for UnsoundBcePlant {
    const PLANT_UNSOUND_BCE: bool = true;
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

    fn as_const(self) -> Option<u128> {
        if self.umin == self.umax { Some(self.umin) } else { None }
    }
}

#[inline]
fn signed_bounds(width: u32) -> (i128, i128) {
    match width {
        0 => (0, 0),
        1..=127 => {
            let half = 1i128 << (width - 1);
            (-half, half - 1)
        }
        _ => (i128::MIN, i128::MAX),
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
                _ => (0, mask),
            };
            let (smin_b, smax_b) = signed_bounds(width);
            let (smin, smax) = match (a.smin.checked_add(b.smin), a.smax.checked_add(b.smax)) {
                (Some(lo), Some(hi)) if lo >= smin_b && hi <= smax_b => (lo, hi),
                _ => (smin_b, smax_b),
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
                _ => (smin_b, smax_b),
            };
            ValueFacts { zeros: !mask, ones: 0, umin, umax, smin, smax }.tighten(width)
        }
        Op::Mul => {
            let a = get(o.value());
            let b = get(o.value());
            let (umin, umax) = match a.umax.checked_mul(b.umax) {
                Some(hi) if hi <= mask => (a.umin * b.umin, hi),
                _ => (0, mask),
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
                _ => a.join(b, width),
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
        _ => ValueFacts::top(width),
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
        match (fc, q_cond) {
            (IntCond::Ule, IntCond::Ult) | (IntCond::Sle, IntCond::Slt) => return Some(true),
            (IntCond::Ule, IntCond::Uge) | (IntCond::Sle, IntCond::Sge) => return Some(false),
            _ => {}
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
        _ => None,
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

/// Collects dominating relational facts from conditional branches, `Op::Assume`, and
/// countable SCEV induction-variable loops (`iv = 0..limit`, `iv += step`), bounded by `fact_cap`.
fn collect_relational_facts(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    facts_table: &Soa<(u128, u128, u128, u128, i128, i128)>,
    fact_cap: usize,
    alloc: Alloc<'_>,
) -> Vec<RelFact> {
    let mut out = with alloc = alloc { Vec::new() };
    let n_blocks = view.blocks();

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
                        },
                        fact_cap,
                        alloc,
                    );
                }
            }
        }

        // 2. Harvest single-predecessor branch target edge refinements.
        let term = range.end - 1;
        if view.op(term) == Op::Br {
            let mut o = view.operands(term);
            let cond_v = o.value();
            let then_b = o.target().block.0;
            let else_b = o.target().block.0;
            if then_b != else_b && view.op(cond_v.index()) == Op::Icmp {
                let mut co = view.operands(cond_v.index());
                let c = co.int_cond();
                let lhs = co.value().0;
                let rhs = co.value().0;
                if (then_b as usize) < n_blocks && cfg.preds(then_b).len() == 1 {
                    push_rel_fact(
                        &mut out,
                        RelFact {
                            dom_block: then_b,
                            after_inst: None,
                            cond: c,
                            lhs,
                            rhs,
                        },
                        fact_cap,
                        alloc,
                    );
                }
                if (else_b as usize) < n_blocks && cfg.preds(else_b).len() == 1 {
                    push_rel_fact(
                        &mut out,
                        RelFact {
                            dom_block: else_b,
                            after_inst: None,
                            cond: invert_icmp(c),
                            lhs,
                            rhs,
                        },
                        fact_cap,
                        alloc,
                    );
                }
            }
        }
    }

    // 3. Harvest SCEV loop-trip induction variable bounds (`iv in 0..limit`) and transitive
    //    `limit <= len => iv < len` (`bce_hoist`).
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
                },
                fact_cap,
                alloc,
            );
        }

        // Transitive BCE hoist: if any dominating fact at `h` (strictly before `h_term`) says
        // `rhs <= len` (or `rhs < len`), then inside `body_b`, `lhs < len` holds unconditionally!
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
            let transitive_len = if f.lhs == rhs
                && matches!(f.cond, IntCond::Ule | IntCond::Ult | IntCond::Eq)
                && eff_cond == IntCond::Ult
            {
                Some((IntCond::Ult, f.rhs))
            } else if f.rhs == rhs
                && matches!(f.cond, IntCond::Uge | IntCond::Ugt | IntCond::Eq)
                && eff_cond == IntCond::Ult
            {
                Some((IntCond::Ult, f.lhs))
            } else if f.lhs == rhs
                && matches!(f.cond, IntCond::Sle | IntCond::Slt | IntCond::Eq)
                && eff_cond == IntCond::Slt
            {
                Some((IntCond::Slt, f.rhs))
            } else {
                None
            };
            if let Some((tc, len_v)) = transitive_len {
                push_rel_fact(
                    &mut out,
                    RelFact {
                        dom_block: body_b,
                        after_inst: None,
                        cond: tc,
                        lhs,
                        rhs: len_v,
                    },
                    fact_cap,
                    alloc,
                );
            }
        }
    }

    out
}

/// Queries whether `cond(lhs, rhs)` at `(at_block, at_inst)` is provably constant `true`/`false`
/// from known-bits, intervals, or dominating relational/SCEV facts (charged to `rel_fuel`).
#[expect(
    clippy::too_many_arguments,
    reason = "bounded relational + known-bits proof query"
)]
fn prove_icmp_at<P: EgraphBcePlantPolicy>(
    cfg: &CfgAnalysis<Alloc<'_>>,
    facts_table: &Soa<(u128, u128, u128, u128, i128, i128)>,
    rel_facts: &[RelFact],
    rel_fuel: &mut usize,
    at_block: u32,
    at_inst: usize,
    cond: IntCond,
    lhs: u32,
    rhs: u32,
) -> Option<bool> {
    if lhs == rhs {
        return Some(matches!(
            cond,
            IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge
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
        return Some(res);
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
                return Some(res);
            }
        }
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
        _ => return None,
    };
    Some(res & m)
}

/// Resolves an operand through existing `Alias` chains in `plans`.
fn resolve_alias(mut v: u32, plans: &[RewritePlan]) -> u32 {
    for _ in 0..8 {
        match plans[v as usize] {
            RewritePlan::Alias(next) if next != v => v = next,
            _ => break,
        }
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

/// Runs the bounded Acyclic E-Graph algebraic simplifier + bit-exact known-bits/interval/SCEV
/// bounds-check elimination pass (production policy: zero planted bugs).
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
    verify_in(view, alloc).map_err(|error| StageBOptError::Verify {
        pass: "egraph_bce_entry",
        error,
    })?;

    let n_insts = view.len();
    let n_blocks = view.blocks();
    if n_insts == 0 || n_blocks == 0 {
        return Ok(EgraphBceOutput {
            func: view.to_func_in(alloc),
            stats: EgraphBceStats::default(),
            changed: false,
        });
    }

    let cfg = CfgAnalysis::build(&view, alloc);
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
                        _ => {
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

    // 2. Collect bounded dominating relational & SCEV loop-trip bounds facts.
    let fact_cap = (n_blocks.saturating_mul(4)).min(fuel.max_total_enodes as usize).min(4096);
    let rel_facts = guard_vec(
        collect_relational_facts(view, &cfg, &facts_soa, fact_cap, alloc),
        alloc,
    );
    let mut rel_fuel = (fuel.max_rewrites as usize).saturating_mul(16).max(256);

    // 3. Single RPO dominator-order Bounded Acyclic E-Graph rewrite + BCE pass (strictly O(N)).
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

    let mut stats = EgraphBceStats::default();
    let mut rewrites_left = fuel.max_rewrites;
    let mut any_br_fold = false;

    for &b_u32 in &cfg.rpo {
        let range = view.block(Block(b_u32));
        for inst in range.start..range.end {
            let op = view.op(inst);
            let ty = view.ty(Value(inst as u32));
            let is_scalar_int = ty.is_scalar() && ty.is_int();

            // Check if a rewrite is available within fuel budget.
            let mut chosen = RewritePlan::Keep;
            if rewrites_left > 0 && is_scalar_int && !matches!(op, Op::Param | Op::Iconst | Op::IconstWide) {
                let width = ty.bits(view.head.ptr_bits);
                let wmask = width_mask(width);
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
                        let ca = resolve_const(view, a, &plans).map(|(c, _)| c);
                        let cb = resolve_const(view, b, &plans).map(|(c, _)| c);

                        if let (Some(va), Some(vb)) = (ca, cb) {
                            if let Some(folded) = fold_binary_int(op, va, vb, width) {
                                chosen = RewritePlan::ConstInt(folded);
                            }
                        } else {
                            // Canonicalize commutative constant to RHS for clean pattern rules.
                            let (lhs, rhs, rconst) = if is_commutative(op) && ca.is_some() && cb.is_none() {
                                (b, a, ca)
                            } else {
                                (a, b, cb)
                            };

                            // Identities & strength reductions.
                            match (op, rconst) {
                                (Op::Add | Op::Sub | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr, Some(0)) => {
                                    chosen = RewritePlan::Alias(lhs);
                                }
                                (Op::Mul | Op::Udiv, Some(1)) => {
                                    chosen = RewritePlan::Alias(lhs);
                                }
                                (Op::Mul | Op::And, Some(0)) => {
                                    chosen = RewritePlan::ConstInt(0);
                                }
                                (Op::Urem, Some(1)) => {
                                    chosen = RewritePlan::ConstInt(0);
                                }
                                (Op::And, Some(c)) if c == wmask => {
                                    chosen = RewritePlan::Alias(lhs);
                                }
                                (Op::Or, Some(c)) if c == wmask => {
                                    chosen = RewritePlan::ConstInt(wmask);
                                }
                                // Strength reduction: `x * 2^k -> x << k`.
                                (Op::Mul, Some(c)) if c > 1 && c.is_power_of_two() => {
                                    let k = c.trailing_zeros();
                                    if k < width {
                                        chosen = RewritePlan::BinaryWithConst {
                                            op: Op::Shl,
                                            lhs,
                                            rhs_const: u128::from(k),
                                        };
                                    }
                                }
                                // Strength reduction: `udiv(x, 2^k) -> lshr(x, k)`.
                                (Op::Udiv, Some(c)) if c > 1 && c.is_power_of_two() => {
                                    let k = c.trailing_zeros();
                                    if k < width {
                                        chosen = RewritePlan::BinaryWithConst {
                                            op: Op::Lshr,
                                            lhs,
                                            rhs_const: u128::from(k),
                                        };
                                    }
                                }
                                // Strength reduction: `urem(x, 2^k) -> and(x, 2^k - 1)`.
                                (Op::Urem, Some(c)) if c > 1 && c.is_power_of_two() => {
                                    chosen = RewritePlan::BinaryWithConst {
                                        op: Op::And,
                                        lhs,
                                        rhs_const: c - 1,
                                    };
                                }
                                // Known-bits redundant mask elimination: `x & m -> x` when every
                                // cleared bit of `m` is already provably 0 in `x`.
                                (Op::And, Some(m)) => {
                                    let (zs, _, _, _, _, _) = facts_soa.columns();
                                    if ((zs[lhs as usize] | m) & wmask) == wmask {
                                        chosen = RewritePlan::Alias(lhs);
                                    }
                                }
                                _ => {}
                            }

                            // Self-operand identities.
                            if chosen == RewritePlan::Keep && lhs == rhs {
                                chosen = match op {
                                    Op::Sub | Op::Xor => RewritePlan::ConstInt(0),
                                    Op::And | Op::Or | Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                                        RewritePlan::Alias(lhs)
                                    }
                                    _ => RewritePlan::Keep,
                                };
                            }

                            // Associative constant reassociation & shift merging.
                            if chosen == RewritePlan::Keep {
                                if let Some(c2) = rconst {
                                    match op {
                                        Op::Add => {
                                            if let Some((x, c1)) = match_binary_const(view, lhs, Op::Add, &plans) {
                                                let sum = c1.wrapping_add(c2) & wmask;
                                                chosen = if sum == 0 {
                                                    RewritePlan::Alias(x)
                                                } else {
                                                    RewritePlan::BinaryWithConst { op: Op::Add, lhs: x, rhs_const: sum }
                                                };
                                            }
                                        }
                                        Op::Sub => {
                                            if let Some((x, c1)) = match_binary_const(view, lhs, Op::Sub, &plans) {
                                                let sum = c1.wrapping_add(c2) & wmask;
                                                chosen = if sum == 0 {
                                                    RewritePlan::Alias(x)
                                                } else {
                                                    RewritePlan::BinaryWithConst { op: Op::Sub, lhs: x, rhs_const: sum }
                                                };
                                            } else if let Some((x, c1)) = match_binary_const(view, lhs, Op::Add, &plans) {
                                                let diff = c1.wrapping_sub(c2) & wmask;
                                                chosen = if diff == 0 {
                                                    RewritePlan::Alias(x)
                                                } else {
                                                    RewritePlan::BinaryWithConst { op: Op::Add, lhs: x, rhs_const: diff }
                                                };
                                            }
                                        }
                                        Op::Mul => {
                                            if let Some((x, c1)) = match_binary_const(view, lhs, Op::Mul, &plans) {
                                                let prod = c1.wrapping_mul(c2) & wmask;
                                                chosen = if prod == 0 {
                                                    RewritePlan::ConstInt(0)
                                                } else if prod == 1 {
                                                    RewritePlan::Alias(x)
                                                } else if prod.is_power_of_two() && prod.trailing_zeros() < width {
                                                    RewritePlan::BinaryWithConst {
                                                        op: Op::Shl,
                                                        lhs: x,
                                                        rhs_const: u128::from(prod.trailing_zeros()),
                                                    }
                                                } else {
                                                    RewritePlan::BinaryWithConst { op: Op::Mul, lhs: x, rhs_const: prod }
                                                };
                                            }
                                        }
                                        Op::And => {
                                            if let Some((x, c1)) = match_binary_const(view, lhs, Op::And, &plans) {
                                                let m = (c1 & c2) & wmask;
                                                chosen = if m == 0 {
                                                    RewritePlan::ConstInt(0)
                                                } else if m == wmask {
                                                    RewritePlan::Alias(x)
                                                } else {
                                                    RewritePlan::BinaryWithConst { op: Op::And, lhs: x, rhs_const: m }
                                                };
                                            }
                                        }
                                        Op::Or => {
                                            if let Some((x, c1)) = match_binary_const(view, lhs, Op::Or, &plans) {
                                                let m = (c1 | c2) & wmask;
                                                chosen = if m == wmask {
                                                    RewritePlan::ConstInt(wmask)
                                                } else {
                                                    RewritePlan::BinaryWithConst { op: Op::Or, lhs: x, rhs_const: m }
                                                };
                                            }
                                        }
                                        Op::Xor => {
                                            if let Some((x, c1)) = match_binary_const(view, lhs, Op::Xor, &plans) {
                                                let m = (c1 ^ c2) & wmask;
                                                chosen = if m == 0 {
                                                    RewritePlan::Alias(x)
                                                } else {
                                                    RewritePlan::BinaryWithConst { op: Op::Xor, lhs: x, rhs_const: m }
                                                };
                                            }
                                        }
                                        Op::Shl | Op::Lshr => {
                                            if let Some((x, c1)) = match_binary_const(view, lhs, op, &plans) {
                                                if c1 < u128::from(width)
                                                    && c2 < u128::from(width)
                                                    && c1 + c2 < u128::from(width)
                                                {
                                                    chosen = RewritePlan::BinaryWithConst {
                                                        op,
                                                        lhs: x,
                                                        rhs_const: c1 + c2,
                                                    };
                                                }
                                            }
                                        }
                                        _ => {}
                                    }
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
                                &cfg,
                                &block_of,
                                alloc,
                            ) {
                                chosen = RewritePlan::Alias(rep);
                            }
                        }
                    }
                    Op::Neg => {
                        let a = resolve_alias(o.value().0, &plans);
                        if let Some((va, _)) = resolve_const(view, a, &plans) {
                            chosen = RewritePlan::ConstInt(va.wrapping_neg() & wmask);
                        }
                    }
                    Op::Not => {
                        let a = resolve_alias(o.value().0, &plans);
                        if let Some((va, _)) = resolve_const(view, a, &plans) {
                            chosen = RewritePlan::ConstInt((!va) & wmask);
                        }
                    }
                    Op::Zext | Op::Sext | Op::Trunc => {
                        let a = resolve_alias(o.value().0, &plans);
                        if let Some((va, src_w)) = resolve_const(view, a, &plans) {
                            let val = match op {
                                Op::Zext | Op::Trunc => va & wmask,
                                _ => (sign_extend(va, src_w) as u128) & wmask,
                            };
                            chosen = RewritePlan::ConstInt(val);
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
                    Op::Select => {
                        let c = resolve_alias(o.value().0, &plans);
                        let a = resolve_alias(o.value().0, &plans);
                        let b = resolve_alias(o.value().0, &plans);
                        if a == b {
                            chosen = RewritePlan::Alias(a);
                        } else if let Some((cv, _)) = resolve_const(view, c, &plans) {
                            chosen = RewritePlan::Alias(if cv != 0 { a } else { b });
                        }
                    }
                    Op::Icmp => {
                        let cond = o.int_cond();
                        let a = resolve_alias(o.value().0, &plans);
                        let b = resolve_alias(o.value().0, &plans);
                        let a_ty = view.ty(Value(a));
                        if a_ty.is_scalar() && a_ty.is_int() {
                            let cmp_w = a_ty.bits(view.head.ptr_bits);
                            if let (Some((va, _)), Some((vb, _))) =
                                (resolve_const(view, a, &plans), resolve_const(view, b, &plans))
                            {
                                chosen = RewritePlan::ConstInt(u128::from(eval_icmp(
                                    cond, va, vb, cmp_w,
                                )));
                            } else if let Some(res) = prove_icmp_at::<P>(
                                &cfg,
                                &facts_soa,
                                &rel_facts,
                                &mut rel_fuel,
                                b_u32,
                                inst,
                                cond,
                                a,
                                b,
                            ) {
                                chosen = RewritePlan::ConstInt(u128::from(res));
                            }
                        }
                    }
                    _ => {}
                }
            }

            if chosen != RewritePlan::Keep {
                plans[inst] = chosen;
                rewrites_left = rewrites_left.saturating_sub(1);
                stats.egraph_rewrites_applied = stats.egraph_rewrites_applied.saturating_add(1);
            }
        }

        // 4. Bounds-check elimination on block terminator `Op::Br`.
        let term = range.end - 1;
        if rewrites_left > 0 && view.op(term) == Op::Br {
            let mut o = view.operands(term);
            let cond_v = resolve_alias(o.value().0, &plans);
            let then_b = o.target().block.0;
            let else_b = o.target().block.0;

            let proven_bool = match resolve_const(view, cond_v, &plans) {
                Some((cv, _)) => Some(cv != 0),
                None if view.op(cond_v as usize) == Op::Icmp => {
                    let mut co = view.operands(cond_v as usize);
                    let cond = co.int_cond();
                    let a = resolve_alias(co.value().0, &plans);
                    let b = resolve_alias(co.value().0, &plans);
                    if view.ty(Value(a)).is_scalar() && view.ty(Value(a)).is_int() {
                        prove_icmp_at::<P>(
                            &cfg,
                            &facts_soa,
                            &rel_facts,
                            &mut rel_fuel,
                            b_u32,
                            term,
                            cond,
                            a,
                            b,
                        )
                    } else {
                        None
                    }
                }
                None => None,
            };

            if let Some(dir) = proven_bool {
                let live_idx = if dir { 0u32 } else { 1u32 };
                let dead_block = if dir { else_b } else { then_b };
                br_fold[b_u32 as usize] = live_idx;
                rewrites_left = rewrites_left.saturating_sub(1);
                any_br_fold = true;
                if is_trap_or_panic_block(view, dead_block) || then_b != else_b {
                    stats.bce_checks_eliminated = stats.bce_checks_eliminated.saturating_add(1);
                }
            }
        }
    }

    if stats.egraph_rewrites_applied == 0 && stats.bce_checks_eliminated == 0 && !any_br_fold {
        return Ok(EgraphBceOutput { func: view.to_func_in(alloc), stats, changed: false });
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
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::new() }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::new() }, alloc);

    for &b_u32 in &cfg.rpo {
        let b = b_u32 as usize;
        if !reachable[b] {
            continue;
        }
        let new_b = writer.begin_block(view.block_kind(Block(b_u32)));
        block_map[b] = new_b.0;

        let range = view.block(Block(b_u32));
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

            let ty = view.ty(Value(inst as u32));
            let loc = view.locs[inst];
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
    Ok(EgraphBceOutput { func, stats, changed: true })
}
