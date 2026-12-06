//! Chordal-SSA Register Pressure Planner & Opportunistic Inline Site Scoring (`reg_budget`).
//!
//! Computes exact SSA liveness and chordal-graph register pressure in `O(N log B + E)` time
//! (Hack 2006 / Braun-Hack), hardware instruction latency estimates, and PGO + loop-depth +
//! register-headroom guided opportunistic JIT inline site budgets.
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic, explicit allocator only.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::dce::{Item, NONE, each, filled};
use crate::{Block, Op, Ty, View, cfg::CfgAnalysis};

/// One PGO + loop + register-pressure guided opportunistic JIT inline decision.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OpportunisticInlineSite {
    /// Instruction index of the `Call` or `CallIndirect`.
    pub call_inst: u32,
    /// Loop nesting depth at the call site (`0` = outside loops).
    pub loop_depth: u32,
    /// Combined dynamic PGO weight × loop-depth amplification score.
    pub hotness_score: u64,
    /// Callee instruction budget allowed at this site (throttled when register pressure is near spill).
    pub allowed_callee_insts: u32,
    /// `true` when `call_inst` is a `CallIndirect` inside a hot loop eligible for speculative devirt.
    pub speculative_devirt: bool,
}

/// Target register file budget for [`plan_ssa_regalloc`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegBudget {
    pub gprs: u16,
    pub fprs: u16,
    /// Whether the target ISA has native single-rounding hardware FMA (`fmadd` on AArch64, FMA3 on x86-64).
    pub hardware_fma: bool,
}

impl RegBudget {
    /// Apple Silicon / AArch64 AAPCS64 allocatable registers (excluding SP/FP/LR/X16/X17/X18).
    pub const AARCH64: Self = Self { gprs: 18, fprs: 24, hardware_fma: true };
    /// x86-64 SysV allocatable registers (excluding RSP/RBP).
    pub const X86_64: Self = Self { gprs: 13, fprs: 16, hardware_fma: true };
}

/// Chordal-SSA register pressure & spill estimate for a function.
///
/// Because LIR is in strict SSA form with block parameters, its interference graph is chordal:
/// the minimum number of physical registers needed with zero spills equals the peak simultaneous
/// liveness across all program points (Hack 2006 / Braun-Hack).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct SsaRegPlan {
    pub peak_gprs: u16,
    pub peak_fprs: u16,
    pub estimated_gpr_spills: u16,
    pub estimated_fpr_spills: u16,
    /// Estimated total instruction cycle latency under an out-of-order 4-wide core model.
    pub estimated_cycles: u32,
}

#[inline]
fn u32_ix(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn usize_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn get_u32(s: &[u32], i: usize) -> Option<u32> {
    s.get(i).copied()
}

#[inline]
fn get_u16(s: &[u16], i: usize) -> Option<u16> {
    s.get(i).copied()
}

#[inline]
fn set_at<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
}

/// Estimates instruction execution latency (cycles) for cost-guided extraction & scheduling.
#[inline]
pub const fn op_latency_cycles(op: Op) -> u32 {
    match op {
        Op::Param
        | Op::Iconst
        | Op::IconstWide
        | Op::Fconst
        | Op::FconstWide
        | Op::Null
        | Op::Uninit => 0,
        Op::Add
        | Op::Sub
        | Op::Neg
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Not
        | Op::Shl
        | Op::Lshr
        | Op::Ashr
        | Op::Rotl
        | Op::Rotr
        | Op::Icmp => 1,
        // `Select` needs flags + `csel` on AArch64, so `Select(And/Or(c1, c2), a, b)` (cost 3)
        // is strictly cheaper than nested `Select(c1, Select(c2, a, b), b)` (cost 4).
        Op::Select => 2,
        Op::Mul | Op::Umulhi | Op::Smulhi => 3,
        Op::Fneg | Op::Fabs | Op::Fcopysign | Op::Fcmp => 1,
        Op::Fadd
        | Op::Fsub
        | Op::Fmul
        | Op::Fma
        | Op::Fmuladd
        | Op::Floor
        | Op::Ceil
        | Op::Ftrunc
        | Op::Nearest
        | Op::Fround
        | Op::FminNum
        | Op::FmaxNum
        | Op::Fminimum
        | Op::Fmaximum => 3,
        Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::Fdiv | Op::Sqrt => 12,
        Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect => 10,
        _ => 2,
    }
}

/// Computes exact SSA liveness and chordal-graph register pressure across `view` in `O(N log B + E)`
/// time using a reverse-block monotone interval stack for transitive back-edge extension.
pub fn plan_ssa_regalloc<A: Allocator + Copy>(
    view: View<'_>,
    budget: RegBudget,
    alloc: A,
) -> SsaRegPlan {
    let len = view.len();
    let blocks = view.blocks();
    if len == 0 || blocks == 0 {
        return SsaRegPlan::default();
    }

    // Pass 1 (`O(N + E)`): compute direct `last_use[v]`, accumulate instruction latency, and
    // record the maximum backward-edge latch instruction targeting each block header `tb`.
    let mut last_use: Vec<usize, A> = Vec::with_capacity_in(len, alloc);
    for i in 0..len {
        last_use.push(i);
    }
    let mut max_latch = filled(blocks, NONE, &alloc);

    let mut total_cycles = 0u32;
    for b in 0..blocks {
        let range = view.block(Block(usize_u32(b)));
        for inst in range.start..range.end {
            total_cycles = total_cycles.saturating_add(op_latency_cycles(view.op(inst)));
            each(&view, inst, |item| match item {
                Item::Value(v) => {
                    let vi = u32_ix(v);
                    if let Some(lu) = last_use.get_mut(vi)
                        && inst > *lu
                    {
                        *lu = inst;
                    }
                }
                Item::Edge(edge) => {
                    if let Some((start, count)) = edge.args {
                        for k in 0..count {
                            if let Some(v) = get_u32(view.extra, start.saturating_add(k)) {
                                let vi = u32_ix(v);
                                if let Some(lu) = last_use.get_mut(vi)
                                    && inst > *lu
                                {
                                    *lu = inst;
                                }
                            }
                        }
                    }
                    let tb = u32_ix(edge.block);
                    if tb < blocks {
                        let target_start = view.block(Block(edge.block)).start;
                        if target_start <= inst {
                            let inst_u32 = usize_u32(inst);
                            if let Some(slot) = max_latch.get_mut(tb)
                                && (*slot == NONE || inst_u32 > *slot)
                            {
                                *slot = inst_u32;
                            }
                        }
                    }
                }
            });
        }
    }

    // Pass 2 (`O(N log B)`): sweep blocks from `blocks - 1` down to `0`, maintaining a monotone
    // stack of disjoint merged back-edge intervals `(header_start, latch_end)` in strictly
    // descending `header_start` order (`s_0 > s_1 > ...` and `e_{i+1} < s_i`).
    // Every value `v` in block `b` satisfies `v < block_start[tb]` iff `tb > b`, so binary
    // searching the active stack applies the exact transitive back-edge extension in `O(log B)`.
    let mut stack: Vec<(usize, usize), A> = Vec::new_in(alloc);
    for b in (0..blocks).rev() {
        if let Some(tb) = b.checked_add(1)
            && tb < blocks
        {
            let ml = get_u32(&max_latch, tb).unwrap_or(NONE);
            if ml != NONE {
                let h = view.block(Block(usize_u32(tb))).start;
                let mut l = u32_ix(ml);
                while let Some(&(s, e)) = stack.last() {
                    if s <= l {
                        if e > l {
                            l = e;
                        }
                        stack.pop();
                    } else {
                        break;
                    }
                }
                stack.push((h, l));
            }
        }
        if !stack.is_empty() {
            let range = view.block(Block(usize_u32(b)));
            for v in range.start..range.end {
                let Some(lu) = last_use.get(v).copied() else {
                    continue;
                };
                let idx = stack.partition_point(|&(s, _)| s > lu);
                if let Some(&(_s, e)) = stack.get(idx)
                    && e > lu
                {
                    set_at(&mut last_use, v, e);
                }
            }
        }
    }

    // Pass 3 (`O(N)`): sweep-line over `[def, last_use]` intervals for peak GPR and FPR pressure.
    let mut gpr_delta = filled(len.saturating_add(1), 0i32, &alloc);
    let mut fpr_delta = filled(len.saturating_add(1), 0i32, &alloc);
    for inst in 0..len {
        let Some(ty_bits) = get_u16(view.tys, inst) else {
            continue;
        };
        let ty = Ty(ty_bits);
        let Some(lu) = last_use.get(inst).copied() else {
            continue;
        };
        if ty == Ty::NONE || lu <= inst {
            continue;
        }
        if ty.is_float() {
            if let Some(d) = fpr_delta.get_mut(inst) {
                *d = d.saturating_add(1);
            }
            if let Some(d) = fpr_delta.get_mut(lu) {
                *d = d.saturating_sub(1);
            }
        } else {
            if let Some(d) = gpr_delta.get_mut(inst) {
                *d = d.saturating_add(1);
            }
            if let Some(d) = gpr_delta.get_mut(lu) {
                *d = d.saturating_sub(1);
            }
        }
    }

    let (mut cur_gpr, mut cur_fpr) = (0i32, 0i32);
    let (mut peak_gpr, mut peak_fpr) = (0u16, 0u16);
    for i in 0..len {
        cur_gpr = cur_gpr.saturating_add(gpr_delta.get(i).copied().unwrap_or(0));
        cur_fpr = cur_fpr.saturating_add(fpr_delta.get(i).copied().unwrap_or(0));
        if cur_gpr > i32::from(peak_gpr) {
            peak_gpr = u16::try_from(cur_gpr).unwrap_or(u16::MAX);
        }
        if cur_fpr > i32::from(peak_fpr) {
            peak_fpr = u16::try_from(cur_fpr).unwrap_or(u16::MAX);
        }
    }

    SsaRegPlan {
        peak_gprs: peak_gpr,
        peak_fprs: peak_fpr,
        estimated_gpr_spills: peak_gpr.saturating_sub(budget.gprs),
        estimated_fpr_spills: peak_fpr.saturating_sub(budget.fprs),
        estimated_cycles: total_cycles,
    }
}

/// Scores every call site in `view` for opportunistic JIT inlining & speculative devirtualization:
/// - `site_pgo_weight`: caller-supplied closure returning the dynamic profile count (`PgoSiteTable`)
///   for instruction index `inst`, or `1` when cold/unprofiled.
/// - `reg_plan` + `budget`: feeds back remaining GPR headroom so we aggressively inline inside hot
///   loops when registers are available, and throttle back before introducing hot-loop spills.
pub fn plan_opportunistic_inlining<A: Allocator + Copy>(
    view: View<'_>,
    reg_plan: SsaRegPlan,
    budget: RegBudget,
    mut site_pgo_weight: impl FnMut(usize) -> u64,
    alloc: A,
) -> Vec<OpportunisticInlineSite, A> {
    let blocks = view.blocks();
    let mut sites = Vec::new_in(alloc);
    if blocks == 0 {
        return sites;
    }

    let dom = CfgAnalysis::build(&view, alloc);
    let loops = dom.loops(alloc);

    // Register headroom factor: full budget when >= 6 GPRs free; scaled down near saturation to
    // prevent over-inlining from causing hot-loop spills.
    let gpr_free = budget.gprs.saturating_sub(reg_plan.peak_gprs);
    let pressure_scale_pct: u32 = match gpr_free {
        0 => 25,
        1..=2 => 50,
        3..=5 => 75,
        _ => 100,
    };

    for b in 0..blocks {
        let b_u32 = usize_u32(b);
        if !dom.is_reachable(b_u32) {
            continue;
        }
        let depth = loops.depth(b_u32);
        // Exponential loop amplification: 1x outside loops, 4x at depth 1, 16x at depth 2, capped.
        let loop_amp: u64 = 1u64 << (depth.min(4) * 2);

        for inst in view.block(Block(b_u32)) {
            let op = view.op(inst);
            if !matches!(op, Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect) {
                continue;
            }
            let pgo_w = site_pgo_weight(inst).max(1);
            let hotness = pgo_w.saturating_mul(loop_amp);
            // Base inline budget 24 insts; boosted up to 160 insts on super-hot loop calls,
            // then scaled by remaining register headroom.
            let base_budget: u32 = if hotness >= 1024 {
                160
            } else if hotness >= 64 {
                96
            } else if depth > 0 || pgo_w >= 8 {
                48
            } else {
                24
            };
            let allowed = (base_budget.saturating_mul(pressure_scale_pct) / 100).max(8);
            let speculative_devirt =
                matches!(op, Op::CallIndirect | Op::InvokeIndirect) && (depth > 0 || pgo_w >= 16);

            sites.push(OpportunisticInlineSite {
                call_inst: usize_u32(inst),
                loop_depth: depth,
                hotness_score: hotness,
                allowed_callee_insts: allowed,
                speculative_devirt,
            });
        }
    }

    // Prioritize hottest loop/PGO sites first for the JIT tier-up queue.
    sites.sort_unstable_by(|a, b| {
        b.hotness_score.cmp(&a.hotness_score).then_with(|| a.call_inst.cmp(&b.call_inst))
    });
    sites
}

#[cfg(test)]
mod tests {
    use blaze_own::{Vec, testing::TestHeap};

    use super::{RegBudget, SsaRegPlan, op_latency_cycles, plan_ssa_regalloc, u32_ix, usize_u32};
    use crate::{
        Block, BlockKind, Flags, IntCond, Op, Ty, View,
        builder::{Builder, Full, Param, Variadic},
        func::Conv,
        simplify::dce::{Item, each, filled},
    };

    /// Reference `O(E_back * N)` `plan_ssa_regalloc` oracle matching the original quadratic scan.
    fn ref_plan_ssa_regalloc(view: View<'_>, budget: RegBudget) -> SsaRegPlan {
        let alloc = TestHeap;
        let len = view.len();
        if len == 0 {
            return SsaRegPlan::default();
        }
        let mut last_use: Vec<usize, TestHeap> = Vec::with_capacity_in(len, alloc);
        for i in 0..len {
            last_use.push(i);
        }
        let mut total_cycles = 0u32;
        for b in 0..view.blocks() {
            let range = view.block(Block(usize_u32(b)));
            for inst in range.start..range.end {
                total_cycles = total_cycles.saturating_add(op_latency_cycles(view.op(inst)));
                each(&view, inst, |item| match item {
                    Item::Value(v) => {
                        let vi = u32_ix(v);
                        if vi < len && inst > last_use[vi] {
                            last_use[vi] = inst;
                        }
                    }
                    Item::Edge(edge) => {
                        if let Some((start, count)) = edge.args {
                            for k in 0..count {
                                let vi = u32_ix(view.extra[start + k]);
                                if vi < len && inst > last_use[vi] {
                                    last_use[vi] = inst;
                                }
                            }
                        }
                        let target_start = view.block(Block(edge.block)).start;
                        if target_start <= inst {
                            for v in 0..target_start {
                                if last_use[v] >= target_start && last_use[v] < inst {
                                    last_use[v] = inst;
                                }
                            }
                        }
                    }
                });
            }
        }
        let mut gpr_delta = filled(len + 1, 0i32, &alloc);
        let mut fpr_delta = filled(len + 1, 0i32, &alloc);
        for inst in 0..len {
            let ty = Ty(view.tys[inst]);
            if ty == Ty::NONE || last_use[inst] <= inst {
                continue;
            }
            if ty.is_float() {
                fpr_delta[inst] += 1;
                fpr_delta[last_use[inst]] -= 1;
            } else {
                gpr_delta[inst] += 1;
                gpr_delta[last_use[inst]] -= 1;
            }
        }
        let (mut cur_gpr, mut cur_fpr) = (0i32, 0i32);
        let (mut peak_gpr, mut peak_fpr) = (0u16, 0u16);
        for i in 0..len {
            cur_gpr += gpr_delta[i];
            cur_fpr += fpr_delta[i];
            if cur_gpr > i32::from(peak_gpr) {
                peak_gpr = u16::try_from(cur_gpr).unwrap_or(u16::MAX);
            }
            if cur_fpr > i32::from(peak_fpr) {
                peak_fpr = u16::try_from(cur_fpr).unwrap_or(u16::MAX);
            }
        }
        SsaRegPlan {
            peak_gprs: peak_gpr,
            peak_fprs: peak_fpr,
            estimated_gpr_spills: peak_gpr.saturating_sub(budget.gprs),
            estimated_fpr_spills: peak_fpr.saturating_sub(budget.fprs),
            estimated_cycles: total_cycles,
        }
    }

    #[test]
    fn plan_ssa_regalloc_matches_reference_oracle_on_overlapping_and_nested_loops() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::F64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, outer, mid, inner, tail, exit] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let fx = b.param(Ty::F64);
        let c1 = b.iconst(Ty::I64, 1);
        let c2 = b.iconst(Ty::I64, 2);
        let f1 = b.binary(Op::Fadd, Flags::NONE, fx, fx);
        let live_outer = b.binary(Op::Add, Flags::NONE, n, c1);
        b.jump((outer, &[n, c2]));

        b.begin(outer);
        let oi = b.param(Ty::I64);
        let oa = b.param(Ty::I64);
        let live_mid = b.binary(Op::Add, Flags::NONE, oi, live_outer);
        let f2 = b.binary(Op::Fmul, Flags::NONE, f1, fx);
        b.jump((mid, &[oi, oa]));

        b.begin(mid);
        let mi = b.param(Ty::I64);
        let ma = b.param(Ty::I64);
        let ma2 = b.binary(Op::Add, Flags::NONE, ma, live_mid);
        b.jump((inner, &[mi, ma2]));

        b.begin(inner);
        let ii = b.param(Ty::I64);
        let ia = b.param(Ty::I64);
        let ii2 = b.binary(Op::Sub, Flags::NONE, ii, c1);
        let ia2 = b.binary(Op::Xor, Flags::NONE, ia, c2);
        let f3 = b.binary(Op::Fadd, Flags::NONE, f2, f1);
        let _sink = b.binary(Op::Fsub, Flags::NONE, f3, fx);
        let cond_in = b.icmp(IntCond::Ugt, ii2, c1);
        b.br(Flags::NONE, cond_in, (inner, &[ii2, ia2]), (tail, &[ii2, ia2]));

        b.begin(tail);
        let ti = b.param(Ty::I64);
        let ta = b.param(Ty::I64);
        let cond_out = b.icmp(IntCond::Ugt, ti, c2);
        b.br(Flags::NONE, cond_out, (outer, &[ti, ta]), (exit, &[ta]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        let func = b.finish_checked().unwrap();
        let fast = plan_ssa_regalloc(func.view(), RegBudget::AARCH64, alloc);
        let oracle = ref_plan_ssa_regalloc(func.view(), RegBudget::AARCH64);
        assert_eq!(fast, oracle);
    }
}
