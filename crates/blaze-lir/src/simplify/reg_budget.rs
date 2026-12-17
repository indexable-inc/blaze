//! Chordal-SSA Register Pressure Planner & Opportunistic Inline Site Scoring (`reg_budget`).
//!
//! Estimates register pressure from SSA live intervals in `O(N log B + E)` time.
//! Uses instruction latency, PGO, loop depth and register headroom to plan JIT inlining.
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic, explicit allocator only.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::dce::{Item, each};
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
    /// Sum of instruction latencies in reachable blocks.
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

/// Estimates instruction execution latency (cycles) for cost-guided extraction & scheduling.
#[inline]
pub const fn op_latency_cycles(op: Op) -> u32 {
    op.estimated_latency()
}

/// Estimates register pressure using SSA intervals in reverse postorder. A single
/// interval per value may span holes where the value is dead on another path.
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

    // Value IDs index the original instruction columns. Only positions in the
    // reachable RPO traversal can be compared as interval endpoints, since a
    // dominating definition can be physically laid out after its uses.
    let cfg = CfgAnalysis::build(&view, alloc);
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut last_use = crate::simplify::scratch_filled(len, 0usize, wave_alloc);
    let mut max_latch = crate::simplify::scratch_filled(blocks, None::<usize>, wave_alloc);
    let mut pos = 0usize;
    let mut total_cycles = 0u32;
    for &b in cfg.rpo.iter() {
        let rank = cfg.rpo_num(b);
        for inst in view.block(Block(b)) {
            total_cycles = total_cycles.saturating_add(op_latency_cycles(view.op(inst)));
            // RPO positions increase, so each visit overwrites an earlier use.
            let mut record_use = |v: u32| {
                if let Some(slot) = last_use.get_mut(u32_ix(v)) {
                    *slot = pos;
                }
            };
            each(&view, inst, |item| match item {
                Item::Value(v) => record_use(v),
                Item::Edge(edge) => {
                    if let Some((start, count)) = edge.args {
                        for k in 0..count {
                            if let Some(v) = get_u32(view.extra, start.saturating_add(k)) {
                                record_use(v);
                            }
                        }
                    }
                    if cfg.rpo_num(edge.block) <= rank {
                        if let Some(slot) = max_latch.get_mut(u32_ix(edge.block)) {
                            *slot = Some(pos);
                        }
                    }
                }
            });
            pos += 1;
        }
    }

    // In reverse RPO the stack contains merged back-edge intervals whose
    // headers follow the current definition. Extend a use inside one of these
    // intervals to its last latch, then charge pressure over [def, end).
    let mut stack = super::scratch_vec::<(usize, usize)>(0, wave_alloc);
    let mut gpr_delta = crate::simplify::scratch_filled(pos, 0i32, wave_alloc);
    let mut fpr_delta = crate::simplify::scratch_filled(pos, 0i32, wave_alloc);
    for &b in cfg.rpo.iter().rev() {
        for inst in view.block(Block(b)).rev() {
            pos -= 1;
            let Some(ty_bits) = get_u16(view.tys, inst) else {
                continue;
            };
            let ty = Ty(ty_bits);
            let Some(mut end) = last_use.get(inst).copied() else {
                continue;
            };
            if ty == Ty::NONE || end <= pos {
                continue;
            }
            let idx = stack.partition_point(|&(start, _)| start > end);
            if let Some(&(_, latch)) = stack.get(idx) {
                end = end.max(latch);
            }
            let delta = if ty.is_float() { &mut fpr_delta } else { &mut gpr_delta };
            if let Some(d) = delta.get_mut(pos) {
                *d = d.saturating_add(1);
            }
            if let Some(d) = delta.get_mut(end) {
                *d = d.saturating_sub(1);
            }
        }
        // Definitions in the header itself are recreated on every iteration.
        // Only earlier blocks can define values live through this back edge.
        if let Some(mut latch) = max_latch.get(u32_ix(b)).copied().flatten() {
            while let Some(&(start, end)) = stack.last() {
                if start > latch {
                    break;
                }
                latch = latch.max(end);
                stack.pop();
            }
            with alloc = wave_alloc { stack.push((pos, latch)) };
        }
    }

    let (mut cur_gpr, mut cur_fpr) = (0i32, 0i32);
    let (mut peak_gpr, mut peak_fpr) = (0u16, 0u16);
    for (&gpr, &fpr) in gpr_delta.iter().zip(fpr_delta.iter()) {
        cur_gpr = cur_gpr.saturating_add(gpr);
        cur_fpr = cur_fpr.saturating_add(fpr);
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
        6..=u16::MAX => 100,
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
    use blaze_own::testing::TestHeap;

    use super::{RegBudget, SsaRegPlan, op_latency_cycles, plan_ssa_regalloc, u32_ix, usize_u32};
    use crate::{
        Block, BlockKind, Flags, IntCond, Op, Ty, View,
        builder::{Builder, Full, Param, Variadic},
        func::Conv,
        simplify::dce::{Item, each},
    };

    #[test]
    fn pressure_counts_dominating_values_laid_out_after_their_use() {
        let src = "\
func ptr64 sig s0 attrs [] features \"\"
sig s0 = c () -> (i1)
block0 normal:
  jump block2()
block1 normal:
  v1 = icmp i1 ult, v3, v4
  return (v1)
block2 normal:
  v3 = iconst i64 3
  v4 = iconst i64 4
  jump block1()
";
        let func = crate::parse::parse_in(src, TestHeap).expect("parses non-RPO LIR");
        crate::verify(func.view()).expect("block2 dominates block1");
        let plan = plan_ssa_regalloc(func.view(), RegBudget::AARCH64, TestHeap);
        assert_eq!(plan.peak_gprs, 2);
    }

    /// Reference `O(E_back * N)` scan for fixtures already in RPO.
    fn ref_plan_ssa_regalloc(view: View<'_>, budget: RegBudget) -> SsaRegPlan {
        let alloc = TestHeap;
        let len = view.len();
        if len == 0 {
            return SsaRegPlan::default();
        }
        let wave_allocator = blaze_own::Erased::new(alloc);
        let wave_alloc = wave_allocator.handle();
        let mut last_use = crate::simplify::scratch_vec(len, wave_alloc);
        for i in 0..len {
            with alloc = wave_alloc { last_use.push(i) };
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
        let mut gpr_delta = crate::simplify::scratch_filled(len + 1, 0i32, wave_alloc);
        let mut fpr_delta = crate::simplify::scratch_filled(len + 1, 0i32, wave_alloc);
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
