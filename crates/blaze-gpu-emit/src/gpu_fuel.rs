//! GPU Loop-Fuel & Static Bounded-Iteration Proof Pass (`gpu_fuel.rs`).
//!
//! Prevents GPU infinite loops and OS TDR / Metal command-queue watchdog hangs across multi-tenant
//! shaders:
//! - **0% overhead for statically bounded loops:** proves exact finite trip counts for canonical
//!   counted loops (`for i in init..limit` / `init..=limit`, upward or downward, pre-tested or
//!   post-tested) with `iters <= policy.max_static_iters` AND zero `Op::RayQuery` ops inside the
//!   loop body.
//! - **1-register thread-local fuel (`_bz_gpu_fuel`) for dynamic/unproven loops AND ray-traversal
//!   loops:** every dynamic/unproven loop backedge — and EVERY loop containing `Op::RayQuery`
//!   (so a degenerate BVH cannot hang RT cores!) — is marked [`LoopFuelAction::Instrumented`],
//!   emitting a single thread-local `u32` counter decremented on each backedge with early return
//!   on exhaustion across MSL 4.1, WGSL, and SPIR-V 1.6.
//! - **Induction variable range export (`IvRange`):** exposes proven `[min_val, max_val]` ranges
//!   for counted-loop induction variables so [`crate::bounds`] elides bounds clamps inside proven
//!   in-bounds `0..N` loops (Rule 30 / Rule 74: analyze once, reuse everywhere!).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators.

use core::alloc::Allocator;

use blaze_fixed::planted::{NoPlant, Planted};
use blaze_lir::{
    Block, IntCond, Op, Scalar, Ty, Value, View,
    cfg::CfgAnalysis,
};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::{
    plant::SafetyPlant,
    safe_kernel::{GpuSafetyError, GpuSafetyPolicy},
};

/// Action decided for one natural loop header.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LoopFuelAction {
    /// Not a loop header.
    NotALoop,
    /// Statically proven finite (`max_iters <= policy.max_static_iters`) with no `Op::RayQuery`:
    /// **0% fuel instrumentation overhead!**
    StaticallyBounded { max_iters: u64 },
    /// Dynamic, unproven, exceeding `max_static_iters`, or containing `Op::RayQuery`:
    /// backedges MUST decrement the 1-register thread-local `_bz_gpu_fuel` counter and return on 0.
    Instrumented { contains_ray_query: bool },
}

/// Proven inclusive value range `[min_val, max_val]` for a counted-loop induction variable
/// (`Op::Param` of a loop header block) inside the loop body.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct IvRange {
    /// Loop header block owning this induction variable.
    pub header: Block,
    /// Induction variable SSA value (`Op::Param` in `header`).
    pub iv: Value,
    /// Inclusive lower bound during loop-body iterations.
    pub min_val: i128,
    /// Inclusive upper bound during loop-body iterations.
    pub max_val: i128,
}

/// Zero-stored-allocator GPU loop-fuel plan for one function.
#[blaze::linear]
pub struct LoopFuelPlan<'id> {
    /// Per-block loop action (`0..view.blocks()`).
    pub block_actions: UnmanagedVec<'id, LoopFuelAction>,
    /// Proven induction variable ranges for statically bounded loops (reused by `bounds.rs`).
    pub iv_ranges: UnmanagedVec<'id, IvRange>,
    /// Initial thread-local fuel budget for instrumented loops.
    pub initial_fuel: u32,
    /// Number of loops proven statically finite (0% overhead).
    pub statically_bounded_loops: u32,
    /// Number of loops instrumented with 1-register `_bz_gpu_fuel`.
    pub instrumented_loops: u32,
    /// Number of instrumented loops containing `Op::RayQuery` (RT-core hang protection).
    pub ray_query_loops: u32,
}

impl<'id> LoopFuelPlan<'id> {
    /// Whether the function needs a thread-local `_bz_gpu_fuel` register declared.
    #[inline]
    pub fn needs_fuel_counter(&self) -> bool {
        self.instrumented_loops > 0
    }

    /// Whether backedges targeting `header` must decrement `_bz_gpu_fuel`.
    #[inline]
    pub fn loop_needs_fuel(&self, header: Block) -> bool {
        matches!(
            self.block_actions.as_slice().get(header.index()),
            Some(LoopFuelAction::Instrumented { .. })
        )
    }

    /// Action for block `header`.
    #[inline]
    pub fn action(&self, header: Block) -> LoopFuelAction {
        self.block_actions
            .as_slice()
            .get(header.index())
            .copied()
            .unwrap_or(LoopFuelAction::NotALoop)
    }

    /// Looks up a proven induction-variable inclusive range `[min_val, max_val]` for `val`.
    #[inline]
    pub fn iv_range(&self, val: Value) -> Option<(i128, i128)> {
        self.iv_ranges
            .as_slice()
            .iter()
            .find(|r| r.iv == val)
            .map(|r| (r.min_val, r.max_val))
    }

    /// Releases flat buffers back into `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.block_actions.free(alloc);
        self.iv_ranges.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for LoopFuelPlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Analyzes every natural loop in `view` to prove finite bounds or schedule 1-register fuel.
pub fn analyze_gpu_loops<'id, A: Allocator>(
    view: View<'_>,
    policy: GpuSafetyPolicy<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<LoopFuelPlan<'id>, GpuSafetyError> {
    analyze_gpu_loops_planted(view, policy, NoPlant, alloc)
}

/// Planted-bug seam of [`analyze_gpu_loops`] for negative control tests (Rule 43).
pub fn analyze_gpu_loops_planted<'id, A: Allocator, P: Planted<SafetyPlant>>(
    view: View<'_>,
    policy: GpuSafetyPolicy<'_>,
    plant: P,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<LoopFuelPlan<'id>, GpuSafetyError> {
    let n_blocks = view.blocks();
    let mut actions = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, LoopFuelAction>| v.free(alloc));
    actions.resize(alloc, n_blocks, LoopFuelAction::NotALoop);
    let mut iv_ranges = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, IvRange>| v.free(alloc));

    if n_blocks == 0 || plant.has(SafetyPlant::SkipLoopFuelPass) {
        return Ok(LoopFuelPlan {
            block_actions: LinearGuard::dismiss(actions),
            iv_ranges: LinearGuard::dismiss(iv_ranges),
            initial_fuel: policy.dynamic_loop_fuel,
            statically_bounded_loops: 0,
            instrumented_loops: 0,
            ray_query_loops: 0,
        });
    }

    let raw_alloc = alloc.alloc();
    let cfg = CfgAnalysis::build(&view, raw_alloc);
    let loops = cfg.loops(raw_alloc);

    let mut loop_stamp = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    loop_stamp.resize(alloc, n_blocks, 0);
    let mut work = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut stamp_gen = 0u32;

    let mut statically_bounded_loops = 0u32;
    let mut instrumented_loops = 0u32;
    let mut ray_query_loops = 0u32;

    for &h in cfg.rpo.iter() {
        if !loops.is_header(h) {
            continue;
        }

        // Collect all blocks in the natural loop of `h`.
        stamp_gen = stamp_gen.wrapping_add(1);
        if stamp_gen == 0 {
            loop_stamp.as_mut_slice().fill(0);
            stamp_gen = 1;
        }
        let stamp = stamp_gen;
        work.clear();
        loop_stamp.as_mut_slice()[h as usize] = stamp;
        for &p in cfg.preds(h) {
            if cfg.dominates(h, p) && loop_stamp.as_slice()[p as usize] != stamp {
                loop_stamp.as_mut_slice()[p as usize] = stamp;
                work.push(alloc, p);
            }
        }
        while let Some(u) = work.pop() {
            for &p in cfg.preds(u) {
                if cfg.dominates(h, p) && loop_stamp.as_slice()[p as usize] != stamp {
                    loop_stamp.as_mut_slice()[p as usize] = stamp;
                    work.push(alloc, p);
                }
            }
        }

        // Check whether ANY block in this natural loop contains `Op::RayQuery`!
        // Ray-traversal loops MUST ALWAYS be fuel-metered so a degenerate BVH cannot hang RT cores.
        let mut contains_ray_query = false;
        for b in 0..n_blocks {
            if loop_stamp.as_slice()[b] != stamp {
                continue;
            }
            let range = view.block(Block(b as u32));
            for at in range.start..range.end {
                if view.op(at) == Op::RayQuery {
                    contains_ray_query = true;
                    break;
                }
            }
            if contains_ray_query {
                break;
            }
        }

        // Try to prove a static finite iteration bound + induction variable range.
        let proven = prove_counted_loop(view, &cfg, h, loop_stamp.as_slice(), stamp);
        if let Some(info) = proven {
            // Even if the loop contains a ray query (and thus gets fuel), its induction variable
            // range is still mathematically sound for bounds-check elision!
            iv_ranges.push(
                alloc,
                IvRange {
                    header: Block(h),
                    iv: info.iv,
                    min_val: info.min_val,
                    max_val: info.max_val,
                },
            );

            if !contains_ray_query && info.max_iters <= policy.max_static_iters {
                actions.as_mut_slice()[h as usize] =
                    LoopFuelAction::StaticallyBounded { max_iters: info.max_iters };
                statically_bounded_loops = statically_bounded_loops.saturating_add(1);
                continue;
            }
        }

        // Unproven, exceeding `max_static_iters`, or containing `Op::RayQuery`: instrument with fuel!
        if policy.dynamic_loop_fuel == 0 {
            if let Some(info) = proven
                && info.max_iters > policy.max_static_iters
            {
                return Err(GpuSafetyError::LoopBoundExceeded {
                    header: Block(h),
                    static_iters: info.max_iters,
                    max_static_iters: policy.max_static_iters,
                });
            }
            return Err(GpuSafetyError::InvalidPolicy {
                what: "dynamic_loop_fuel must be > 0 when a kernel contains unproven or ray-query loops",
            });
        }
        actions.as_mut_slice()[h as usize] = LoopFuelAction::Instrumented { contains_ray_query };
        instrumented_loops = instrumented_loops.saturating_add(1);
        if contains_ray_query {
            ray_query_loops = ray_query_loops.saturating_add(1);
        }
    }

    Ok(LoopFuelPlan {
        block_actions: LinearGuard::dismiss(actions),
        iv_ranges: LinearGuard::dismiss(iv_ranges),
        initial_fuel: policy.dynamic_loop_fuel,
        statically_bounded_loops,
        instrumented_loops,
        ray_query_loops,
    })
}

/// Extracted compile-time constant integer value for `val`, sign-extended to `i128`.
pub(crate) fn const_i128(view: View<'_>, val: Value) -> Option<i128> {
    let idx = val.index();
    if idx >= view.len() {
        return None;
    }
    let ty = Ty(view.tys[idx]);
    if !ty.elem().is_int() {
        return None;
    }
    match view.op(idx) {
        Op::Iconst => {
            let mut o = view.operands(idx);
            let raw = o.imm();
            let signed = match ty.elem() {
                Scalar::I1 => i128::from(raw & 1),
                Scalar::I8 => i128::from(raw as i8),
                Scalar::I16 => i128::from(raw as i16),
                Scalar::I32 | Scalar::I64 | Scalar::I128 => i128::from(raw as i32),
                _ => return None,
            };
            Some(signed)
        }
        Op::IconstWide => {
            let mut o = view.operands(idx);
            let words = o.constant();
            let lo = u64::from(words.first().copied().unwrap_or(0));
            let hi = u64::from(words.get(1).copied().unwrap_or(0));
            let v64 = (hi << 32) | lo;
            match ty.elem() {
                Scalar::I64 => Some(i128::from(v64 as i64)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Returns the argument value passed along edge `pred -> dst` for the `param_idx`-th block param
/// of `dst`. If there are multiple parallel edges from `pred` to `dst`, all must pass the same value.
fn edge_arg_for_param(view: View<'_>, pred: u32, dst: Block, param_idx: usize) -> Option<Value> {
    let range = view.block(Block(pred));
    let term = range.end.saturating_sub(1);
    let mut found: Option<Value> = None;
    let mut check_target = |t: blaze_lir::op::Target<'_>| -> bool {
        if t.block != dst {
            return true;
        }
        let Some(v) = t.args.iter().nth(param_idx) else {
            return false;
        };
        match found {
            None => {
                found = Some(v);
                true
            }
            Some(prev) => prev == v,
        }
    };
    match view.op(term) {
        Op::Jump => {
            let mut o = view.operands(term);
            if !check_target(o.target()) {
                return None;
            }
        }
        Op::Br => {
            let mut o = view.operands(term);
            let _cond = o.value();
            if !check_target(o.target()) || !check_target(o.target()) {
                return None;
            }
        }
        Op::Switch => {
            let mut o = view.operands(term);
            let scr = o.value();
            if !check_target(o.target()) {
                return None;
            }
            for (_words, t) in o.cases(scr) {
                if !check_target(t) {
                    return None;
                }
            }
        }
        _ => return None,
    }
    found
}

/// Checks if `next_val` is `iv + step` or `iv - step` for a non-zero constant `step: i128`.
fn match_affine_step(view: View<'_>, iv: Value, next_val: Value) -> Option<i128> {
    let idx = next_val.index();
    if idx >= view.len() {
        return None;
    }
    match view.op(idx) {
        Op::Add => {
            let mut o = view.operands(idx);
            let (a, b) = (o.value(), o.value());
            if a == iv {
                let s = const_i128(view, b)?;
                (s != 0).then_some(s)
            } else if b == iv {
                let s = const_i128(view, a)?;
                (s != 0).then_some(s)
            } else {
                None
            }
        }
        Op::Sub => {
            let mut o = view.operands(idx);
            let (a, b) = (o.value(), o.value());
            if a == iv {
                let s = const_i128(view, b)?;
                (s != 0).then_some(s.checked_neg()?)
            } else {
                None
            }
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct ProvenLoopInfo {
    iv: Value,
    max_iters: u64,
    min_val: i128,
    max_val: i128,
}

fn scalar_bounds(scalar: Scalar, unsigned: bool) -> Option<(i128, i128)> {
    Some(match (scalar, unsigned) {
        (Scalar::I8, false) => (i128::from(i8::MIN), i128::from(i8::MAX)),
        (Scalar::I8, true) => (0, i128::from(u8::MAX)),
        (Scalar::I16, false) => (i128::from(i16::MIN), i128::from(i16::MAX)),
        (Scalar::I16, true) => (0, i128::from(u16::MAX)),
        (Scalar::I32, false) => (i128::from(i32::MIN), i128::from(i32::MAX)),
        (Scalar::I32, true) => (0, i128::from(u32::MAX)),
        (Scalar::I64, false) => (i128::from(i64::MIN), i128::from(i64::MAX)),
        (Scalar::I64, true) => (0, i128::from(u64::MAX)),
        _ => return None,
    })
}

fn invert_int_cond(c: IntCond) -> IntCond {
    match c {
        IntCond::Eq => IntCond::Ne,
        IntCond::Ne => IntCond::Eq,
        IntCond::Slt => IntCond::Sge,
        IntCond::Sle => IntCond::Sgt,
        IntCond::Sgt => IntCond::Sle,
        IntCond::Sge => IntCond::Slt,
        IntCond::Ult => IntCond::Uge,
        IntCond::Ule => IntCond::Ugt,
        IntCond::Ugt => IntCond::Ule,
        IntCond::Uge => IntCond::Ult,
    }
}

fn swap_int_cond(c: IntCond) -> IntCond {
    match c {
        IntCond::Eq => IntCond::Eq,
        IntCond::Ne => IntCond::Ne,
        IntCond::Slt => IntCond::Sgt,
        IntCond::Sle => IntCond::Sge,
        IntCond::Sgt => IntCond::Slt,
        IntCond::Sge => IntCond::Sle,
        IntCond::Ult => IntCond::Ugt,
        IntCond::Ule => IntCond::Uge,
        IntCond::Ugt => IntCond::Ult,
        IntCond::Uge => IntCond::Ule,
    }
}

/// Attempts to prove a finite trip count & induction variable range for natural loop `header`.
fn prove_counted_loop<A: Allocator>(
    view: View<'_>,
    cfg: &CfgAnalysis<&A>,
    header: u32,
    loop_stamp: &[u32],
    stamp: u32,
) -> Option<ProvenLoopInfo> {
    let header_blk = Block(header);
    let params = view.params(header_blk);
    if params.is_empty() {
        return None;
    }

    // Separate entry predecessors (not dominated by header) and latch predecessors (dominated by header).
    let preds = cfg.preds(header);
    let mut has_entry = false;
    let mut single_latch: Option<u32> = None;
    let mut latch_count = 0u32;
    for &p in preds {
        if cfg.dominates(header, p) {
            single_latch = Some(p);
            latch_count += 1;
        } else {
            has_entry = true;
        }
    }
    if !has_entry || latch_count == 0 {
        return None;
    }

    for (p_idx, p_inst) in params.enumerate() {
        let iv = Value(p_inst as u32);
        let iv_ty = Ty(view.tys[p_inst]);
        let scalar = iv_ty.elem();
        if !matches!(scalar, Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64) {
            continue;
        }

        // 1. All entry edges must pass the same compile-time constant `init`.
        let mut init_val: Option<i128> = None;
        let mut entry_ok = true;
        for &p in preds {
            if cfg.dominates(header, p) {
                continue;
            }
            let Some(arg) = edge_arg_for_param(view, p, header_blk, p_idx) else {
                entry_ok = false;
                break;
            };
            let Some(c) = const_i128(view, arg) else {
                entry_ok = false;
                break;
            };
            match init_val {
                None => init_val = Some(c),
                Some(prev) if prev == c => {}
                Some(_) => {
                    entry_ok = false;
                    break;
                }
            }
        }
        let (true, Some(init)) = (entry_ok, init_val) else {
            continue;
        };

        // 2. Every backedge must pass the same affine step `iv + step` (constant non-zero `step`).
        let mut step_val: Option<i128> = None;
        let mut next_val: Option<Value> = None;
        let mut back_ok = true;
        for &p in preds {
            if !cfg.dominates(header, p) {
                continue;
            }
            let Some(arg) = edge_arg_for_param(view, p, header_blk, p_idx) else {
                back_ok = false;
                break;
            };
            let Some(s) = match_affine_step(view, iv, arg) else {
                back_ok = false;
                break;
            };
            match step_val {
                None => {
                    step_val = Some(s);
                    next_val = Some(arg);
                }
                Some(prev) if prev == s => {
                    if next_val != Some(arg) {
                        next_val = None;
                    }
                }
                Some(_) => {
                    back_ok = false;
                    break;
                }
            }
        }
        let (true, Some(step)) = (back_ok, step_val) else {
            continue;
        };

        // 3. Check pre-tested header exit guard (`header` branches out of loop on `iv <cmp> limit`).
        if let Some(info) = check_guard_block(view, header, iv, iv, init, step, false, loop_stamp, stamp, scalar) {
            return Some(info);
        }

        // 4. Check post-tested single-latch exit guard (`latch` branches on `iv_next <cmp> limit`).
        if latch_count == 1
            && let (Some(latch), Some(iv_next)) = (single_latch, next_val)
            && let Some(info) = check_guard_block(view, latch, iv, iv_next, init, step, true, loop_stamp, stamp, scalar)
        {
            return Some(info);
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn check_guard_block(
    view: View<'_>,
    guard_blk: u32,
    header_iv: Value,
    tested_val: Value,
    init: i128,
    step: i128,
    is_post_tested: bool,
    loop_stamp: &[u32],
    stamp: u32,
    scalar: Scalar,
) -> Option<ProvenLoopInfo> {
    let range = view.block(Block(guard_blk));
    let term = range.end.saturating_sub(1);
    if view.op(term) != Op::Br {
        return None;
    }
    let mut o = view.operands(term);
    let cond_val = o.value();
    let t_tgt = o.target();
    let f_tgt = o.target();

    let t_in_loop = loop_stamp.get(t_tgt.block.index()).copied() == Some(stamp);
    let f_in_loop = loop_stamp.get(f_tgt.block.index()).copied() == Some(stamp);
    // Exactly one branch must stay in the loop and the other must exit!
    if t_in_loop == f_in_loop {
        return None;
    }

    let cond_idx = cond_val.index();
    if cond_idx >= view.len() || view.op(cond_idx) != Op::Icmp {
        return None;
    }
    let mut co = view.operands(cond_idx);
    let mut icmp = co.int_cond();
    let (a, b) = (co.value(), co.value());

    // Normalize condition so `tested_val <icmp> limit` means "continue staying in loop".
    let limit = if a == tested_val {
        const_i128(view, b)?
    } else if b == tested_val {
        icmp = swap_int_cond(icmp);
        const_i128(view, a)?
    } else {
        return None;
    };
    if !t_in_loop {
        icmp = invert_int_cond(icmp);
    }

    let unsigned = matches!(icmp, IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge);
    let (ty_min, ty_max) = scalar_bounds(scalar, unsigned)?;

    // For unsigned comparisons, reinterpret init/limit within unsigned range (require non-negative init/limit).
    if unsigned && (init < 0 || limit < 0) {
        return None;
    }
    if init < ty_min || init > ty_max || limit < ty_min || limit > ty_max {
        return None;
    }

    // For post-tested loops (`iv_next = iv + step` is compared at latch), the body executes at least
    // once with `iv = init`, then repeats while `iv_next <icmp> limit`.
    let start_check = if is_post_tested { init.checked_add(step)? } else { init };
    if start_check < ty_min || start_check > ty_max {
        return None;
    }

    let (backedges, body_min, body_max) = if step > 0 {
        match icmp {
            IntCond::Slt | IntCond::Ult => {
                // Ensure `last_val + step` cannot overflow `ty_max` before exiting!
                if limit.checked_add(step)? > ty_max {
                    return None;
                }
                if start_check >= limit {
                    if is_post_tested {
                        (0u64, init, init)
                    } else {
                        (0u64, init, init)
                    }
                } else {
                    let span = limit - start_check;
                    let count = (span + step - 1) / step;
                    let last = start_check + (count - 1) * step;
                    let body_hi = if is_post_tested { last } else { last };
                    let total_iters = if is_post_tested { count + 1 } else { count };
                    (u64::try_from(total_iters).ok()?, init, body_hi)
                }
            }
            IntCond::Sle | IntCond::Ule => {
                if limit.checked_add(step)? > ty_max {
                    return None;
                }
                if start_check > limit {
                    (0u64, init, init)
                } else {
                    let span = limit - start_check;
                    let count = (span / step) + 1;
                    let last = start_check + (count - 1) * step;
                    let total_iters = if is_post_tested { count + 1 } else { count };
                    (u64::try_from(total_iters).ok()?, init, last)
                }
            }
            IntCond::Ne => {
                if start_check > limit || (limit - start_check) % step != 0 {
                    return None;
                }
                if limit.checked_add(step)? > ty_max {
                    return None;
                }
                let count = (limit - start_check) / step;
                let last = if count == 0 { init } else { start_check + (count - 1) * step };
                let total_iters = if is_post_tested { count + 1 } else { count };
                (u64::try_from(total_iters).ok()?, init, last)
            }
            _ => return None,
        }
    } else {
        // Downward loop (`step < 0`, magnitude `dec = -step > 0`).
        let dec = step.checked_neg()?;
        match icmp {
            IntCond::Sgt | IntCond::Ugt => {
                if limit.checked_sub(dec)? < ty_min {
                    return None;
                }
                if start_check <= limit {
                    (0u64, init, init)
                } else {
                    let span = start_check - limit;
                    let count = (span + dec - 1) / dec;
                    let last = start_check - (count - 1) * dec;
                    let total_iters = if is_post_tested { count + 1 } else { count };
                    (u64::try_from(total_iters).ok()?, last, init)
                }
            }
            IntCond::Sge | IntCond::Uge => {
                if limit.checked_sub(dec)? < ty_min {
                    return None;
                }
                if start_check < limit {
                    (0u64, init, init)
                } else {
                    let span = start_check - limit;
                    let count = (span / dec) + 1;
                    let last = start_check - (count - 1) * dec;
                    let total_iters = if is_post_tested { count + 1 } else { count };
                    (u64::try_from(total_iters).ok()?, last, init)
                }
            }
            IntCond::Ne => {
                if start_check < limit || (start_check - limit) % dec != 0 {
                    return None;
                }
                if limit.checked_sub(dec)? < ty_min {
                    return None;
                }
                let count = (start_check - limit) / dec;
                let last = if count == 0 { init } else { start_check - (count - 1) * dec };
                let total_iters = if is_post_tested { count + 1 } else { count };
                (u64::try_from(total_iters).ok()?, last, init)
            }
            _ => return None,
        }
    };

    Some(ProvenLoopInfo {
        iv: header_iv,
        max_iters: backedges,
        min_val: body_min,
        max_val: body_max,
    })
}
