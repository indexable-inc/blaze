//! Zero-ABI Whole-Program Custom Calling Convention, Interprocedural Register-Avoidance
//! Coloring, Global SCC Register Pinning & `preserve_all` Cold-Call ABI for AArch64.
//!
//! Pure sans-IO module analysis over verified `blaze_lir::View`s:
//! 1. **ABI Safety Proof**: exported and address-taken functions stay strictly on AAPCS64
//!    ([`CallConvKind::CAbi`]); only strictly module-internal, non-address-taken functions are
//!    upgraded.
//! 2. **Cold `preserve_all`** ([`CallConvKind::ColdPreserveAll`]): internal cold / panic-trap
//!    callees preserve 26 GPRs (`x0..x15`, `x19..x28`) and all 32 NEON/FP registers
//!    (`v0..v31`) outside their return slots so hot callers incur zero spills across cold edges,
//!    while [`cold_preserve_save_set`] lets the cold callee save only the registers it actually
//!    touches.
//! 3. **Wide Internal Fast ABI** ([`CallConvKind::InternalFast`]): packs up to 15 GPR arguments
//!    (`x0..x7`, `x9..x15`, keeping `x8` dedicated to `sret`), 16 FP/NEON arguments
//!    (`v0..v7`, `v16..v23`, excluding callee-saved `v8..v15` and scratch `v29..v31`), and multi-reg
//!    returns (`x0..x7` / `v0..v7`), eliminating stack argument traffic and `x8` `sret` memory
//!    round-trips.
//!    Split cold variants use ordinary scalar returns in `x0` (variant index), `x1` (low
//!    word) and `x2` (high word), omitting unused trailing words. The cold output pointer
//!    is an ordinary argument. This planner is AArch64-only. The x86-64 selector uses
//!    RAX/RDX on SysV and only RAX on Win64, so lowering must gate wider signatures.
//! 4. **Interprocedural Register-Avoidance Coloring**: aggregates caller live-register pressure
//!    across all direct callers of each callee and reorders `scratch_gpr_order` /
//!    `scratch_fp_order` so callees allocate caller-untouched registers first and caller-hot
//!    registers last.
//! 5. **Global SCC Register Pinning** ([`CallConvKind::PinnedScc`]): detects invariant `ptr`
//!    parameters passed unchanged across internal SCCs and call chains and pins them to dedicated
//!    callee-preserved registers (`x19..=x22`, descending) with zero argument moves or reloads.

use core::alloc::Allocator;

use blaze_lir::{
    Block, BlockKind, Op, Ty, View,
    func::{Conv, FnAttrs, ParamFactsRec, ParamKind, ParamRec, RefKind, SigRec},
    lto::{SccOrder, tarjan_sccs},
    ty::Form,
};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, cap};
use blaze_tier::{CallClobbers, Reg, RegSet};

/// AAPCS64 C-ABI argument GPR cap (`x0..x7`).
const C_ABI_MAX_GPR_ARGS: u8 = 8;
/// AAPCS64 C-ABI argument FP/NEON cap (`v0..v7`).
const C_ABI_MAX_FP_ARGS: u8 = 8;
/// AAPCS64 C-ABI direct GPR return cap (`x0..x1`).
const C_ABI_MAX_GPR_RETS: u8 = 2;
/// AAPCS64 C-ABI direct FP/NEON return cap (`v0..v3`).
const C_ABI_MAX_FP_RETS: u8 = 4;
/// AAPCS64 indirect result pointer register (`x8`).
const A64_SRET_REG: u8 = 8;

/// Canonical `InternalFast` GPR argument register pool (`x0..x7`, `x9..x15`):
/// - Indices `0..8` match AAPCS64 (`x0..x7`) so 1..=8-arg calls remain zero-cost compatible.
/// - Strictly excludes `x8` (dedicated `Sret` pointer), `x16`/`x17` (linker / `GotSlot` scratch),
///   `x18` (macOS platform register), and `x19..x28` (callee-saved).
pub const INTERNAL_FAST_GPR_ARGS: [u8; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15];

/// Canonical `InternalFast` FP/NEON argument register pool (`v0..v7`, `v16..v23`):
/// - Indices `0..8` match AAPCS64 (`v0..v7`).
/// - Strictly excludes `v8..v15` (AAPCS64 callee-saved) and `v29..v31` (inline NEON / RA spill
///   scratch).
pub const INTERNAL_FAST_FP_ARGS: [u8; 16] =
    [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23];

/// Direct multi-word GPR return register pool (`x0..x3`) for `InternalFast` struct return lowering.
pub const INTERNAL_FAST_MAX_GPR_RETS: usize = 4;

/// A signature must fit every selector that can consume its LIR.
/// Only optimized AArch64 can commit to a third integer return lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitColdVariantAbi {
    /// InternalFast x0, x1, x2.
    Aarch64Fast,
    /// Shared baseline x0/x1 and SysV RAX/RDX budget.
    NativePair,
}

impl SplitColdVariantAbi {
    /// The first word is always the variant index. The cold output
    /// pointer is a parameter and consumes no return register.
    pub fn return_count(self, max_hot_bytes: u32) -> Option<usize> {
        let capacity = match self {
            Self::Aarch64Fast => INTERNAL_FAST_MAX_GPR_RETS,
            Self::NativePair => usize::from(C_ABI_MAX_GPR_RETS),
        };
        if max_hot_bytes > 16 {
            return None;
        }
        let count = 1 + usize::try_from(max_hot_bytes.div_ceil(8)).ok()?;
        (count <= capacity).then_some(count)
    }
}

/// Hardware cap on `InternalFast` argument GPRs (`INTERNAL_FAST_GPR_ARGS.len()`).
const MAX_HW_FAST_GPR_ARGS: u8 = 15;
/// Hardware cap on `InternalFast` argument FP/NEON registers (`INTERNAL_FAST_FP_ARGS.len()`).
const MAX_HW_FAST_FP_ARGS: u8 = 16;
/// Hardware cap on `InternalFast` return registers per class (`x0..x7` / `v0..v7`).
const MAX_HW_FAST_RETS: u8 = 8;

/// AAPCS64 preserves `x19..=x28` and only the low halves `d8..=d15`.
/// The register mask alone cannot prove that a Q value survives a call.
const C_ABI_PRESERVED: RegSet = RegSet(0x1ff8_0000 | (0x0000_ff00u64 << 32));

/// Full `ColdPreserveAll` preserved register mask before removing return registers:
/// Match misel's save loop. Veneers may overwrite IP0/IP1 (x16/x17)
/// before the callee can save them, and x18 belongs to the platform.
const COLD_PRESERVE_ALL_BASE: RegSet = RegSet(0x1ff8_ffff | (0xffff_ffffu64 << 32));

/// Default scratch GPR allocation order matching `opt::regalloc`'s caller-saved GPR pool
/// (`x9..x15`, `x8`, `x0..x7`).
const DEFAULT_SCRATCH_GPR_ORDER: [u8; 16] =
    [9, 10, 11, 12, 13, 14, 15, 8, 0, 1, 2, 3, 4, 5, 6, 7];

/// Default scratch FP/NEON allocation order covering all 24 caller-saved AAPCS64 vector registers
/// (`v16..v28`, `v0..v7`, `v29..v31`; `v8..v15` are callee-saved).
const DEFAULT_SCRATCH_FP_ORDER: [u8; 24] = [
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 0, 1, 2, 3, 4, 5, 6, 7, 29, 30, 31,
];

/// Callee-preserved GPRs allocated top-down for global SCC / call-chain pointer pinning.
/// Keep x23..=x27 for the SFI hostcall table, slice and fuel, and x28 for dynamic frames.
const PINNED_SCC_GPRS: [u8; 4] = [22, 21, 20, 19];

/// Calling convention selected for one module function.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CallConvKind {
    /// Standard AAPCS64 C ABI (`x0..x7` / `v0..v7` args, `x0..x1` / `v0..v3` returns, `x8` sret).
    /// Mandatory for exported and address-taken functions.
    CAbi,
    /// Module-internal wide register ABI: up to 15 GPR args (`x0..x7`, `x9..x15`, keeping `x8`
    /// dedicated to `sret`), 16 FP/NEON args (`v0..v7`, `v16..v23`), and multi-reg returns
    /// (`x0..x7` / `v0..v7`).
    InternalFast,
    /// Module-internal cold ABI preserving 26 GPRs (`x0..x15`, `x19..x28`) and all 32 NEON
    /// registers (`v0..v31`) outside return slots so hot callers suffer zero spills.
    ColdPreserveAll,
    /// Module-internal fast ABI with one or more invariant pointer parameters permanently pinned
    /// to dedicated callee-preserved registers (`x19..=x22`) across an SCC or chain.
    PinnedScc,
}

/// Physical location assigned to a single parameter or return value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ArgSlot {
    /// NZCV.C, the final i1 of a BlazeResult return.
    Carry,
    /// AArch64 general-purpose register (`x0..x28`). For an i128 parameter
    /// this names the first of two consecutive entries in the argument pool.
    /// Return slots enumerate both physical registers for clobber accounting.
    Gpr(u8),
    /// AArch64 FP/NEON register (`v0..v31`).
    Fp(u8),
    /// Outgoing/incoming stack argument area byte offset (8-byte or 16-byte aligned).
    StackOff(u32),
}

/// One parameter pinned to a fixed callee-preserved GPR across an entire SCC or call chain.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PinnedReg {
    pub param_index: u16,
    pub reg: u8,
}

/// Per-function calling convention and register-avoidance plan emitted by [`plan_module_abi`].
#[derive(Debug)]
pub struct CustomCallPlan {
    pub param_slots: cap::Vec<ArgSlot>,
    pub return_slots: cap::Vec<ArgSlot>,
    pub pinned_globals: cap::Vec<PinnedReg>,
    pub preserved_regs: RegSet,
    pub scratch_gpr_order: [u8; 16],
    pub scratch_fp_order: [u8; 24],
    pub conv: CallConvKind,
}

const _: () = assert!(core::mem::size_of::<CallConvKind>() == 1);
const _: () = assert!(core::mem::size_of::<PinnedReg>() == 4);
#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<ArgSlot>() == 8);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CustomCallPlan>() <= 128);

impl<'a> DropWith<Alloc<'a>> for CustomCallPlan {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.param_slots.drop_with(alloc);
        self.return_slots.drop_with(alloc);
        self.pinned_globals.drop_with(alloc);
    }
}

/// Aggregate telemetry produced by [`plan_module_abi`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct ZeroAbiStats {
    pub internal_fast_fns: usize,
    pub wide_arg_fast_fns: usize,
    pub cold_preserve_all_fns: usize,
    pub stack_args_eliminated: usize,
    pub sret_eliminated: usize,
    pub pinned_scc_params: usize,
    pub avoided_clobber_regs: usize,
}

/// Whole-module Zero-ABI plan indexed 1:1 with the input function slice.
#[derive(Debug)]
pub struct ModuleAbiPlan<'a> {
    alloc: Alloc<'a>,
    pub plans: cap::Vec<CustomCallPlan>,
    pub stats: ZeroAbiStats,
}

impl Drop for ModuleAbiPlan<'_> {
    fn drop(&mut self) {
        let plans = blaze_own::replace_linear(&mut self.plans, cap::Vec::new());
        plans.drop_with_alloc_elems(self.alloc);
    }
}

/// Configuration for [`plan_module_abi`] (Rule 83: one options struct).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZeroAbiOpts {
    pub max_fast_gpr_args: u8,
    pub max_fast_fp_args: u8,
    pub max_fast_returns: u8,
    pub enable_cold_preserve_all: bool,
    pub enable_scc_pinning: bool,
}

impl ZeroAbiOpts {
    /// Release AArch64 export defaults: 15 GPR args (`x0..x7`, `x9..x15`), 16 FP/NEON args
    /// (`v0..v7`, `v16..v23`), 8 register returns (`x0..x7` / `v0..v7`), cold `preserve_all`, and
    /// global SCC pinning.
    pub const fn arm64_export() -> Self {
        Self {
            max_fast_gpr_args: MAX_HW_FAST_GPR_ARGS,
            max_fast_fp_args: MAX_HW_FAST_FP_ARGS,
            max_fast_returns: MAX_HW_FAST_RETS,
            enable_cold_preserve_all: true,
            enable_scc_pinning: true,
        }
    }
}

/// One module function's inputs to [`plan_module_abi`].
///
/// Register sets follow `blaze_tier::Reg` numbering: GPRs are `Reg(0..32)` and FP/NEON registers
/// are `Reg(32..64)` (`Reg(32 + v_num)`).
#[derive(Clone, Copy, Debug)]
pub struct AbiFnInput<'a> {
    pub view: View<'a>,
    pub is_exported: bool,
    pub address_taken: bool,
    pub is_cold: bool,
    pub direct_callees: &'a [usize],
    pub caller_live_pressure_gprs: RegSet,
    pub caller_live_pressure_fps: RegSet,
}

/// Computes the exact caller-visible [`CallClobbers`] mask for a callee governed by `plan`,
/// given the registers `actual_touched` that the callee body actually writes.
#[inline]
pub fn plan_call_clobbers(
    plan: &CustomCallPlan,
    actual_touched: RegSet,
) -> CallClobbers {
    CallClobbers { clobbered: actual_touched.minus(plan.preserved_regs) }
}

/// Computes the minimal set of registers a callee's prologue/epilogue must save and restore to
/// uphold `plan.preserved_regs` (specifically minimizing spill overhead in `ColdPreserveAll`).
#[inline]
pub fn cold_preserve_save_set(
    plan: &CustomCallPlan,
    actual_touched: RegSet,
) -> RegSet {
    RegSet(actual_touched.0 & plan.preserved_regs.0)
}

/// Counts scalar/pointer GPR words and FP/NEON arguments in `view`'s own signature
/// (excluding `ParamKind::Sret`, which occupies dedicated `x8`).
pub fn count_sig_arg_classes(view: View<'_>) -> (u8, u8) {
    let (params, _) = sig_slices(view, view.head.sig);
    let mut gpr = 0u8;
    let mut fp = 0u8;
    for param in params {
        let kind = ParamKind::from_byte(param.kind).unwrap_or(ParamKind::Value);
        if kind == ParamKind::Sret {
            continue;
        }
        let ty = Ty(param.ty);
        if kind == ParamKind::Value && is_fp_or_vec(ty) {
            fp = fp.saturating_add(1);
        } else {
            gpr = gpr.saturating_add(if ty == Ty::I128 { 2 } else { 1 });
        }
    }
    (gpr, fp)
}

/// Returns `true` when `input` is eligible for wide-register [`CallConvKind::InternalFast`]
/// argument promotion (`> 8` GPR or `> 8` FP/NEON scalar args passed via
/// [`INTERNAL_FAST_GPR_ARGS`] / [`INTERNAL_FAST_FP_ARGS`]).
///
/// Strictly refuses exported, address-taken, cold (`ColdPreserveAll`), variadic, foreign-ABI
/// (`Conv != Conv::C`), and `ParamKind::Byval` functions.
pub fn is_internal_fast_eligible(input: &AbiFnInput<'_>, gpr_args: u8, fp_args: u8) -> bool {
    if input.is_exported || input.address_taken {
        return false;
    }
    if is_cold_candidate(input) {
        return false;
    }
    if requires_fixed_c_abi(input.view) {
        return false;
    }
    gpr_args > C_ABI_MAX_GPR_ARGS || fp_args > C_ABI_MAX_FP_ARGS
}

/// Single-slab SoA backing per-function ABI planning state in [`plan_module_abi`].
///
/// Length is `n + 1`: indices `0..n` hold per-function data, and index `n` holds the trailing
/// CSR sentinel offsets for `adj_offset` / `rev_offset`.
type FnAbiRow = (
    u32,   // adj_offset
    usize, // rev_offset
    usize, // rev_cursor (holds caller_count during Phase 2a, write cursor in 2b)
    usize, // fn_scc
);

/// Plans whole-module AArch64 calling conventions, interprocedural register-avoidance ordering,
/// global SCC pointer pinning, and cold `preserve_all` preservation sets.
/// Slot estimates use standard AAPCS64. Only the selector has the target OS
/// needed for Darwin's packed stack arguments and odd-start register pairs.
pub fn plan_module_abi<'a>(
    fns: &[AbiFnInput<'_>],
    opts: ZeroAbiOpts,
    alloc: Alloc<'a>,
) -> ModuleAbiPlan<'a> {
    let n = fns.len();
    if n == 0 {
        return ModuleAbiPlan {
            alloc,
            plans: cap::Vec::new(),
            stats: ZeroAbiStats::default(),
        };
    }

    let max_fast_gpr = opts.max_fast_gpr_args.min(MAX_HW_FAST_GPR_ARGS);
    let max_fast_fp = opts.max_fast_fp_args.min(MAX_HW_FAST_FP_ARGS);
    let max_fast_ret = opts.max_fast_returns.min(MAX_HW_FAST_RETS);

    // Own each row before populating any of its three buffers.
    let mut plans = LinearGuard::new(
        with alloc = alloc { cap::Vec::<CustomCallPlan>::with_capacity(n) },
        |rows| rows.drop_with_alloc_elems(alloc),
    );

    // Phase 1: Classify baseline convention per function (Rule 1 ABI safety + Rule 2 ColdPreserveAll).
    for input in fns {
        let conv = if input.is_exported
            || input.address_taken
            || requires_fixed_c_abi(input.view)
        {
            CallConvKind::CAbi
        } else if is_cold_candidate(input) {
            if opts.enable_cold_preserve_all && is_safe_for_cold_preserve_all(input.view) {
                CallConvKind::ColdPreserveAll
            } else {
                CallConvKind::CAbi
            }
        } else {
            CallConvKind::InternalFast
        };
        with alloc = alloc {
            plans.push(CustomCallPlan {
                param_slots: cap::Vec::new(),
                return_slots: cap::Vec::new(),
                pinned_globals: cap::Vec::new(),
                preserved_regs: RegSet::EMPTY,
                scratch_gpr_order: DEFAULT_SCRATCH_GPR_ORDER,
                scratch_fp_order: DEFAULT_SCRATCH_FP_ORDER,
                conv,
            });
        };
    }

    // Phase 2: Build deterministic CSR forward call graph, reverse caller lists, and Tarjan SCCs.
    let mut fn_abi = LinearGuard::new(
        with alloc = alloc { cap::Soa::<FnAbiRow>::from_elem((0, 0, 0, usize::MAX), n + 1) },
        |rows| rows.drop_with(alloc),
    );
    let mut adj = LinearGuard::new(
        with alloc = alloc { cap::Vec::with_capacity(n.saturating_mul(2)) },
        |v| v.drop_with(alloc),
    );
    let (adj_offsets, rev_offsets, rev_cursor, fn_scc) = fn_abi.columns_mut();
    // Only the offset columns need the terminal row.
    let (fn_scc, _) = fn_scc.split_at_mut(n);

    let mut csr_valid = u32::try_from(n).is_ok();
    for (caller_idx, input) in fns.iter().enumerate() {
        if !csr_valid {
            break;
        }
        let edge_start = adj.len();
        for &callee in input.direct_callees {
            if callee >= n {
                continue;
            }
            if let Ok(callee_u32) = u32::try_from(callee) {
                with alloc = alloc { adj.push(callee_u32); };
            }
        }
        dedup_sorted_tail(&mut adj, edge_start);
        let Ok(next_off) = u32::try_from(adj.len()) else {
            // Discard the partial graph before computing reverse caller lists.
            adj_offsets.fill(0);
            rev_cursor.fill(0);
            csr_valid = false;
            break;
        };
        for &callee_u32 in adj.get(edge_start..).unwrap_or(&[]) {
            let Ok(cidx) = usize::try_from(callee_u32) else { continue };
            if let Some(cnt) = rev_cursor.get_mut(cidx) {
                *cnt += 1;
            }
        }
        if let Some(slot) = adj_offsets.get_mut(caller_idx + 1) {
            *slot = next_off;
        }
    }

    // Reverse adjacency (callers of each callee) in CSR form.
    // `rev_cursor[0..n]` currently holds caller counts; prefix-sum into `rev_offsets[0..=n]`
    // and initialize `rev_cursor[i] = rev_offsets[i]` in one pass.
    let mut total_edges = 0usize;
    for i in 0..n {
        let cnt = rev_cursor.get(i).copied().unwrap_or(0);
        if let Some(cur) = rev_cursor.get_mut(i) {
            *cur = total_edges;
        }
        total_edges += cnt;
        if let Some(off) = rev_offsets.get_mut(i + 1) {
            *off = total_edges;
        }
    }
    let mut rev_adj = LinearGuard::new(
        with alloc = alloc { cap::Vec::from_elem(0usize, total_edges) },
        |v| v.drop_with(alloc),
    );
    for caller in 0..n {
        let start = adj_offsets.get(caller).copied().and_then(|v| usize::try_from(v).ok()).unwrap_or(0);
        let end = adj_offsets.get(caller + 1).copied().and_then(|v| usize::try_from(v).ok()).unwrap_or(start);
        for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
            let Ok(callee) = usize::try_from(callee_u32) else { continue };
            if let Some(pos) = rev_cursor.get_mut(callee) {
                let write_at = *pos;
                *pos += 1;
                if let Some(slot) = rev_adj.get_mut(write_at) {
                    *slot = caller;
                }
            }
        }
    }

    // Compute Tarjan SCC ID per function (deterministic reverse topological order).
    let complete = csr_valid && {
        let sccs = LinearGuard::new(
            tarjan_sccs(n, adj_offsets, &adj, alloc),
            |order| order.drop_with(alloc),
        );
        assign_scc_ids(&sccs, fn_scc)
    };
    drop(adj);
    if !complete {
        // No proven cycles or call chains. Isolate every function and disable pinning.
        for (node, id) in fn_scc.iter_mut().enumerate() {
            *id = node;
        }
    }

    // Phase 3: Rule 5 — Global SCC / call-chain pass-through pointer pinning.
    let mut stats = ZeroAbiStats::default();
    if complete && opts.enable_scc_pinning {
        stats.pinned_scc_params = compute_scc_pinned_params(fns, fn_scc, &mut plans, alloc);
    }

    // Phase 4: Rule 4 — Interprocedural register-avoidance ordering per callee.
    for (callee, plan) in plans.iter_mut().enumerate() {
        let rev_start = rev_offsets.get(callee).copied().unwrap_or(0);
        let rev_end = rev_offsets.get(callee + 1).copied().unwrap_or(rev_start);
        let callers = rev_adj.get(rev_start..rev_end).unwrap_or(&[]);
        let (gpr_order, avoided_gpr) = compute_gpr_avoidance_order(fns, callers);
        let (fp_order, avoided_fp) = compute_fp_avoidance_order(fns, callers);
        stats.avoided_clobber_regs += avoided_gpr + avoided_fp;
        plan.scratch_gpr_order = gpr_order;
        plan.scratch_fp_order = fp_order;
    }

    drop(rev_adj);

    // Phase 5: Rule 1/2/3 — Assemble parameter slots, return slots, preserved sets, and stats.
    for (idx, (input, plan)) in fns.iter().zip(plans.iter_mut()).enumerate() {
        if plan.conv == CallConvKind::InternalFast && !plan.pinned_globals.is_empty() {
            plan.conv = CallConvKind::PinnedScc;
        }

        let (gpr_args, fp_args) = count_sig_arg_classes(input.view);
        let has_internal_caller =
            rev_offsets.get(idx + 1).copied().unwrap_or(0) > rev_offsets.get(idx).copied().unwrap_or(0);
        match plan.conv {
            CallConvKind::CAbi => {}
            CallConvKind::InternalFast | CallConvKind::PinnedScc => {
                stats.internal_fast_fns += 1;
                if has_internal_caller && is_internal_fast_eligible(input, gpr_args, fp_args) {
                    stats.wide_arg_fast_fns += 1;
                }
            }
            CallConvKind::ColdPreserveAll => {
                stats.cold_preserve_all_fns += 1;
            }
        }

        let (stack_saved, sret_saved) = with alloc = alloc {
            assign_slots(input.view, plan, max_fast_gpr, max_fast_fp, max_fast_ret)
        };
        stats.stack_args_eliminated += stack_saved;
        stats.sret_eliminated += sret_saved;

        plan.preserved_regs = compute_preserved_regs(plan.conv, &plan.return_slots);
    }

    ModuleAbiPlan { alloc, plans: LinearGuard::dismiss(plans), stats }
}

/// Accept only a partition visiting every function exactly once. The ID column
/// starts at `usize::MAX` so it doubles as the visited set.
fn assign_scc_ids(sccs: &SccOrder, ids: &mut [usize]) -> bool {
    if !ids.is_empty() && sccs.is_empty() {
        return false;
    }
    let mut visited = 0usize;
    for id in 0..sccs.len() {
        let component = sccs.component(id);
        if component.is_empty() {
            return false;
        }
        for &node in component {
            let Ok(index) = usize::try_from(node) else { return false };
            let Some(slot) = ids.get_mut(index) else { return false };
            if *slot != usize::MAX {
                return false;
            }
            *slot = id;
            visited += 1;
        }
    }
    visited == ids.len()
}

/// Deduplicates `adj[edge_start..]` in ascending order in place.
fn dedup_sorted_tail(adj: &mut cap::Vec<u32>, edge_start: usize) {
    if let Some(slice) = adj.get_mut(edge_start..) {
        slice.sort_unstable();
    }
    let mut write = edge_start;
    let mut prev: Option<u32> = None;
    for read in edge_start..adj.len() {
        let Some(&val) = adj.get(read) else {
            break;
        };
        if prev != Some(val) {
            if let Some(dst) = adj.get_mut(write) {
                *dst = val;
            }
            write += 1;
            prev = Some(val);
        }
    }
    adj.truncate(write);
}

/// Returns `true` when `view` can soundly use `CallConvKind::ColdPreserveAll` without breaking
/// compact/DWARF unwinding or tail-call lowering:
/// - no `Op::Invoke` / `Op::InvokeIndirect` / `Op::Resume` / non-normal landing-pad blocks,
/// - no `Op::TailCall` / `Op::TailCallIndirect` (refused by `isel` under `preserve_all_cold`),
/// - no inline `Op::Asm` / `Op::AsmBr`, and
/// - either explicitly `FnAttrs::NOUNWIND` or a strict zero-call leaf that cannot unwind.
pub fn is_safe_for_cold_preserve_all(view: View<'_>) -> bool {
    if (view.head.attrs & FnAttrs::NAKED) != 0 {
        return false;
    }
    for b in 0..view.blocks() {
        let Ok(b_u32) = u32::try_from(b) else {
            return false;
        };
        if view.block_kind(Block(b_u32)) != BlockKind::Normal {
            return false;
        }
    }
    let nounwind = (view.head.attrs & FnAttrs::NOUNWIND) != 0;
    for inst in 0..view.len() {
        let op = view.op(inst);
        if matches!(op, Op::Invoke | Op::InvokeIndirect | Op::Resume | Op::TailCall | Op::TailCallIndirect | Op::Asm | Op::AsmBr) {
            return false;
        }
        // Selection can introduce runtime calls even without a LIR call site.
        // Count conditional TLS misses and potentially outlined operations too.
        if !nounwind {
            let may_call = matches!(op, Op::Call | Op::CallIndirect | Op::TlsAddr | Op::Frem
                | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::TargetIntrinsic)
                || (matches!(op, Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::FptoSi | Op::FptoUi)
                    && view.tys.get(inst).is_none_or(|&ty| Ty(ty) == Ty::I128))
                || (matches!(op, Op::SitoFp | Op::UitoFp)
                    && view.ty(view.operands(inst).value()) == Ty::I128);
            if may_call {
                return false;
            }
        }
    }
    true
}

/// Returns `true` when an internal function qualifies for [`CallConvKind::ColdPreserveAll`].
fn is_cold_candidate(input: &AbiFnInput<'_>) -> bool {
    if input.is_cold {
        return true;
    }
    let attrs = input.view.head.attrs;
    if (attrs & FnAttrs::COLD) != 0 {
        return true;
    }
    if (attrs & FnAttrs::NORETURN) != 0 && body_ends_in_trap_or_unwind(input.view) {
        return true;
    }
    false
}

/// Returns `true` if `view` has no normal return path and terminates at least one block with
/// `Op::Trap` or `Op::Resume` (panic / abort / unwind sink).
fn body_ends_in_trap_or_unwind(view: View<'_>) -> bool {
    let block_count = view.block_starts.len();
    if block_count == 0 || view.ops.is_empty() {
        return false;
    }
    let mut saw_trap_or_unwind = false;
    for b in 0..block_count {
        let start = view
            .block_starts
            .get(b)
            .copied()
            .and_then(|v| usize::try_from(v).ok())
            .unwrap_or(view.ops.len());
        let end = view
            .block_starts
            .get(b + 1)
            .copied()
            .and_then(|v| usize::try_from(v).ok())
            .unwrap_or(view.ops.len());
        if end <= start || end > view.ops.len() {
            continue;
        }
        let last = end - 1;
        let Some(op) = view.ops.get(last).copied().and_then(Op::from_byte) else {
            continue;
        };
        if op == Op::Return || op == Op::TailCall || op == Op::TailCallIndirect {
            return false;
        }
        if op == Op::Trap || op == Op::Resume {
            saw_trap_or_unwind = true;
        }
    }
    saw_trap_or_unwind
}

/// Safely reads the [`SigRec`] for `sig_word` in `view`.
fn sig_rec<'a>(view: View<'a>, sig_word: u32) -> Option<&'a SigRec> {
    let sig_idx = usize::try_from(sig_word).ok()?;
    view.sigs.get(sig_idx)
}

/// Returns `true` when `view`'s own signature requires strict C/foreign ABI handling:
/// variadic `...`, explicit non-default calling convention (`Conv != Conv::C`), or
/// `ParamKind::Byval` stack-copied C aggregates.
fn requires_fixed_c_abi(view: View<'_>) -> bool {
    let Some(rec) = sig_rec(view, view.head.sig) else {
        return true;
    };
    if (rec.bits & SigRec::VARIADIC) != 0 || (view.head.attrs & FnAttrs::NAKED) != 0 {
        return true;
    }
    if Conv::from_byte(rec.conv) != Some(Conv::C) {
        return true;
    }
    let (params, _) = sig_slices(view, view.head.sig);
    for param in params {
        if ParamKind::from_byte(param.kind) == Some(ParamKind::Byval) {
            return true;
        }
    }
    false
}

/// Safely reads `(params, rets)` slices for signature `sig_word` in `view`.
fn sig_slices<'a>(view: View<'a>, sig_word: u32) -> (&'a [ParamRec], &'a [ParamRec]) {
    let Some(rec) = sig_rec(view, sig_word) else {
        return (&[], &[]);
    };
    let Some(first) = usize::try_from(rec.first).ok() else {
        return (&[], &[]);
    };
    let n_params = usize::from(rec.params);
    let n_rets = usize::from(rec.rets);
    let Some(params_end) = first.checked_add(n_params) else {
        return (&[], &[]);
    };
    let Some(rets_end) = params_end.checked_add(n_rets) else {
        return (&[], &[]);
    };
    let params = view.sig_params.get(first..params_end).unwrap_or(&[]);
    let rets = view.sig_params.get(params_end..rets_end).unwrap_or(&[]);
    (params, rets)
}

/// Safely reads the `ParamFactsRec` attached to `param`, if present.
fn param_facts<'a>(view: View<'a>, param: &ParamRec) -> Option<&'a ParamFactsRec> {
    let row = param.facts.checked_sub(1)?;
    let idx = usize::try_from(row).ok()?;
    view.param_facts.get(idx)
}

/// Safely reads compound type member `u16` types for `ty` in `view`.
fn compound_members<'a>(view: View<'a>, ty: Ty) -> &'a [u16] {
    let Some(row) = ty.compound_row() else {
        return &[];
    };
    let Some(row_idx) = usize::try_from(row).ok() else {
        return &[];
    };
    let Some(rec) = view.compounds.get(row_idx) else {
        return &[];
    };
    let Some(first) = usize::try_from(rec.first).ok() else {
        return &[];
    };
    let Some(len) = usize::try_from(rec.len).ok() else {
        return &[];
    };
    let Some(end) = first.checked_add(len) else {
        return &[];
    };
    view.compound_tys.get(first..end).unwrap_or(&[])
}

/// Returns `true` if `ty` lives in the AArch64 FP/NEON register bank (`v0..v31`).
#[inline]
const fn is_fp_or_vec(ty: Ty) -> bool {
    match super::soft_fp_abi::scalar_soft_width(ty) {
        Some(_) => true,
        None => ty.is_float() || ty.is_vector(),
    }
}

/// Returns the byte size and alignment step (8 or 16) for a spilled argument of type `ty`.
#[inline]
const fn stack_arg_step(ty: Ty) -> u32 {
    use super::soft_fp_abi::{FpAbiTarget, RegWidth, scalar_soft_width};
    let standard = FpAbiTarget::Aapcs64 { apple: false };
    match scalar_soft_width(ty) {
        Some(RegWidth::Bits16) => return standard.stack_slot(2),
        Some(RegWidth::Bits128) => return standard.stack_slot(16),
        Some(RegWidth::Bits32 | RegWidth::Bits64) | None => {}
    }
    if ty.bits(64) > 64 || (ty.is_vector() && ty.lane().0 == Ty::I1.0) {
        16
    } else {
        8
    }
}

/// Aligns `off` upward to a power-of-two `align` without overflowing.
#[inline]
const fn align_up(off: u32, align: u32) -> u32 {
    if align <= 1 {
        return off;
    }
    let mask = align - 1;
    off.saturating_add(mask) & !mask
}

/// Looks up whether `param_index` is pinned to a fixed GPR.
fn find_pinned_reg(pinned: &[PinnedReg], param_index: u16) -> Option<u8> {
    for entry in pinned {
        if entry.param_index == param_index {
            return Some(entry.reg);
        }
    }
    None
}

/// Allocate an entire argument or exhaust the bank. Standard AAPCS64
/// aligns pairs to even registers, while Apple and InternalFast pack them.
pub(super) fn take_arg_gpr(
    next: &mut u8, cap: u8, ty: Ty, even_pair: bool,
) -> Option<(u8, Option<u8>)> {
    if *next > cap || cap > MAX_HW_FAST_GPR_ARGS {
        return None;
    }
    let pair = ty == Ty::I128;
    let first = if pair && even_pair { *next + (*next & 1) } else { *next };
    let end = first + if pair { 2 } else { 1 };
    if end > cap {
        *next = cap;
        return None;
    }
    let first = usize::from(first);
    let lo = *INTERNAL_FAST_GPR_ARGS.get(first)?;
    let hi = if pair { Some(*INTERNAL_FAST_GPR_ARGS.get(first + 1)?) } else { None };
    *next = end;
    Some((lo, hi))
}

/// Fills the plan's parameter and return slots, returning the stack and sret savings.
fn assign_slots(
    view: View<'_>,
    plan: &mut CustomCallPlan,
    max_fast_gpr: u8,
    max_fast_fp: u8,
    max_fast_ret: u8,
) -> (usize, usize) using alloc: Alloc<'_> {
    let conv = plan.conv;
    let pinned = &plan.pinned_globals;
    let (params, rets) = sig_slices(view, view.head.sig);

    // Cold calls use C argument locations and the selector's full return banks.
    let fast = matches!(conv, CallConvKind::InternalFast | CallConvKind::PinnedScc);
    let (gpr_cap, fp_cap, ret_gpr_cap, ret_fp_cap) = match conv {
        CallConvKind::CAbi => (
            C_ABI_MAX_GPR_ARGS,
            C_ABI_MAX_FP_ARGS,
            C_ABI_MAX_GPR_RETS,
            C_ABI_MAX_FP_RETS,
        ),
        CallConvKind::ColdPreserveAll => (
            C_ABI_MAX_GPR_ARGS,
            C_ABI_MAX_FP_ARGS,
            MAX_HW_FAST_RETS,
            MAX_HW_FAST_RETS,
        ),
        CallConvKind::InternalFast | CallConvKind::PinnedScc => {
            (max_fast_gpr, max_fast_fp, max_fast_ret, max_fast_ret)
        }
    };

    // Baseline AAPCS64 stack-arg count for exact `stack_args_eliminated` accounting.
    let c_abi_stack_args = count_c_abi_stack_args(params);

    // Check if an explicit `ParamKind::Sret` parameter can be promoted to multi-register returns.
    let promoted_sret_words = if fast && rets.is_empty() {
        find_promotable_sret_words(view, params, ret_gpr_cap)
    } else {
        None
    };

    let param_slots = &mut plan.param_slots;
    param_slots.reserve_exact(params.len());
    let mut next_gpr = 0u8;
    let mut next_fp = 0u8;
    let mut stack_off = 0u32;
    let mut custom_stack_args = 0usize;

    for (p_idx, param) in params.iter().enumerate() {
        let kind = ParamKind::from_byte(param.kind).unwrap_or(ParamKind::Value);
        if kind == ParamKind::Sret {
            if promoted_sret_words.is_some() {
                // Promoted to direct return registers; keep slot marker out of arg GPRs.
                continue;
            }
            param_slots.push(ArgSlot::Gpr(A64_SRET_REG));
            continue;
        }

        if let Some(pinned_reg) = u16::try_from(p_idx).ok().and_then(|p| find_pinned_reg(pinned, p)) {
            param_slots.push(ArgSlot::Gpr(pinned_reg));
            continue;
        }

        let ty = Ty(param.ty);
        let use_fp = kind == ParamKind::Value && is_fp_or_vec(ty);
        if use_fp {
            let reg = if next_fp < fp_cap {
                INTERNAL_FAST_FP_ARGS.get(usize::from(next_fp)).copied()
            } else {
                None
            };
            if let Some(fp_reg) = reg {
                param_slots.push(ArgSlot::Fp(fp_reg));
                next_fp += 1;
            } else {
                let step = stack_arg_step(ty);
                stack_off = align_up(stack_off, step);
                param_slots.push(ArgSlot::StackOff(stack_off));
                stack_off = stack_off.saturating_add(step);
                custom_stack_args += 1;
            }
        } else if let Some((gpr_reg, _)) = take_arg_gpr(&mut next_gpr, gpr_cap, ty, !fast) {
            param_slots.push(ArgSlot::Gpr(gpr_reg));
        } else {
            let step = stack_arg_step(ty);
            stack_off = align_up(stack_off, step);
            param_slots.push(ArgSlot::StackOff(stack_off));
            stack_off = stack_off.saturating_add(step);
            custom_stack_args += 1;
        }
    }

    let stack_saved = if conv == CallConvKind::CAbi {
        0
    } else {
        c_abi_stack_args.saturating_sub(custom_stack_args)
    };

    // Assign return slots (expanding compound return types into their scalar/vector members).
    let return_slots = &mut plan.return_slots;
    return_slots.reserve_exact(rets.len().max(usize::from(promoted_sret_words.unwrap_or(0))));
    let mut sret_eliminated = 0usize;

    if view.try_sig(blaze_lir::func::SigId(view.head.sig)).is_some_and(|sig| sig.is_blaze_result()) {
        if rets.len() == 2 {
            return_slots.push(ArgSlot::Gpr(0));
        }
        return_slots.push(ArgSlot::Carry);
    } else if let Some(words) = promoted_sret_words {
        for r in 0..words {
            return_slots.push(ArgSlot::Gpr(r));
        }
        sret_eliminated = 1;
    } else {
        let mut ret_gpr = 0u8;
        let mut ret_fp = 0u8;
        let mut ret_stack = 0u32;
        let mut total_ret_gprs = 0u8;
        let mut total_ret_fps = 0u8;
        let mut custom_ret_spilled = false;

        for ret in rets {
            let ty = Ty(ret.ty);
            if ty.form() == Form::Compound {
                for &member_bits in compound_members(view, ty) {
                    push_return_slot(
                        Ty(member_bits),
                        ret_gpr_cap,
                        ret_fp_cap,
                        &mut ret_gpr,
                        &mut ret_fp,
                        &mut ret_stack,
                        &mut total_ret_gprs,
                        &mut total_ret_fps,
                        &mut custom_ret_spilled,
                        return_slots,
                    );
                }
            } else {
                push_return_slot(
                    ty,
                    ret_gpr_cap,
                    ret_fp_cap,
                    &mut ret_gpr,
                    &mut ret_fp,
                    &mut ret_stack,
                    &mut total_ret_gprs,
                    &mut total_ret_fps,
                    &mut custom_ret_spilled,
                    return_slots,
                );
            }
        }

        let c_abi_needed_sret =
            total_ret_gprs > C_ABI_MAX_GPR_RETS || total_ret_fps > C_ABI_MAX_FP_RETS;
        if fast && c_abi_needed_sret && !custom_ret_spilled {
            sret_eliminated = 1;
        }
    }

    (stack_saved, sret_eliminated)
}

/// Counts how many parameters in `params` spill to the stack under AAPCS64 C ABI.
fn count_c_abi_stack_args(params: &[ParamRec]) -> usize {
    let mut gpr = 0u8;
    let mut fp = 0u8;
    let mut spilled = 0usize;
    for param in params {
        let kind = ParamKind::from_byte(param.kind).unwrap_or(ParamKind::Value);
        if kind == ParamKind::Sret {
            continue;
        }
        let ty = Ty(param.ty);
        if kind == ParamKind::Value && is_fp_or_vec(ty) {
            if fp < C_ABI_MAX_FP_ARGS {
                fp += 1;
            } else {
                spilled += 1;
            }
        } else if take_arg_gpr(&mut gpr, C_ABI_MAX_GPR_ARGS, ty, true).is_none() {
            spilled += 1;
        }
    }
    spilled
}

/// If `params` contains an `Sret` parameter whose pointee size is known and fits within
/// `ret_gpr_cap` 8-byte GPR return registers, returns the number of return registers.
fn find_promotable_sret_words(view: View<'_>, params: &[ParamRec], ret_gpr_cap: u8) -> Option<u8> {
    for param in params {
        if ParamKind::from_byte(param.kind) != Some(ParamKind::Sret) {
            continue;
        }
        let facts = param_facts(view, param)?;
        if facts.size == 0 {
            return None;
        }
        let words = 1 + (facts.size - 1) / 8;
        let words_u8 = u8::try_from(words).ok()?;
        if words_u8 > C_ABI_MAX_GPR_RETS && words_u8 <= ret_gpr_cap {
            return Some(words_u8);
        }
        return None;
    }
    None
}

/// Appends one scalar/vector return value's [`ArgSlot`] and updates return counters.
fn push_return_slot(
    ty: Ty,
    ret_gpr_cap: u8,
    ret_fp_cap: u8,
    ret_gpr: &mut u8,
    ret_fp: &mut u8,
    ret_stack: &mut u32,
    total_ret_gprs: &mut u8,
    total_ret_fps: &mut u8,
    spilled: &mut bool,
    out: &mut cap::Vec<ArgSlot>,
) using alloc: Alloc<'_> {
    if is_fp_or_vec(ty) {
        *total_ret_fps = total_ret_fps.saturating_add(1);
        if *ret_fp < ret_fp_cap {
            out.push(ArgSlot::Fp(*ret_fp));
            *ret_fp += 1;
        } else {
            let step = stack_arg_step(ty);
            *ret_stack = align_up(*ret_stack, step);
            out.push(ArgSlot::StackOff(*ret_stack));
            *ret_stack = ret_stack.saturating_add(step);
            *spilled = true;
        }
    } else {
        let words = if ty == Ty::I128 { 2 } else { 1 };
        *total_ret_gprs = total_ret_gprs.saturating_add(words);
        if ret_gpr_cap - *ret_gpr >= words {
            for _ in 0..words {
                out.push(ArgSlot::Gpr(*ret_gpr));
                *ret_gpr += 1;
            }
        } else {
            *ret_gpr = ret_gpr_cap;
            let step = stack_arg_step(ty);
            *ret_stack = align_up(*ret_stack, step);
            out.push(ArgSlot::StackOff(*ret_stack));
            *ret_stack = ret_stack.saturating_add(step);
            *spilled = true;
        }
    }
}

/// Computes `preserved_regs` for `conv`, stripping any register carrying a return value.
fn compute_preserved_regs(conv: CallConvKind, return_slots: &[ArgSlot]) -> RegSet {
    let mut preserved = match conv {
        CallConvKind::ColdPreserveAll => COLD_PRESERVE_ALL_BASE,
        CallConvKind::CAbi | CallConvKind::InternalFast | CallConvKind::PinnedScc => {
            C_ABI_PRESERVED
        }
    };
    for &slot in return_slots {
        match slot {
            ArgSlot::Gpr(r) if r < 32 => {
                preserved = preserved.without(Reg(r));
            }
            ArgSlot::Fp(r) if r < 32 => {
                preserved = preserved.without(Reg(32 + r));
            }
            ArgSlot::Gpr(_) | ArgSlot::Fp(_) | ArgSlot::StackOff(_) | ArgSlot::Carry => {}
        }
    }
    preserved
}

/// Aggregates `caller_live_pressure_gprs` across `callers` and returns a stably sorted
/// `scratch_gpr_order` with caller-untouched registers first and caller-hot registers last,
/// along with the count of hot GPRs demoted behind untouched registers.
fn compute_gpr_avoidance_order(fns: &[AbiFnInput<'_>], callers: &[usize]) -> ([u8; 16], usize) {
    let mut pressure = [0u32; 16];
    for &caller_idx in callers {
        let Some(caller) = fns.get(caller_idx) else {
            continue;
        };
        let live = caller.caller_live_pressure_gprs;
        if live.is_empty() {
            continue;
        }
        for (&reg, cnt) in DEFAULT_SCRATCH_GPR_ORDER.iter().zip(pressure.iter_mut()) {
            if live.contains(Reg(reg)) {
                *cnt = cnt.saturating_add(1);
            }
        }
    }

    let mut indices: [usize; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
    // Deterministic stable insertion sort by ascending caller live pressure.
    for i in 1..16 {
        let key = indices.get(i).copied().unwrap_or(0);
        let key_p = pressure.get(key).copied().unwrap_or(0);
        let mut j = i;
        while j > 0 {
            let prev = indices.get(j - 1).copied().unwrap_or(0);
            let prev_p = pressure.get(prev).copied().unwrap_or(0);
            if prev_p > key_p {
                if let Some(dst) = indices.get_mut(j) {
                    *dst = prev;
                }
                j -= 1;
            } else {
                break;
            }
        }
        if let Some(dst) = indices.get_mut(j) {
            *dst = key;
        }
    }

    let mut order = DEFAULT_SCRATCH_GPR_ORDER;
    let mut has_untouched = false;
    let mut hot_count = 0usize;
    for (out_idx, &src_idx) in indices.iter().enumerate() {
        let reg = DEFAULT_SCRATCH_GPR_ORDER.get(src_idx).copied().unwrap_or(0);
        if let Some(dst) = order.get_mut(out_idx) {
            *dst = reg;
        }
        let p = pressure.get(src_idx).copied().unwrap_or(0);
        if p == 0 {
            has_untouched = true;
        } else {
            hot_count += 1;
        }
    }
    let avoided = if has_untouched { hot_count } else { 0 };
    (order, avoided)
}

/// Aggregates `caller_live_pressure_fps` across `callers` and returns a stably sorted
/// `scratch_fp_order` with caller-untouched NEON registers first and caller-hot registers last,
/// along with the count of hot FP registers demoted behind untouched registers.
fn compute_fp_avoidance_order(fns: &[AbiFnInput<'_>], callers: &[usize]) -> ([u8; 24], usize) {
    let mut pressure = [0u32; 24];
    for &caller_idx in callers {
        let Some(caller) = fns.get(caller_idx) else {
            continue;
        };
        let live = caller.caller_live_pressure_fps;
        if live.is_empty() {
            continue;
        }
        for (&reg, cnt) in DEFAULT_SCRATCH_FP_ORDER.iter().zip(pressure.iter_mut()) {
            if live.contains(Reg(32 + reg)) {
                *cnt = cnt.saturating_add(1);
            }
        }
    }

    let mut indices: [usize; 24] = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    ];
    for i in 1..24 {
        let key = indices.get(i).copied().unwrap_or(0);
        let key_p = pressure.get(key).copied().unwrap_or(0);
        let mut j = i;
        while j > 0 {
            let prev = indices.get(j - 1).copied().unwrap_or(0);
            let prev_p = pressure.get(prev).copied().unwrap_or(0);
            if prev_p > key_p {
                if let Some(dst) = indices.get_mut(j) {
                    *dst = prev;
                }
                j -= 1;
            } else {
                break;
            }
        }
        if let Some(dst) = indices.get_mut(j) {
            *dst = key;
        }
    }

    let mut order = DEFAULT_SCRATCH_FP_ORDER;
    let mut has_untouched = false;
    let mut hot_count = 0usize;
    for (out_idx, &src_idx) in indices.iter().enumerate() {
        let reg = DEFAULT_SCRATCH_FP_ORDER.get(src_idx).copied().unwrap_or(0);
        if let Some(dst) = order.get_mut(out_idx) {
            *dst = reg;
        }
        let p = pressure.get(src_idx).copied().unwrap_or(0);
        if p == 0 {
            has_untouched = true;
        } else {
            hot_count += 1;
        }
    }
    let avoided = if has_untouched { hot_count } else { 0 };
    (order, avoided)
}

/// Decoded direct call site within a caller's LIR `View`.
#[derive(Clone, Copy)]
struct DirectCallSite<'a> {
    args: &'a [u32],
    place: u32,
}

/// Extracts `(entry_param_start, entry_param_end)` instruction index range of `Block(0)`.
fn entry_param_range(view: View<'_>) -> (usize, usize) {
    let Some(&start_u32) = view.block_starts.first() else {
        return (0, 0);
    };
    let Ok(start) = usize::try_from(start_u32) else {
        return (0, 0);
    };
    let end = view
        .block_starts
        .get(1)
        .copied()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(view.ops.len())
        .min(view.ops.len());
    let mut cur = start;
    while cur < end {
        if view.ops.get(cur).copied().and_then(Op::from_byte) == Some(Op::Param) {
            cur += 1;
        } else {
            break;
        }
    }
    (start, cur)
}

/// Extracts a direct `Op::Call`, `Op::Invoke`, or `Op::TailCall` instruction's target `place`
/// and argument value slice without unchecked indexing.
fn decode_direct_call<'a>(view: View<'a>, inst: usize) -> Option<DirectCallSite<'a>> {
    let op = view.ops.get(inst).copied().and_then(Op::from_byte)?;
    let args_off = if op == Op::Call || op == Op::TailCall {
        2usize
    } else if op == Op::Invoke {
        4usize
    } else {
        return None;
    };
    let base = view.data.get(inst).copied().and_then(|v| usize::try_from(v).ok())?;
    let ref_word = view.extra.get(base).copied()?;
    let ref_idx = usize::try_from(ref_word).ok()?;
    let ref_rec = view.refs.get(ref_idx)?;
    if RefKind::from_word(ref_rec.kind) != Some(RefKind::Func) {
        return None;
    }
    let argc_pos = base.checked_add(args_off)?;
    let argc_u32 = view.extra.get(argc_pos).copied()?;
    let argc = usize::try_from(argc_u32).ok()?;
    let args_start = argc_pos.checked_add(1)?;
    let args_end = args_start.checked_add(argc)?;
    let args = view.extra.get(args_start..args_end)?;
    Some(DirectCallSite { place: ref_rec.place, args })
}

/// Checks if `param` is a plain `Ty::PTR` value parameter eligible for SCC register pinning.
#[inline]
fn is_pinnable_ptr_param(param: &ParamRec) -> bool {
    ParamKind::from_byte(param.kind) == Some(ParamKind::Value) && Ty(param.ty) == Ty::PTR
}

/// A caller-local range of arguments that agree across every call to a target.
/// A missing argument permanently shortens the common prefix. Disagreement at
/// one position leaves the other positions eligible.
#[derive(Clone, Copy)]
struct CommonArgs {
    start: usize,
    len: usize,
}

impl CommonArgs {
    fn merge<'id, A: Allocator>(
        group: &mut Option<Self>,
        args: &[u32],
        words: &mut cap::BrandedVec<'id, Option<u32>>,
        balloc: &BrandedAlloc<'id, A>,
    ) {
        if let Some(range) = group {
            range.len = range.len.min(args.len());
            let Some(prefix) = words.get_mut(range.start..).and_then(|tail| tail.get_mut(..range.len)) else {
                range.len = 0;
                return;
            };
            for (word, &arg) in prefix.iter_mut().zip(args) {
                if *word != Some(arg) {
                    *word = None;
                }
            }
        } else {
            *group = Some(Self { start: words.len(), len: args.len() });
            for &arg in args {
                words.push(balloc, Some(arg));
            }
        }
    }

    fn source(
        self,
        words: &[Option<u32>],
        param: u16,
        entry: (usize, usize),
        params: &[ParamRec],
    ) -> Option<usize> {
        let args = words.get(self.start..)?.get(..self.len)?;
        let word = args.get(usize::from(param)).copied().flatten()?;
        let arg = usize::try_from(word).ok()?;
        let idx = arg.checked_sub(entry.0)?;
        (arg < entry.1 && u16::try_from(idx).is_ok() && is_pinnable_ptr_param(params.get(idx)?))
            .then_some(idx)
    }
}

/// An invalid value index cannot compare equal to any declared parameter type.
fn call_arg_types<'a>(tys: &'a [u16], args: &'a [u32]) -> impl Iterator<Item = Option<u16>> + 'a {
    args.iter().map(move |&arg| tys.get(usize::try_from(arg).ok()?).copied())
}

/// Unknown place numbering makes the entire caller use signature matching.
/// Collapse equal signatures once, even when many callees share one signature.
fn group_by_signature<'a, 'id, A: Allocator>(
    view: View<'a>,
    sites: &mut [DirectCallSite<'a>],
    groups: &mut cap::BrandedVec<'id, (&'a [u32], Option<CommonArgs>)>,
    words: &mut cap::BrandedVec<'id, Option<u32>>,
    balloc: &BrandedAlloc<'id, A>,
) {
    sites.sort_unstable_by(|a, b| call_arg_types(view.tys, a.args).cmp(call_arg_types(view.tys, b.args)));
    for site in sites {
        let same = groups.last().is_some_and(|(args, _)| {
            call_arg_types(view.tys, args).eq(call_arg_types(view.tys, site.args))
        });
        if !same {
            groups.push(balloc, (site.args, None));
        }
        if let Some((_, group)) = groups.last_mut() {
            CommonArgs::merge(group, site.args, words, balloc);
        }
    }
}

/// One indexed `(fn_idx, param_index)` candidate node for SCC register pinning.
#[derive(Clone, Copy)]
struct ParamNode {
    fn_idx: usize,
    param_index: u16,
}

/// Iterative union-find over parameter candidate nodes (zero recursion).
fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    let mut root = x;
    for _ in 0..parent.len() {
        let p = parent.get(root).copied().unwrap_or(root);
        if p == root {
            break;
        }
        root = p;
    }
    for _ in 0..parent.len() {
        let p = parent.get(x).copied().unwrap_or(root);
        if p == root {
            break;
        }
        if let Some(slot) = parent.get_mut(x) {
            *slot = root;
        }
        x = p;
    }
    root
}

/// Merges two union-find sets deterministically by smaller root index.
fn uf_union(parent: &mut [usize], a: usize, b: usize) {
    let ra = uf_find(parent, a);
    let rb = uf_find(parent, b);
    if ra == rb {
        return;
    }
    if ra < rb {
        if let Some(slot) = parent.get_mut(rb) {
            *slot = ra;
        }
    } else if let Some(slot) = parent.get_mut(ra) {
        *slot = rb;
    }
}

/// Bit-packed per-node and per-component boolean flags for [`compute_scc_pinned_params`].
#[derive(Clone, Copy)]
struct PinFlags(u8);

impl PinFlags {
    const VALID: u8 = 1 << 0;
    const HAS_SCC_OR_CHAIN_EDGE: u8 = 1 << 1;
    const NODE_IN_CYCLE: u8 = 1 << 2;
    const COMP_HAS_EDGE: u8 = 1 << 3;
    const COMP_IN_CYCLE: u8 = 1 << 4;
    const COMP_CONFLICT: u8 = 1 << 5;

    #[inline]
    const fn has(self, bit: u8) -> bool {
        (self.0 & bit) != 0
    }

    #[inline]
    fn set(&mut self, bit: u8) {
        self.0 |= bit;
    }

    #[inline]
    fn clear(&mut self, bit: u8) {
        self.0 &= !bit;
    }
}

blaze_own::soa! {
    unmanaged
    #[derive(Clone, Copy)]
    struct PinNodeRow, PinNodeSoa, PinNodeRef {
        parent: usize => parents / parents_mut,
        comp_root: usize => comp_roots / comp_roots_mut,
        flags: PinFlags => flags / flags_mut,
    }
}

/// Rule 5: Detects invariant `Ty::PTR` parameters passed unchanged across internal SCCs and call
/// chains and assigns dedicated callee-preserved registers from [`PINNED_SCC_GPRS`].
///
/// Returns the total number of `(function, param)` pairs pinned.
fn compute_scc_pinned_params(
    fns: &[AbiFnInput<'_>],
    fn_scc: &[usize],
    plans: &mut [CustomCallPlan],
    alloc: Alloc<'_>,
) -> usize {
    let n = fns.len();
    BrandedAlloc::scope(alloc, |balloc| {
    use cap::BrandedVec;
    let mut fn_node_base = LinearGuard::new(BrandedVec::with_capacity_in(balloc, n + 1), |v| v.free(balloc));
    let mut nodes = LinearGuard::new(
        BrandedVec::with_capacity_in(balloc, n.saturating_mul(2)),
        |v| v.free(balloc),
    );
    fn_node_base.push(balloc, 0usize);

    for (fn_idx, input) in fns.iter().enumerate() {
        let eligible = plans.get(fn_idx).is_some_and(|plan| plan.conv == CallConvKind::InternalFast);
        if eligible {
            let (params, _) = sig_slices(input.view, input.view.head.sig);
            for (p_idx, param) in params.iter().enumerate() {
                if !is_pinnable_ptr_param(param) {
                    continue;
                }
                if let Ok(p_u16) = u16::try_from(p_idx) {
                    nodes.push(balloc, ParamNode { fn_idx, param_index: p_u16 });
                }
            }
        }
        fn_node_base.push(balloc, nodes.len());
    }

    let node_count = nodes.len();
    if node_count == 0 {
        return 0;
    }

    // Single-slab per-node table: union-find parent, normalized root, and 6 packed boolean flags.
    let mut pin_nodes = LinearGuard::new(
        PinNodeSoa::from_elem_in(
            balloc,
            PinNodeRow { parent: 0, comp_root: 0, flags: PinFlags(PinFlags::VALID) },
            node_count,
        ),
        |v| v.free(balloc),
    );
    let (parents, comp_roots, flags) = pin_nodes.columns_mut();
    for (i, slot) in parents.iter_mut().enumerate() {
        *slot = i;
    }

    // Visit each caller once. Edges remain provisional until both endpoints
    // have passed validation for *all* callers. Union by minimum node ID
    // makes the final roots independent of edge discovery order.
    let mut edges = LinearGuard::new(
        BrandedVec::with_capacity_in(balloc, node_count.saturating_mul(2)),
        |v| v.free(balloc),
    );
    let mut stamp = LinearGuard::new(BrandedVec::from_elem_in(balloc, 0usize, n), |v| v.free(balloc));
    let mut by_place = LinearGuard::new(BrandedVec::from_elem_in(balloc, None, n), |v| v.free(balloc));
    let mut targets = LinearGuard::new(BrandedVec::new(), |v| v.free(balloc));
    let mut external = LinearGuard::new(BrandedVec::new(), |v| v.free(balloc));
    let mut sites = LinearGuard::new(BrandedVec::new(), |v| v.free(balloc));
    let mut groups = LinearGuard::new(BrandedVec::new(), |v| v.free(balloc));
    let mut words = LinearGuard::new(BrandedVec::new(), |v| v.free(balloc));
    let mut source_nodes = LinearGuard::new(BrandedVec::new(), |v| v.free(balloc));
    let node_range = |index: usize| {
        let &[start, end] = fn_node_base.get(index..)?.first_chunk::<2>()?;
        Some(start..end)
    };

    for (caller, input) in fns.iter().enumerate() {
        targets.clear();
        external.clear();
        for &callee in input.direct_callees {
            if callee >= n {
                // Non-module places still count for the caller-wide membership test.
                external.push(balloc, callee);
            } else {
                let Some(seen) = stamp.get_mut(callee) else { return 0 };
                if *seen != caller + 1 {
                    *seen = caller + 1;
                    let Some(group) = by_place.get_mut(callee) else { return 0 };
                    *group = None;
                    let Some(range) = node_range(callee) else { return 0 };
                    if !range.is_empty() {
                        targets.push(balloc, callee);
                    }
                }
            }
        }
        if targets.is_empty() {
            continue;
        }
        external.sort_unstable();
        sites.clear();
        groups.clear();
        words.clear();
        let view = input.view;
        let mut direct = true;
        for inst in 0..view.ops.len() {
            if let Some(site) = decode_direct_call(view, inst) {
                direct &= usize::try_from(site.place).is_ok_and(|p| {
                    if p < n { stamp.get(p).copied() == Some(caller + 1) } else { external.binary_search(&p).is_ok() }
                });
                sites.push(balloc, site);
            }
        }
        if direct {
            for site in sites.iter() {
                if let Ok(p) = usize::try_from(site.place) {
                    if let Some(group) = by_place.get_mut(p) {
                        CommonArgs::merge(group, site.args, &mut words, balloc);
                    }
                }
            }
        } else {
            group_by_signature(view, &mut sites, &mut groups, &mut words, balloc);
        }

        let entry = entry_param_range(view);
        let (params, _) = sig_slices(view, view.head.sig);
        source_nodes.clear();
        source_nodes.resize(balloc, params.len(), node_count);
        let Some(caller_nodes) = node_range(caller) else { return 0 };
        for id in caller_nodes {
            let Some(node) = nodes.get(id) else { return 0 };
            let Some(slot) = source_nodes.get_mut(usize::from(node.param_index)) else { return 0 };
            *slot = id;
        }
        for &callee in targets.iter() {
            let common = if direct {
                by_place.get(callee).copied().flatten()
            } else {
                let Some(target) = fns.get(callee).map(|input| input.view) else { return 0 };
                let (expected, _) = sig_slices(target, target.head.sig);
                let found = groups.binary_search_by(|(args, _)| {
                    call_arg_types(view.tys, args).cmp(expected.iter().map(|p| Some(p.ty)))
                });
                match found {
                    Ok(i) => groups.get(i).and_then(|group| group.1),
                    Err(_) => None,
                }
            };
            let Some(callee_nodes) = node_range(callee) else { return 0 };
            for dst in callee_nodes {
                let Some(node) = nodes.get(dst) else { return 0 };
                let Some(src) = common.and_then(|g| g.source(&words, node.param_index, entry, params)) else {
                    let Some(flag) = flags.get_mut(dst) else { return 0 };
                    flag.clear(PinFlags::VALID);
                    continue;
                };
                let Some(&src_node) = source_nodes.get(src) else { return 0 };
                if src_node != node_count {
                    edges.push(balloc, (src_node, dst));
                }
            }
        }
    }

    // Union all valid internal pass-through edges into equivalence classes.
    for &(src_node, dst_node) in edges.iter() {
        let src_ok = flags.get(src_node).is_some_and(|f| f.has(PinFlags::VALID));
        let dst_ok = flags.get(dst_node).is_some_and(|f| f.has(PinFlags::VALID));
        if src_ok && dst_ok {
            // Each endpoint already identifies its function. Only valid edges need SCC membership.
            let Some(src) = nodes.get(src_node) else { return 0 };
            let Some(dst) = nodes.get(dst_node) else { return 0 };
            let Some((from, to)) = fn_scc.get(src.fn_idx).zip(fn_scc.get(dst.fn_idx)) else { return 0 };
            let same_scc = from == to;
            uf_union(parents, src_node, dst_node);
            if let Some(f) = flags.get_mut(src_node) {
                f.set(PinFlags::HAS_SCC_OR_CHAIN_EDGE);
                if same_scc {
                    f.set(PinFlags::NODE_IN_CYCLE);
                }
            }
            if let Some(f) = flags.get_mut(dst_node) {
                f.set(PinFlags::HAS_SCC_OR_CHAIN_EDGE);
                if same_scc {
                    f.set(PinFlags::NODE_IN_CYCLE);
                }
            }
        }
    }

    // Normalize component roots and check per-component eligibility (must have >= 1 internal
    // pass-through edge and must not map two different parameters of the same function to one reg).
    for node_id in 0..node_count {
        let root = uf_find(parents, node_id);
        if let Some(dst) = comp_roots.get_mut(node_id) {
            *dst = root;
        }
        let node_flags = flags.get(node_id).copied().unwrap_or(PinFlags(0));
        if let Some(rf) = flags.get_mut(root) {
            if node_flags.has(PinFlags::HAS_SCC_OR_CHAIN_EDGE) {
                rf.set(PinFlags::COMP_HAS_EDGE);
            }
            if node_flags.has(PinFlags::NODE_IN_CYCLE) {
                rf.set(PinFlags::COMP_IN_CYCLE);
            }
        }
    }

    // Nodes are grouped by function, so a repeated stamp means two parameters of the
    // same function share a component. Union-find is finished, freeing its parent column.
    let seen_fn_for_root = parents;
    seen_fn_for_root.fill(0);
    for (&root, node) in comp_roots.iter().zip(nodes.iter()) {
        if let Some(seen) = seen_fn_for_root.get_mut(root) {
            let stamp = node.fn_idx + 1;
            if *seen == stamp {
                if let Some(rf) = flags.get_mut(root) {
                    rf.set(PinFlags::COMP_CONFLICT);
                }
            }
            *seen = stamp;
        }
    }

    // Reuse both columns for intrusive lists. Prepending in reverse preserves node order.
    let comp_head = seen_fn_for_root;
    comp_head.fill(node_count);
    let comp_next = comp_roots;
    for (id, link) in comp_next.iter_mut().enumerate().rev() {
        if let Some(head) = comp_head.get_mut(*link) {
            *link = *head;
            *head = id;
        }
    }

    // Assign pinned registers deterministically, prioritizing cyclic
    // SCC components first and then acyclic pass-through call chains.
    let mut fn_used_mask = LinearGuard::new(BrandedVec::from_elem_in(balloc, 0u8, n), |v| v.free(balloc));

    let mut total_pinned = 0usize;
    for want_cycle in [true, false] {
        for root in 0..node_count {
            if comp_head.get(root).copied() != Some(root) {
                continue;
            }
            let rf = flags.get(root).copied().unwrap_or(PinFlags(0));
            if !rf.has(PinFlags::COMP_HAS_EDGE)
                || rf.has(PinFlags::COMP_CONFLICT)
                || rf.has(PinFlags::COMP_IN_CYCLE) != want_cycle
            {
                continue;
            }

            // Union always keeps the smallest node as root, hence it heads the list.
            let members = core::iter::successors(Some(root), |&id| {
                comp_next.get(id).copied().filter(|&next| next < node_count)
            })
            .filter_map(|id| nodes.get(id));

            // Union of pinned-slot masks already consumed by any function in this component.
            let mut blocked_mask = 0u8;
            for node in members.clone() {
                if let Some(&used) = fn_used_mask.get(node.fn_idx) {
                    blocked_mask |= used;
                }
            }

            // Choose first available register in `PINNED_SCC_GPRS`.
            let mut chosen: Option<(u8, u8)> = None;
            for (slot_bit, &reg) in PINNED_SCC_GPRS.iter().enumerate() {
                let bit = 1u8.checked_shl(u32::try_from(slot_bit).unwrap_or(8)).unwrap_or(0);
                if bit != 0 && (blocked_mask & bit) == 0 {
                    chosen = Some((bit, reg));
                    break;
                }
            }
            let Some((bit, reg)) = chosen else {
                continue;
            };

            for node in members {
                if let Some(used) = fn_used_mask.get_mut(node.fn_idx) {
                    *used |= bit;
                }
                if let Some(plan) = plans.get_mut(node.fn_idx) {
                    with alloc = alloc {
                        plan.pinned_globals.push(PinnedReg { param_index: node.param_index, reg });
                    }
                    total_pinned += 1;
                }
            }
        }
    }

    for plan in plans.iter_mut() {
        plan.pinned_globals.sort_unstable_by_key(|p| p.param_index);
    }

    total_pinned
    })
}

#[cfg(test)]
mod tests {
    use blaze_lir::{
        Flags, Ty,
        builder::{Builder, Facts, Full, MemAttrs, Param, Variadic},
        func::{BlockKind, Conv, Ext, FnAttrs, Func, ParamKind, RefKind},
        lto::SccOrder,
    };
    use blaze_own::{Alloc, DropWith, LinearGuard, cap};
    use blaze_tier::{CallClobbers, Reg, RegSet};

    use super::{
        A64_SRET_REG, AbiFnInput, ArgSlot, C_ABI_PRESERVED, CallConvKind, INTERNAL_FAST_FP_ARGS,
        INTERNAL_FAST_GPR_ARGS, INTERNAL_FAST_MAX_GPR_RETS, PinnedReg, ZeroAbiOpts,
        assign_scc_ids, cold_preserve_save_set, count_sig_arg_classes, is_internal_fast_eligible,
        plan_call_clobbers, plan_module_abi,
    };

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn build_i64_fn_with_sig(
        n_params: usize,
        n_rets: usize,
        conv: Conv,
        variadic: Variadic,
        attrs: FnAttrs,
    ) -> Func<Alloc<'static>> {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let params = LinearGuard::new(
            with alloc = alloc { cap::Vec::from_elem(Param::of(Ty::I64), n_params) },
            |v| v.drop_with(alloc),
        );
        let rets = LinearGuard::new(
            with alloc = alloc { cap::Vec::from_elem(Param::of(Ty::I64), n_rets) },
            |v| v.drop_with(alloc),
        );
        let sig = b.sig(conv, variadic, &params, &rets);
        b.set_signature(sig);
        b.set_attrs(attrs);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let mut ret_vals = LinearGuard::new(
            with alloc = alloc { cap::Vec::with_capacity(n_rets) },
            |v| v.drop_with(alloc),
        );
        with alloc = alloc {
            for i in 0..n_params {
                let value = b.param(Ty::I64);
                if i < n_rets {
                    ret_vals.push(value);
                }
            }
            for i in n_params..n_rets {
                ret_vals.push(b.iconst(Ty::I64, u128::try_from(i).unwrap_or(0)));
            }
        }
        b.ret(&ret_vals);
        crate::must_ok(b.finish_checked())
    }

    fn build_i64_fn(n_params: usize, n_rets: usize, attrs: FnAttrs) -> Func<Alloc<'static>> {
        build_i64_fn_with_sig(n_params, n_rets, Conv::C, Variadic::No, attrs)
    }

    fn build_f64_fn(n_params: usize) -> Func<Alloc<'static>> {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let params = LinearGuard::new(
            with alloc = alloc { cap::Vec::from_elem(Param::of(Ty::F64), n_params) },
            |v| v.drop_with(alloc),
        );
        let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::F64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let mut first_val = None;
        for _ in 0..n_params {
            let v = b.param(Ty::F64);
            if first_val.is_none() {
                first_val = Some(v);
            }
        }
        let Some(ret_v) = first_val else { panic!("expected an f64 parameter") };
        b.ret(&[ret_v]);
        crate::must_ok(b.finish_checked())
    }

    fn build_sret_and_i64_fn(size_bytes: u32, n_i64_params: usize) -> Func<Alloc<'static>> {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sret = Param {
            ty: Ty::PTR,
            ext: Ext::None,
            kind: ParamKind::Sret,
            facts: Facts { size: size_bytes, align: 3, ..Facts::default() },
        };
        let mut params = LinearGuard::new(
            with alloc = alloc { cap::Vec::with_capacity(1 + n_i64_params) },
            |v| v.drop_with(alloc),
        );
        with alloc = alloc {
            params.push(sret);
            for _ in 0..n_i64_params {
                params.push(Param::of(Ty::I64));
            }
        }
        let sig = b.sig(Conv::C, Variadic::No, &params, &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let out_ptr = b.param(Ty::PTR);
        let mut first_x = None;
        for _ in 0..n_i64_params {
            let x = b.param(Ty::I64);
            if first_x.is_none() {
                first_x = Some(x);
            }
        }
        if let Some(x) = first_x {
            b.store(Flags::NONE, x, out_ptr, 0, MemAttrs::aligned(3));
        }
        b.ret(&[]);
        crate::must_ok(b.finish_checked())
    }

    fn build_cold_trap_fn(attrs: FnAttrs) -> Func<Alloc<'static>> {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
        b.set_signature(sig);
        b.set_attrs(attrs);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _code = b.param(Ty::I64);
        b.trap(1);
        crate::must_ok(b.finish_checked())
    }

    fn build_chain_caller_fn(callee_place: u32) -> Func<Alloc<'static>> {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let callee_ref = b.reference(RefKind::Func, callee_place);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ctx = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let res = b.call(Flags::NONE, callee_ref, sig, &[ctx, x]);
        b.ret(&[res]);
        crate::must_ok(b.finish_checked())
    }

    fn build_chain_leaf_fn() -> Func<Alloc<'static>> {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ctx = b.param(Ty::PTR);
        let _x = b.param(Ty::I64);
        let loaded = b.load(Ty::I64, Flags::NONE, ctx, 0, MemAttrs::aligned(3));
        b.ret(&[loaded]);
        crate::must_ok(b.finish_checked())
    }

    fn build_sret_fn(size_bytes: u32) -> Func<Alloc<'static>> {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
        let sret = Param {
            ty: Ty::PTR,
            ext: Ext::None,
            kind: ParamKind::Sret,
            facts: Facts { size: size_bytes, align: 3, ..Facts::default() },
        };
        let sig = b.sig(Conv::C, Variadic::No, &[sret, Param::of(Ty::I64)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let out_ptr = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        b.store(Flags::NONE, x, out_ptr, 0, MemAttrs::aligned(3));
        b.ret(&[]);
        crate::must_ok(b.finish_checked())
    }

    #[test]
    fn carry_does_not_consume_a_return_register_or_promote_the_error_buffer() {
        for void in [false, true] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
            let mut cold = Param::of(Ty::PTR);
            cold.facts.deref = 65536;
            let returns = [Param::of(Ty::I64), Param::of(Ty::I1)];
            let sig = b.sig(Conv::BlazeResult, Variadic::No, &[cold], &returns[usize::from(void)..]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let _cold = b.param(Ty::PTR);
            let value = b.iconst(Ty::I64, 42);
            let flag = b.iconst(Ty::I1, 0);
            b.ret(&[value, flag][usize::from(void)..]);
            let f = crate::must_ok(b.finish_checked());
            let inputs = [pin_input(&f, &[])];
            let plan = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
            let Some(result) = plan.plans.first() else { panic!("missing result plan") };
            assert_eq!(result.param_slots.as_slice(), &[ArgSlot::Gpr(0)]);
            let expected = [ArgSlot::Gpr(0), ArgSlot::Carry];
            assert_eq!(result.return_slots.as_slice(), &expected[usize::from(void)..]);
            assert_eq!(plan.stats.sret_eliminated, 0);
        }
    }

    #[test]
    fn exported_and_address_taken_strictly_keep_c_abi() {
        let f_exp = build_i64_fn(12, 4, FnAttrs::default());
        let f_addr = build_i64_fn(12, 4, FnAttrs::default());
        let inputs = [
            AbiFnInput {
                view: f_exp.view(),
                is_exported: true,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_addr.view(),
                is_exported: false,
                address_taken: true,
                is_cold: true,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
        ];

        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        assert_eq!(out.plans.len(), 2);
        for plan in out.plans.iter() {
            assert_eq!(plan.conv, CallConvKind::CAbi);
            assert_eq!(plan.param_slots.len(), 12);
            assert_eq!(plan.param_slots[7], ArgSlot::Gpr(7));
            assert_eq!(plan.param_slots[8], ArgSlot::StackOff(0));
            assert_eq!(plan.param_slots[11], ArgSlot::StackOff(24));
            assert_eq!(plan.return_slots[0], ArgSlot::Gpr(0));
            assert_eq!(plan.return_slots[1], ArgSlot::Gpr(1));
            assert_eq!(plan.return_slots[2], ArgSlot::StackOff(0));
            assert!(plan.pinned_globals.is_empty());
        }
        assert_eq!(out.stats.internal_fast_fns, 0);
        assert_eq!(out.stats.cold_preserve_all_fns, 0);
        assert_eq!(out.stats.stack_args_eliminated, 0);
        assert_eq!(out.stats.sret_eliminated, 0);
    }

    #[test]
    fn twelve_arg_internal_fn_eliminates_all_four_stack_args() {
        let f = build_i64_fn(12, 1, FnAttrs::default());
        let inputs = [AbiFnInput {
            view: f.view(),
            is_exported: false,
            address_taken: false,
            is_cold: false,
            direct_callees: &[],
            caller_live_pressure_gprs: RegSet::EMPTY,
            caller_live_pressure_fps: RegSet::EMPTY,
        }];

        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        let plan = &out.plans[0];
        assert_eq!(plan.conv, CallConvKind::InternalFast);
        assert_eq!(plan.param_slots.len(), 12);
        for (idx, &expected_reg) in INTERNAL_FAST_GPR_ARGS[..12].iter().enumerate() {
            assert_eq!(plan.param_slots[idx], ArgSlot::Gpr(expected_reg));
        }
        assert_eq!(plan.param_slots[8], ArgSlot::Gpr(9));
        assert_eq!(out.stats.internal_fast_fns, 1);
        assert_eq!(out.stats.stack_args_eliminated, 4);
    }

    #[test]
    fn four_word_return_internal_fn_eliminates_sret() {
        let f_multi = build_i64_fn(4, 4, FnAttrs::default());
        let f_sret = build_sret_fn(32);
        let inputs = [
            AbiFnInput {
                view: f_multi.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_sret.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
        ];

        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        for plan in out.plans.iter() {
            assert_eq!(plan.conv, CallConvKind::InternalFast);
            assert_eq!(
                &plan.return_slots[..],
                &[ArgSlot::Gpr(0), ArgSlot::Gpr(1), ArgSlot::Gpr(2), ArgSlot::Gpr(3)]
            );
        }
        assert_eq!(out.stats.sret_eliminated, 2);
    }

    #[test]
    fn scc_partition_requires_every_node_exactly_once() {
        let alloc = test_alloc();
        for (nodes, offsets, valid) in [
            (&[][..], &[][..], false),
            (&[0][..], &[0, 1][..], false),
            (&[0, 0][..], &[0, 1, 2][..], false),
            (&[0, 2][..], &[0, 1, 2][..], false),
            (&[1, 0][..], &[0, 1, 2][..], true),
        ] {
            let order = with alloc = alloc {
                SccOrder {
                    nodes: cap::Vec::from_slice(nodes),
                    offsets: cap::Vec::from_slice(offsets),
                }
            };
            let mut ids = [usize::MAX; 2];
            let complete = assign_scc_ids(&order, &mut ids);
            order.drop_with(alloc);
            assert_eq!(complete, valid);
            if valid {
                assert_eq!(ids, [1, 0]);
            }
        }
    }

    #[test]
    fn cold_three_gpr_returns_clobber_x2() {
        let func = build_i64_fn(3, 3, FnAttrs::default());
        let mut input = pin_input(&func, &[]);
        input.is_cold = true;
        let out = plan_module_abi(&[input], ZeroAbiOpts::arm64_export(), test_alloc());
        let [plan] = &out.plans[..] else { panic!("expected one cold plan") };
        assert_eq!(plan.conv, CallConvKind::ColdPreserveAll);
        assert_eq!(&plan.return_slots[..], &[ArgSlot::Gpr(0), ArgSlot::Gpr(1), ArgSlot::Gpr(2)]);
        assert!(!plan.preserved_regs.contains(Reg(2)));
    }

    #[test]
    fn cold_five_fp_returns_clobber_v4() {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
        let params = [Param::of(Ty::F64); 5];
        let sig = b.sig(Conv::C, Variadic::No, &params, &params);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let values = params.map(|_| b.param(Ty::F64));
        b.ret(&values);
        let func = crate::must_ok(b.finish_checked());
        let mut input = pin_input(&func, &[]);
        input.is_cold = true;
        let out = plan_module_abi(&[input], ZeroAbiOpts::arm64_export(), test_alloc());
        let [plan] = &out.plans[..] else { panic!("expected one cold plan") };
        assert_eq!(plan.conv, CallConvKind::ColdPreserveAll);
        assert_eq!(
            &plan.return_slots[..],
            &[ArgSlot::Fp(0), ArgSlot::Fp(1), ArgSlot::Fp(2), ArgSlot::Fp(3), ArgSlot::Fp(4)],
        );
        assert!(!plan.preserved_regs.contains(Reg(32 + 4)));
    }

    #[test]
    fn cold_pair_reserves_both_words_on_entry_and_return() {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
        let params = [Param::of(Ty::I64), Param::of(Ty::I128), Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I128)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _first = b.param(Ty::I64);
        let pair = b.param(Ty::I128);
        let _last = b.param(Ty::I64);
        b.ret(&[pair]);
        let func = crate::must_ok(b.finish_checked());
        let mut input = pin_input(&func, &[]);
        input.is_cold = true;
        let out = plan_module_abi(&[input], ZeroAbiOpts::arm64_export(), test_alloc());
        let plan = &out.plans[0];
        assert_eq!(plan.conv, CallConvKind::ColdPreserveAll);
        assert_eq!(&plan.param_slots[..], &[ArgSlot::Gpr(0), ArgSlot::Gpr(2), ArgSlot::Gpr(4)]);
        assert_eq!(&plan.return_slots[..], &[ArgSlot::Gpr(0), ArgSlot::Gpr(1)]);
        assert!(!plan.preserved_regs.contains(Reg(1)));
    }

    #[test]
    fn cold_preserve_all_clobbers_zero_caller_regs_and_computes_exact_save_set() {
        let f_cold = build_cold_trap_fn(FnAttrs(FnAttrs::COLD | FnAttrs::NORETURN));
        let f_cold_ret = build_i64_fn(1, 1, FnAttrs::default());
        let inputs = [
            AbiFnInput {
                view: f_cold.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_cold_ret.view(),
                is_exported: false,
                address_taken: false,
                is_cold: true,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
        ];

        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        assert_eq!(out.stats.cold_preserve_all_fns, 2);

        let touched_x9_x12 = RegSet::EMPTY
            .with(Reg(9))
            .with(Reg(10))
            .with(Reg(11))
            .with(Reg(12));

        let trap_plan = &out.plans[0];
        assert_eq!(trap_plan.conv, CallConvKind::ColdPreserveAll);
        assert_eq!(trap_plan.preserved_regs.len(), 26 + 32);
        for r in 16..=18 {
            assert!(!trap_plan.preserved_regs.contains(Reg(r)));
        }
        assert_eq!(plan_call_clobbers(trap_plan, touched_x9_x12), CallClobbers::EMPTY);
        assert_eq!(cold_preserve_save_set(trap_plan, touched_x9_x12), touched_x9_x12);

        // Cold callee returning `i64` in `x0`: `x0` is excluded from `preserved_regs`,
        // while `x9..x12` are preserved and saved.
        let ret_plan = &out.plans[1];
        assert_eq!(ret_plan.conv, CallConvKind::ColdPreserveAll);
        assert!(!ret_plan.preserved_regs.contains(Reg(0)));
        let touched_with_ret = touched_x9_x12.with(Reg(0));
        assert_eq!(
            plan_call_clobbers(ret_plan, touched_with_ret),
            CallClobbers { clobbered: RegSet::EMPTY.with(Reg(0)) }
        );
        assert_eq!(cold_preserve_save_set(ret_plan, touched_with_ret), touched_x9_x12);
    }

    #[test]
    fn interprocedural_register_avoidance_pushes_caller_live_x9_x12_to_end() {
        let caller = build_i64_fn(2, 1, FnAttrs::default());
        let callee = build_i64_fn(2, 1, FnAttrs::default());
        let hot_gprs = RegSet::EMPTY
            .with(Reg(9))
            .with(Reg(10))
            .with(Reg(11))
            .with(Reg(12));
        let hot_fps = RegSet::EMPTY.with(Reg(32 + 16)).with(Reg(32 + 17));

        let inputs = [
            AbiFnInput {
                view: caller.view(),
                is_exported: true,
                address_taken: false,
                is_cold: false,
                direct_callees: &[1],
                caller_live_pressure_gprs: hot_gprs,
                caller_live_pressure_fps: hot_fps,
            },
            AbiFnInput {
                view: callee.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
        ];

        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        let callee_plan = &out.plans[1];
        assert_eq!(&callee_plan.scratch_gpr_order[12..16], &[9, 10, 11, 12]);
        assert_eq!(&callee_plan.scratch_gpr_order[0..3], &[13, 14, 15]);
        assert_eq!(&callee_plan.scratch_fp_order[22..24], &[16, 17]);
        assert_eq!(callee_plan.scratch_fp_order[0], 18);
        assert_eq!(out.stats.avoided_clobber_regs, 6);
    }

    fn pin_input<'a>(f: &'a Func<Alloc<'static>>, direct_callees: &'a [usize]) -> AbiFnInput<'a> {
        AbiFnInput {
            view: f.view(),
            is_exported: false,
            address_taken: false,
            is_cold: false,
            direct_callees,
            caller_live_pressure_gprs: RegSet::EMPTY,
            caller_live_pressure_fps: RegSet::EMPTY,
        }
    }

    // Each call selects its two arguments from [entry parameter 0, entry parameter 1, null].
    fn pointer_calls(calls: &[(u32, [usize; 2])]) -> Func<Alloc<'static>> {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let args = [b.param(Ty::PTR), b.param(Ty::PTR), b.null()];
        for &(place, [left, right]) in calls {
            let target = b.reference(RefKind::Func, place);
            let _call = b.call(Flags::NONE, target, sig, &[args[left], args[right]]);
        }
        b.ret(&[]);
        crate::must_ok(b.finish_checked())
    }

    #[test]
    fn module_plan_drops_all_slot_and_pin_buffers_with_its_own_allocator() {
        let counting = blaze_own::testing::Counting::new(test_alloc());
        let erased = blaze_own::Erased::new(&counting);
        let caller = build_chain_caller_fn(1);
        let leaf = build_chain_leaf_fn();
        let inputs = [pin_input(&caller, &[1]), pin_input(&leaf, &[])];
        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), erased.handle());
        assert_eq!(out.stats.pinned_scc_params, 2);
        assert!(counting.live() > 0);
        drop(out);
        counting.assert_empty();
    }

    #[test]
    fn scc_pins_exclude_sfi_and_dynamic_frame_registers() {
        let mut seen = RegSet::EMPTY;
        for reg in super::PINNED_SCC_GPRS {
            assert!((19..=22).contains(&reg));
            assert!(!seen.contains(Reg(reg)));
            seen = seen.with(Reg(reg));
        }
    }

    #[test]
    fn cyclic_component_gets_x22_before_lower_numbered_chain() {
        // The two targets have identical signatures but forward different arguments.
        let caller = pointer_calls(&[(1, [2, 1]), (2, [0, 2])]);
        let cycle_entry = pointer_calls(&[(3, [2, 1])]);
        let cycle_back = pointer_calls(&[(1, [2, 1])]);
        let leaf = pointer_calls(&[]);
        let inputs = [
            pin_input(&caller, &[2, 1]),
            pin_input(&cycle_entry, &[3]),
            pin_input(&leaf, &[]),
            pin_input(&cycle_back, &[1]),
        ];
        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        let chain_pin = PinnedReg { param_index: 0, reg: 21 };
        let cycle_pin = PinnedReg { param_index: 1, reg: 22 };
        assert_eq!(out.stats.pinned_scc_params, 5);
        assert_eq!(&out.plans[0].pinned_globals[..], &[chain_pin, cycle_pin]);
        assert_eq!(&out.plans[1].pinned_globals[..], &[cycle_pin]);
        assert_eq!(&out.plans[2].pinned_globals[..], &[chain_pin]);
        assert_eq!(&out.plans[3].pinned_globals[..], &[cycle_pin]);
    }

    #[test]
    fn passing_one_pointer_twice_conflicts_in_the_callee() {
        let caller = pointer_calls(&[(1, [0, 0])]);
        let leaf = pointer_calls(&[]);
        let inputs = [pin_input(&caller, &[1]), pin_input(&leaf, &[])];
        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        assert_eq!(out.stats.pinned_scc_params, 0);
        assert!(out.plans.iter().all(|plan| plan.pinned_globals.is_empty()));
    }

    #[test]
    fn repeated_calls_require_agreement_per_argument_even_with_signature_fallback() {
        let leaf = pointer_calls(&[]);
        // An unmapped second place switches the entire caller to signature matching.
        for second_place in [1u32, 99] {
            let caller = pointer_calls(&[(1, [0, 1]), (second_place, [1, 1])]);
            let inputs = [pin_input(&caller, &[1]), pin_input(&leaf, &[])];
            let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
            assert_eq!(out.stats.pinned_scc_params, 2);
            for plan in out.plans.iter() {
                assert_eq!(&plan.pinned_globals[..], &[PinnedReg { param_index: 1, reg: 22 }]);
            }
        }
    }

    #[test]
    fn signature_fallback_shares_only_matching_calls_across_targets() {
        let caller = pointer_calls(&[(99, [0, 1]), (100, [0, 1])]);
        let leaf = pointer_calls(&[]);
        let other = build_chain_leaf_fn();
        let inputs = [
            pin_input(&caller, &[1, 2, 3]),
            pin_input(&leaf, &[]),
            pin_input(&leaf, &[]),
            pin_input(&other, &[]),
        ];
        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        assert_eq!(out.stats.pinned_scc_params, 6);
        for plan in &out.plans[..3] {
            assert_eq!(
                &plan.pinned_globals[..],
                &[PinnedReg { param_index: 0, reg: 22 }, PinnedReg { param_index: 1, reg: 21 }]
            );
        }
        assert!(out.plans[3].pinned_globals.is_empty());
    }

    #[test]
    fn independent_pointer_chains_reuse_registers_in_root_order() {
        const N: usize = 256;
        let alloc = test_alloc();
        let leaf = pointer_calls(&[]);
        let mut callers = LinearGuard::new(
            with alloc = alloc { cap::Vec::with_capacity(N / 2) },
            |v| v.drop_with(alloc),
        );
        with alloc = alloc {
            for target in (1..N).step_by(2) {
                callers.push((pointer_calls(&[(crate::must_ok(u32::try_from(target)), [1, 0])]), [target]));
            }
        }
        let mut inputs = LinearGuard::new(
            with alloc = alloc { cap::Vec::with_capacity(N) },
            |v| v.drop_with(alloc),
        );
        with alloc = alloc {
            for (caller, targets) in callers.iter() {
                inputs.push(pin_input(caller, targets));
                inputs.push(pin_input(&leaf, &[]));
            }
        }
        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), alloc);
        assert_eq!(out.stats.pinned_scc_params, 2 * N);
        for (idx, plan) in out.plans.iter().enumerate() {
            let (first, second): (u8, u8) = if idx % 2 == 0 { (22, 21) } else { (21, 22) };
            assert_eq!(
                &plan.pinned_globals[..],
                &[
                    PinnedReg { param_index: 0, reg: first },
                    PinnedReg { param_index: 1, reg: second },
                ]
            );
        }
    }

    #[test]
    fn scc_passthrough_pointer_pinning_assigns_x22_across_three_fn_chain() {
        let f0 = build_chain_caller_fn(1);
        let f1 = build_chain_caller_fn(2);
        let f2 = build_chain_leaf_fn();

        let inputs = [pin_input(&f0, &[1]), pin_input(&f1, &[2]), pin_input(&f2, &[])];

        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        assert_eq!(out.stats.pinned_scc_params, 3);
        for plan in out.plans.iter() {
            assert_eq!(plan.conv, CallConvKind::PinnedScc);
            assert_eq!(&plan.pinned_globals[..], &[PinnedReg { param_index: 0, reg: 22 }]);
            assert_eq!(&plan.param_slots[..], &[ArgSlot::Gpr(22), ArgSlot::Gpr(0)]);
        }
    }

    #[test]
    fn non_passthrough_caller_disqualifies_pinning() {
        let f_caller = build_chain_caller_fn(2);
        // Second caller passes `null` instead of its own `Op::Param(0)`.
        let f_bad_caller = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let callee_ref = b.reference(RefKind::Func, 2);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let _ctx = b.param(Ty::PTR);
            let x = b.param(Ty::I64);
            let nul = b.null();
            let res = b.call(Flags::NONE, callee_ref, sig, &[nul, x]);
            b.ret(&[res]);
            crate::must_ok(b.finish_checked())
        };
        let f_leaf = build_chain_leaf_fn();

        let inputs = [
            AbiFnInput {
                view: f_caller.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[2],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_bad_caller.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[2],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_leaf.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
        ];

        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        assert_eq!(out.stats.pinned_scc_params, 0);
        for plan in out.plans.iter() {
            assert_eq!(plan.conv, CallConvKind::InternalFast);
            assert!(plan.pinned_globals.is_empty());
        }
    }

    #[test]
    fn internal_fast_gpr_pool_invariants() {
        assert_eq!(INTERNAL_FAST_GPR_ARGS.len(), 15);
        assert_eq!(INTERNAL_FAST_MAX_GPR_RETS, 4);
        assert_eq!(&INTERNAL_FAST_GPR_ARGS[..8], &[0, 1, 2, 3, 4, 5, 6, 7]);

        let mut seen = 0u32;
        for &reg in &INTERNAL_FAST_GPR_ARGS {
            assert!(reg < 32, "GPR index out of range: {reg}");
            assert_ne!(reg, A64_SRET_REG, "X8 must stay dedicated to Sret");
            assert_ne!(reg, 16, "X16 is linker/GotSlot scratch");
            assert_ne!(reg, 17, "X17 is linker/GotSlot scratch");
            assert_ne!(reg, 18, "X18 is macOS platform register");
            assert!(reg < 19, "X19..=X31 must never appear in InternalFast GPR arg pool: {reg}");
            assert!(!C_ABI_PRESERVED.contains(Reg(reg)), "GPR arg must not be callee-saved: {reg}");

            let bit = 1u32 << u32::from(reg);
            assert_eq!(seen & bit, 0, "duplicate GPR in INTERNAL_FAST_GPR_ARGS: {reg}");
            seen |= bit;
        }
    }

    #[test]
    fn internal_fast_fp_pool_invariants() {
        assert_eq!(INTERNAL_FAST_FP_ARGS.len(), 16);
        assert_eq!(&INTERNAL_FAST_FP_ARGS[..8], &[0, 1, 2, 3, 4, 5, 6, 7]);

        let mut seen = 0u32;
        for &reg in &INTERNAL_FAST_FP_ARGS {
            assert!(reg < 32, "FP index out of range: {reg}");
            assert!(
                !(8..=15).contains(&reg),
                "V8..=V15 are callee-saved and must never appear in InternalFast FP pool: {reg}"
            );
            assert!(
                !(29..=31).contains(&reg),
                "V29..=V31 are inline NEON / RA spill scratch: {reg}"
            );
            assert!(
                !C_ABI_PRESERVED.contains(Reg(32 + reg)),
                "FP arg must not be callee-saved: {reg}"
            );

            let bit = 1u32 << u32::from(reg);
            assert_eq!(seen & bit, 0, "duplicate FP reg in INTERNAL_FAST_FP_ARGS: {reg}");
            seen |= bit;
        }
    }

    #[test]
    fn fourteen_arg_private_leaf_uses_internal_fast_while_exported_addr_taken_variadic_stay_c_abi()
    {
        let f_caller = build_i64_fn(2, 1, FnAttrs::default());
        let f_private_leaf = build_i64_fn(14, 1, FnAttrs::default());
        let f_exported_leaf = build_i64_fn(14, 1, FnAttrs::default());
        let f_addr_taken_leaf = build_i64_fn(14, 1, FnAttrs::default());
        let f_variadic_leaf =
            build_i64_fn_with_sig(14, 1, Conv::C, Variadic::Yes, FnAttrs::default());
        let f_foreign_leaf =
            build_i64_fn_with_sig(14, 1, Conv::SysV64, Variadic::No, FnAttrs::default());

        let inputs = [
            AbiFnInput {
                view: f_caller.view(),
                is_exported: true,
                address_taken: false,
                is_cold: false,
                direct_callees: &[1, 2, 3, 4, 5],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_private_leaf.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_exported_leaf.view(),
                is_exported: true,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_addr_taken_leaf.view(),
                is_exported: false,
                address_taken: true,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_variadic_leaf.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_foreign_leaf.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
        ];

        assert_eq!(count_sig_arg_classes(inputs[1].view), (14, 0));
        assert!(is_internal_fast_eligible(&inputs[1], 14, 0));
        assert!(!is_internal_fast_eligible(&inputs[1], 8, 8));
        assert!(!is_internal_fast_eligible(&inputs[2], 14, 0));
        assert!(!is_internal_fast_eligible(&inputs[3], 14, 0));
        assert!(!is_internal_fast_eligible(&inputs[4], 14, 0));
        assert!(!is_internal_fast_eligible(&inputs[5], 14, 0));

        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
        assert_eq!(out.plans[0].conv, CallConvKind::CAbi);

        // Private 14-arg leaf: upgraded to InternalFast with zero stack args and no X8 collision.
        let leaf_plan = &out.plans[1];
        assert_eq!(leaf_plan.conv, CallConvKind::InternalFast);
        assert_eq!(leaf_plan.param_slots.len(), 14);
        for (idx, &expected_reg) in INTERNAL_FAST_GPR_ARGS[..14].iter().enumerate() {
            assert_eq!(leaf_plan.param_slots[idx], ArgSlot::Gpr(expected_reg));
        }

        // Exported, address-taken, variadic, and foreign-Conv 14-arg leaves stay strictly CAbi.
        for idx in 2..=5 {
            let plan = &out.plans[idx];
            assert_eq!(plan.conv, CallConvKind::CAbi);
            assert_eq!(plan.param_slots[7], ArgSlot::Gpr(7));
            assert_eq!(plan.param_slots[8], ArgSlot::StackOff(0));
            assert_eq!(plan.param_slots[13], ArgSlot::StackOff(40));
        }

        assert_eq!(out.stats.internal_fast_fns, 1);
        assert_eq!(out.stats.wide_arg_fast_fns, 1);
        assert_eq!(out.stats.stack_args_eliminated, 6);
    }

    #[test]
    fn sixteen_fp_arg_and_unpromotable_sret_avoid_v8_v15_and_x8() {
        let f_caller = build_i64_fn(2, 1, FnAttrs::default());
        let f_fp_leaf = build_f64_fn(16);
        // 128-byte Sret (> 8*8 bytes) cannot be register-promoted, so it retains X8 alongside 14 GPR args.
        let f_sret_leaf = build_sret_and_i64_fn(128, 14);

        let inputs = [
            AbiFnInput {
                view: f_caller.view(),
                is_exported: true,
                address_taken: false,
                is_cold: false,
                direct_callees: &[1, 2],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_fp_leaf.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
            AbiFnInput {
                view: f_sret_leaf.view(),
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            },
        ];

        assert_eq!(count_sig_arg_classes(inputs[1].view), (0, 16));
        assert_eq!(count_sig_arg_classes(inputs[2].view), (14, 0));
        assert!(is_internal_fast_eligible(&inputs[1], 0, 16));
        assert!(is_internal_fast_eligible(&inputs[2], 14, 0));

        let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());

        let fp_plan = &out.plans[1];
        assert_eq!(fp_plan.conv, CallConvKind::InternalFast);
        assert_eq!(fp_plan.param_slots.len(), 16);
        for (idx, &expected_reg) in INTERNAL_FAST_FP_ARGS.iter().enumerate() {
            assert_eq!(fp_plan.param_slots[idx], ArgSlot::Fp(expected_reg));
        }

        let sret_plan = &out.plans[2];
        assert_eq!(sret_plan.conv, CallConvKind::InternalFast);
        assert_eq!(sret_plan.param_slots.len(), 15);
        assert_eq!(sret_plan.param_slots[0], ArgSlot::Gpr(A64_SRET_REG));
        for (idx, &expected_reg) in INTERNAL_FAST_GPR_ARGS[..14].iter().enumerate() {
            assert_eq!(sret_plan.param_slots[1 + idx], ArgSlot::Gpr(expected_reg));
        }

        assert_eq!(out.stats.internal_fast_fns, 2);
        assert_eq!(out.stats.wide_arg_fast_fns, 2);
        assert_eq!(out.stats.stack_args_eliminated, 14);
    }
}
