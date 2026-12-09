//! PGO-Guided Hot Inlining + Cold/Panic Basic-Block Outlining on Stage B AIR/LIR.
//!
//! Consumes normalized hotness weights via [`PgoProfileView`] (matching F4's `BPG3` counters)
//! and falls back deterministically to static loop-depth + `#[cold]`/panic heuristics when PGO
//! data is absent:
//! - **Hot Inlining ([`inline_hot_calls`]):** prioritizes small/medium hot callees inside hot
//!   loops while strictly refusing cold/panic callees (`core::panicking::*`, `#[cold]`,
//!   `unwrap_failed`, `Flags::COLD`) to preserve compact L1i hot code.
//! - **Cold/Panic Outlining ([`outline_cold_blocks`]):** partitions basic blocks into contiguous
//!   hot RPO layout followed by trailing `BlockKind::Cold` blocks (`.text.unlikely`) with
//!   `Flags::EXPECT_TRUE` / `Flags::EXPECT_FALSE` branch hints on hot-to-cold guards.
#![blaze::sans_io]

use blaze_lir::cfg::CfgAnalysis;
use blaze_lir::func::{
    BlockKind, Conv, Ext, FnAttrs, Inline, ParamKind, RefId, SigId, SigRec, SlotKind,
};
use blaze_lir::{Block, Flags, Func, Op, Ty, Value, View, verify_in};
use blaze_own::cap::Vec;
use blaze_own::Alloc;

use super::{FixupSite, FuncWriter, NONE_U32, StageBOptError, guard_vec};

// ---------------------------------------------------------------------------
// Clean Typed BPG3 PGO Profile & Callee Provider Seams (F4 Plug-In Contract)
// ---------------------------------------------------------------------------

/// Normalized block execution count.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BlockWeight {
    pub block: u32,
    pub count: u64,
}

/// Normalized call-site execution count.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CallSiteWeight {
    pub inst: u32,
    pub count: u64,
}

/// Normalized conditional branch edge counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BranchWeight {
    pub block: u32,
    pub taken_count: u64,
    pub not_taken_count: u64,
}

/// Normalized profile weights for one function. The persisted `BPG3` envelope's embedded
/// `BPG1` table supplies entry and call-site weights.
///
/// When `entry_count == 0` and all slices are empty, [`inline_hot_calls`] and
/// [`outline_cold_blocks`] use deterministic static loop-depth + cold/panic heuristics.
#[derive(Clone, Copy, Debug, Default)]
pub struct PgoProfileView<'a> {
    pub entry_count: u64,
    pub blocks: &'a [BlockWeight],
    pub call_sites: &'a [CallSiteWeight],
    pub branches: &'a [BranchWeight],
}

impl<'a> PgoProfileView<'a> {
    #[inline]
    pub const fn has_profile(&self) -> bool {
        self.entry_count > 0
            || !self.blocks.is_empty()
            || !self.call_sites.is_empty()
            || !self.branches.is_empty()
    }

    pub fn block_count(&self, block: u32) -> Option<u64> {
        self.blocks.iter().find(|w| w.block == block).map(|w| w.count)
    }

    pub fn call_site_count(&self, inst: u32) -> Option<u64> {
        self.call_sites.iter().find(|w| w.inst == inst).map(|w| w.count)
    }

    pub fn branch_counts(&self, block: u32) -> Option<(u64, u64)> {
        self.branches
            .iter()
            .find(|w| w.block == block)
            .map(|w| (w.taken_count, w.not_taken_count))
    }
}

/// Metadata + verified Stage B body of one direct callee candidate.
#[derive(Clone, Copy, Debug)]
pub struct CalleeInfo<'a> {
    /// Source name, if the callee directory retains it.
    pub name: &'a str,
    pub is_cold: bool,
    pub is_panic: bool,
    pub view: View<'a>,
}

/// Lookup interface for direct `Op::Call` callees during Stage B hot inlining & cold outlining.
pub trait CalleeProvider {
    fn lookup_callee(&self, ref_id: RefId) -> Option<CalleeInfo<'_>>;
}

/// Empty callee directory for single-function Stage B compilation.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoCallees;

impl CalleeProvider for NoCallees {
    #[inline]
    fn lookup_callee(&self, _ref_id: RefId) -> Option<CalleeInfo<'_>> {
        None
    }
}

/// Slice-backed callee directory keyed by `RefId`.
#[derive(Clone, Copy, Debug)]
pub struct SliceCalleeProvider<'a> {
    pub entries: &'a [(RefId, CalleeInfo<'a>)],
}

impl<'a> CalleeProvider for SliceCalleeProvider<'a> {
    fn lookup_callee(&self, ref_id: RefId) -> Option<CalleeInfo<'_>> {
        self.entries.iter().find(|&&(id, _)| id == ref_id).map(|&(_, info)| info)
    }
}

/// Policy thresholds for PGO hot inlining and cold/panic outlining.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PgoInlineOutlineConfig {
    /// Maximum instruction count of one non-cold callee eligible for hot inlining.
    pub max_callee_insts: u32,
    /// Tiny callees below this size inline even without PGO or loop nesting.
    pub tiny_callee_insts: u32,
    /// Maximum total instructions added to one caller function.
    pub max_total_growth: u32,
    /// Maximum number of call sites inlined into one caller function.
    pub max_inlines_per_func: u32,
    /// Minimum PGO call-site count considered hot.
    pub hot_site_threshold: u64,
    /// Cold-block ratio threshold in percent (`1` => `< 1%` of `entry_count` is cold).
    pub cold_percent_threshold: u64,
}

impl Default for PgoInlineOutlineConfig {
    fn default() -> Self {
        Self {
            max_callee_insts: 64,
            tiny_callee_insts: 12,
            max_total_growth: 256,
            max_inlines_per_func: 16,
            hot_site_threshold: 10,
            cold_percent_threshold: 1,
        }
    }
}

impl PgoInlineOutlineConfig {
    pub const fn aggressive() -> Self {
        Self {
            max_callee_insts: 96,
            tiny_callee_insts: 16,
            max_total_growth: 384,
            max_inlines_per_func: 24,
            hot_site_threshold: 5,
            cold_percent_threshold: 1,
        }
    }
}

/// Telemetry counters for the PGO inline + cold outline pass.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PgoInlineOutlineStats {
    pub pgo_hot_inlines: u32,
    pub cold_blocks_outlined: u32,
}

/// Output of [`inline_hot_calls`].
pub struct InlineHotOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub hot_inlines: u32,
    pub changed: bool,
}

/// Output of [`outline_cold_blocks`].
pub struct ColdOutlineOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub cold_blocks_outlined: u32,
    /// Block index in `func` where the trailing `BlockKind::Cold` region begins, if any.
    pub cold_tail_start: Option<u32>,
    pub changed: bool,
}

// ---------------------------------------------------------------------------
// Cold / Panic Callee & Block Classification
// ---------------------------------------------------------------------------

/// Returns `true` if `name` identifies a standard panic, unwrap, bounds-check, or abort cold path.
pub fn is_cold_or_panic_name(name: &str) -> bool {
    const COLD_PATTERNS: &[&str] = &[
        "panicking::",
        "unwrap_failed",
        "expect_failed",
        "panic_bounds_check",
        "slice_end_index_len_fail",
        "slice_start_index_len_fail",
        "handle_alloc_error",
        "panic_fmt",
        "panic_nounwind",
        "begin_panic",
        "panic_cannot_unwind",
        "abort",
    ];
    let bytes = name.as_bytes();
    COLD_PATTERNS.iter().any(|pat| contains_subslice(bytes, pat.as_bytes()))
}

fn contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    if needle.len() > haystack.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

fn is_call_cold_or_panic<C: CalleeProvider>(view: View<'_>, inst: usize, callees: &C) -> bool {
    if view.flags(inst).contains(Flags::COLD) {
        return true;
    }
    let mut o = view.operands(inst);
    let ref_id = o.reference();
    if let Some(info) = callees.lookup_callee(ref_id) {
        return info.is_cold
            || info.is_panic
            || (info.view.head.attrs & FnAttrs::COLD != 0)
            || is_cold_or_panic_name(info.name);
    }
    false
}

/// Classifies every block in `view` as hot (`false`) or cold (`true`).
/// Entry block `0` is NEVER cold.
fn classify_cold_blocks<C: CalleeProvider>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    profile: PgoProfileView<'_>,
    callees: &C,
    config: PgoInlineOutlineConfig,
    alloc: Alloc<'_>,
) -> Vec<bool> {
    let n_blocks = view.blocks();
    let mut is_cold = with alloc = alloc { Vec::from_elem(false, n_blocks) };
    if n_blocks <= 1 {
        return is_cold;
    }

    // 1. Direct cold seeds (never block 0).
    for b in 1..n_blocks {
        let kind = view.block_kind(Block(b as u32));
        if kind != BlockKind::Normal {
            is_cold[b] = true;
            continue;
        }
        let range = view.block(Block(b as u32));
        if range.is_empty() {
            continue;
        }
        let term = range.end - 1;
        if matches!(view.op(term), Op::Trap | Op::Unreachable | Op::Resume) {
            is_cold[b] = true;
            continue;
        }
        let mut calls_cold = false;
        for inst in range.start..range.end {
            if view.op(inst) == Op::Call && is_call_cold_or_panic(view, inst, callees) {
                calls_cold = true;
                break;
            }
        }
        if calls_cold {
            is_cold[b] = true;
            continue;
        }
        if profile.entry_count >= 10
            && let Some(bc) = profile.block_count(b as u32)
            && u128::from(bc) * 100
                < u128::from(profile.entry_count) * u128::from(config.cold_percent_threshold)
        {
            is_cold[b] = true;
        }
    }

    // 2. Monotone backward (post-dominated by cold) & forward (only reachable from cold/unlikely
    //    edges) propagation, strictly bounded to `n_blocks` iterations.
    let is_cold_edge = |pred: u32, succ: u32, cold_arr: &[bool]| -> bool {
        if cold_arr[pred as usize] {
            return true;
        }
        let term = view.terminator(Block(pred));
        if view.op(term) != Op::Br {
            return false;
        }
        let mut o = view.operands(term);
        let _ = o.value();
        let then_b = o.target().block.0;
        let else_b = o.target().block.0;
        if then_b == else_b {
            return false;
        }
        if let Some((taken, not_taken)) = profile.branch_counts(pred) {
            let total = u128::from(taken) + u128::from(not_taken);
            let edge_c = u128::from(if succ == then_b { taken } else { not_taken });
            if total >= 10 && edge_c * 100 < total * u128::from(config.cold_percent_threshold) {
                return true;
            }
        }
        false
    };

    for _ in 0..n_blocks {
        let mut changed = false;
        for b in 1..n_blocks {
            if is_cold[b] || !cfg.is_reachable(b as u32) {
                continue;
            }
            let succs = cfg.succs(b as u32);
            if !succs.is_empty() && succs.iter().all(|&s| is_cold[s as usize]) {
                is_cold[b] = true;
                changed = true;
                continue;
            }
            let preds = cfg.preds(b as u32);
            if !preds.is_empty() && preds.iter().all(|&p| is_cold_edge(p, b as u32, &is_cold)) {
                is_cold[b] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    is_cold
}

// ---------------------------------------------------------------------------
// Pass 1: PGO-Guided Hot Inlining (Refuses Cold / Panic Callees)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct InlineCandidate<'a> {
    call_block: u32,
    call_inst: usize,
    callee: View<'a>,
    score: i64,
    growth_delta: u32,
}

fn callee_is_inlineable(
    caller: View<'_>,
    call_sig_id: SigId,
    call_ty: Ty,
    call_arg_count: usize,
    callee: View<'_>,
    max_insts: u32,
) -> Option<u32> {
    if callee.is_empty()
        || callee.len() > max_insts as usize
        || callee.blocks() == 0
        || callee.head.ptr_bits != caller.head.ptr_bits
        || (callee.head.attrs & (FnAttrs::COLD | FnAttrs::NAKED)) != 0
        || FnAttrs(callee.head.attrs).inline() == Inline::Never
    {
        return None;
    }
    // Require closed callee (no external refs/datas/intrinsics/asms) and non-compound return.
    if !callee.refs.is_empty()
        || !callee.datas.is_empty()
        || !callee.intrinsics.is_empty()
        || !callee.asms.is_empty()
        || !callee.compounds.is_empty()
        || call_ty.compound_row().is_some()
    {
        return None;
    }
    // Require only ordinary host calling conventions & fixed-arity `ParamKind::Value` with `Ext::None`.
    let call_sig = caller.sig(call_sig_id);
    if (call_sig.bits & SigRec::VARIADIC) != 0 || call_sig.params.len() != call_arg_count {
        return None;
    }
    let callee_sig_idx = callee.head.sig;
    if (callee_sig_idx as usize) >= callee.sigs.len() {
        return None;
    }
    let callee_sig = callee.sig(SigId(callee_sig_idx));
    if (callee_sig.bits & SigRec::VARIADIC) != 0
        || call_sig.conv != callee_sig.conv
        || !matches!(
            Conv::from_byte(call_sig.conv),
            Some(Conv::C | Conv::SysV64 | Conv::Win64 | Conv::Aapcs)
        )
        || call_sig.params.len() != callee_sig.params.len()
        || call_sig.rets.len() != callee_sig.rets.len()
    {
        return None;
    }
    for (cp, ep) in call_sig.params.iter().zip(callee_sig.params.iter()) {
        if cp.ty != ep.ty
            || cp.kind != ParamKind::Value as u8
            || ep.kind != ParamKind::Value as u8
            || cp.ext != Ext::None as u8
            || ep.ext != Ext::None as u8
        {
            return None;
        }
    }
    let expected_ret_count = usize::from(!call_ty.is_none());
    if callee_sig.rets.len() != expected_ret_count {
        return None;
    }
    if let Some(ret_rec) = callee_sig.rets.first() {
        if ret_rec.ty != call_ty.0
            || ret_rec.kind != ParamKind::Value as u8
            || ret_rec.ext != Ext::None as u8
        {
            return None;
        }
    }
    // Verify entry parameter count and exact types match.
    let entry_params = callee.params(Block(0));
    if entry_params.len() != call_arg_count {
        return None;
    }
    for (k, p_inst) in entry_params.clone().enumerate() {
        if callee.ty(Value(p_inst as u32)).0 != call_sig.params[k].ty {
            return None;
        }
    }
    // Reject frame-specific or GPU-shared slot kinds.
    for slot in callee.slots {
        if !matches!(SlotKind::from_byte(slot.kind), Some(SlotKind::Temp | SlotKind::Named)) {
            return None;
        }
    }

    let mut has_return = false;
    // Disallow unwind/coroutine/nested-call/frame-dependent/GPU ops in CPU direct splice.
    for inst in 0..callee.len() {
        let op = callee.op(inst);
        if matches!(
            op,
            Op::Call
                | Op::CallIndirect
                | Op::Invoke
                | Op::InvokeIndirect
                | Op::TailCall
                | Op::TailCallIndirect
                | Op::Resume
                | Op::Suspend
                | Op::Cancelled
                | Op::Asm
                | Op::AsmBr
                | Op::TargetIntrinsic
                | Op::FrameAddress
                | Op::ReturnAddress
                | Op::StackPointer
                | Op::DynAlloca
                | Op::StackSave
                | Op::StackRestore
                | Op::AddrSpaceCast
                | Op::GpuBarrier
                | Op::SubgroupOp
                | Op::GpuBuiltin
                | Op::GpuDiscard
                | Op::GpuDeriv
                | Op::TexSample
                | Op::RayQuery
        ) {
            return None;
        }
        if op == Op::Return {
            has_return = true;
            let mut o = callee.operands(inst);
            let vals = o.values();
            if vals.len() != expected_ret_count {
                return None;
            }
            if let Some(rv) = vals.iter().next() {
                if callee.ty(rv) != call_ty {
                    return None;
                }
            }
        }
    }
    if !has_return {
        return None;
    }
    // Exact instruction growth delta accounting for omitted entry params, removed call,
    // and multi-block splice overhead (synthetic jump + optional continuation param).
    let base_body = (callee.len() - entry_params.len()) as u32;
    let extra = if callee.blocks() == 1 {
        0
    } else {
        1 + u32::from(!call_ty.is_none())
    };
    Some(base_body.saturating_add(extra).saturating_sub(1))
}

/// Splices one validated callee `callee` into `caller` at `(call_block, call_inst)`.
fn splice_one_call<'a>(
    caller: View<'_>,
    call_block: u32,
    call_inst: usize,
    callee: View<'_>,
    alloc: Alloc<'a>,
) -> Result<Func<Alloc<'a>>, StageBOptError> {
    let n_caller_blocks = caller.blocks();
    let n_caller_insts = caller.len();
    let n_callee_blocks = callee.blocks();
    let n_callee_insts = callee.len();

    let call_ty = caller.ty(Value(call_inst as u32));
    let mut call_o = caller.operands(call_inst);
    let _ref_id = call_o.reference();
    let _sig_id = call_o.sig();
    let call_args = call_o.values();

    let callee_entry_params = callee.params(Block(0));
    if call_args.len() != callee_entry_params.len() {
        return Err(StageBOptError::Malformed {
            pass: "pgo_inline",
            detail: "callee entry param count mismatch",
        });
    }

    let caller_cfg = CfgAnalysis::build(&caller, alloc);
    let mut writer = FuncWriter::from_tables(caller, alloc);

    // Import callee stack slots, ranges, and mem_attrs cleanly into caller's metadata tables.
    let slot_offset = writer.func.slots.len() as u32;
    writer.func.slots.extend_from_slice(callee.slots);
    let range_offset = writer.func.ranges.len() as u32;
    writer.func.ranges.extend_from_slice(callee.ranges);
    let attr_offset = writer.func.mem_attrs.len() as u32;
    for &rec in callee.mem_attrs {
        let mut adjusted = rec;
        if adjusted.range != 0 {
            adjusted.range = adjusted.range.saturating_add(range_offset);
        }
        writer.func.mem_attrs.push(adjusted);
    }
    let call_loc = caller.locs[call_inst];

    let mut caller_block_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_caller_blocks) },
        alloc,
    );
    let mut caller_val_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_caller_insts) },
        alloc,
    );
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::new() }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::new() }, alloc);

    let single_block_callee = n_callee_blocks == 1
        && callee.op(callee.terminator(Block(0))) == Op::Return;

    // Emit reachable caller blocks in RPO dominator order so every argument to `call_inst`
    // is guaranteed to already be mapped in `caller_val_map` before reaching `call_block`.
    let mut callee_entry_new = Block(0);
    let mut cont_block_new = Block(0);
    let mut need_multi_block_callee = false;
    let mut caller_args_mapped = guard_vec(
        with alloc = alloc { Vec::with_capacity(call_args.len()) },
        alloc,
    );
    let mut patch_jump_to_callee: Option<FixupSite> = None;

    for &b_u32 in &caller_cfg.rpo {
        let b = b_u32 as usize;
        let new_b = writer.begin_block(caller.block_kind(Block(b_u32)));
        caller_block_map[b] = new_b.0;
        let range = caller.block(Block(b_u32));

        if b_u32 != call_block {
            for inst in range.start..range.end {
                let v = writer.copy_inst_remapped(
                    caller,
                    inst,
                    None,
                    |ov| caller_val_map[ov as usize],
                    |ob| caller_block_map[ob as usize],
                    |s| s,
                    |r| r,
                    |s| s,
                    |a| a,
                    |site, ov| with alloc = alloc { val_fixups.push((site, ov)) },
                    |site, ob| with alloc = alloc { blk_fixups.push((site, ob)) },
                );
                caller_val_map[inst] = v.0;
            }
            continue;
        }

        // Emit instructions before `call_inst`.
        for inst in range.start..call_inst {
            let v = writer.copy_inst_remapped(
                caller,
                inst,
                None,
                |ov| caller_val_map[ov as usize],
                |ob| caller_block_map[ob as usize],
                |s| s,
                |r| r,
                |s| s,
                |a| a,
                |site, ov| with alloc = alloc { val_fixups.push((site, ov)) },
                |site, ob| with alloc = alloc { blk_fixups.push((site, ob)) },
            );
            caller_val_map[inst] = v.0;
        }

        // Capture mapped call argument values (all dominate `call_inst`, already emitted).
        for arg in call_args.iter() {
            let mv = caller_val_map[arg.index()];
            if mv == NONE_U32 {
                return Err(StageBOptError::Malformed {
                    pass: "pgo_inline",
                    detail: "call argument not mapped before call site",
                });
            }
            with alloc = alloc {
                caller_args_mapped.push(mv);
            }
        }

        if single_block_callee {
            // Fast path: splice single-block callee body directly into this block (0 extra blocks!).
            let mut callee_val_map = guard_vec(
                with alloc = alloc { Vec::from_elem(NONE_U32, n_callee_insts) },
                alloc,
            );
            for (k, p_inst) in callee_entry_params.clone().enumerate() {
                callee_val_map[p_inst] = caller_args_mapped[k];
            }
            let c_range = callee.block(Block(0));
            let c_term = c_range.end - 1;
            for c_inst in callee_entry_params.end..c_term {
                let v = writer.copy_inst_remapped(
                    callee,
                    c_inst,
                    None,
                    |cv| callee_val_map[cv as usize],
                    |cb| cb,
                    |s| s + slot_offset,
                    |r| r,
                    |s| s,
                    |a| if a == 0 { 0 } else { a + attr_offset },
                    |_, _| {},
                    |_, _| {},
                );
                // Remap debug location to the caller's call site so callee span indices never
                // index past the caller's `spans` table.
                writer.func.locs[v.index()] = call_loc;
                callee_val_map[c_inst] = v.0;
            }
            // Bind `call_inst` to the callee's return value (if any).
            let mut ro = callee.operands(c_term);
            let rvals = ro.values();
            if let Some(rv) = rvals.iter().next() {
                caller_val_map[call_inst] = callee_val_map[rv.index()];
            }
            // Continue emitting instructions after `call_inst` in the same block!
            for inst in (call_inst + 1)..range.end {
                let v = writer.copy_inst_remapped(
                    caller,
                    inst,
                    None,
                    |ov| caller_val_map[ov as usize],
                    |ob| caller_block_map[ob as usize],
                    |s| s,
                    |r| r,
                    |s| s,
                    |a| a,
                    |site, ov| with alloc = alloc { val_fixups.push((site, ov)) },
                    |site, ob| with alloc = alloc { blk_fixups.push((site, ob)) },
                );
                caller_val_map[inst] = v.0;
            }
        } else {
            // Multi-block callee: terminate `call_block` with `Jump(callee_entry)`, then emit
            // continuation block right after.
            let j_at = writer.jump(Block(NONE_U32), &[], caller.locs[call_inst]);
            patch_jump_to_callee = Some(FixupSite::Extra(j_at));
            need_multi_block_callee = true;

            cont_block_new = writer.begin_block(caller.block_kind(Block(b as u32)));
            if !call_ty.is_none() {
                let ret_param = writer.param(call_ty, caller.locs[call_inst]);
                caller_val_map[call_inst] = ret_param.0;
            }
            for inst in (call_inst + 1)..range.end {
                let v = writer.copy_inst_remapped(
                    caller,
                    inst,
                    None,
                    |ov| caller_val_map[ov as usize],
                    |ob| caller_block_map[ob as usize],
                    |s| s,
                    |r| r,
                    |s| s,
                    |a| a,
                    |site, ov| with alloc = alloc { val_fixups.push((site, ov)) },
                    |site, ob| with alloc = alloc { blk_fixups.push((site, ob)) },
                );
                caller_val_map[inst] = v.0;
            }
        }
    }

    // Emit multi-block callee blocks at the end if needed.
    if need_multi_block_callee {
        let mut callee_block_map = guard_vec(
            with alloc = alloc { Vec::from_elem(NONE_U32, n_callee_blocks) },
            alloc,
        );
        let mut callee_val_map = guard_vec(
            with alloc = alloc { Vec::from_elem(NONE_U32, n_callee_insts) },
            alloc,
        );
        let mut callee_val_fixups = guard_vec(with alloc = alloc { Vec::new() }, alloc);
        let mut callee_blk_fixups = guard_vec(with alloc = alloc { Vec::new() }, alloc);

        for (k, p_inst) in callee_entry_params.clone().enumerate() {
            callee_val_map[p_inst] = caller_args_mapped[k];
        }

        let callee_cfg = CfgAnalysis::build(&callee, alloc);
        for &cb_u32 in &callee_cfg.rpo {
            let cb = cb_u32 as usize;
            let new_cb = writer.begin_block(callee.block_kind(Block(cb_u32)));
            callee_block_map[cb] = new_cb.0;
            if cb == 0 {
                callee_entry_new = new_cb;
            }
            let c_range = callee.block(Block(cb_u32));
            let start = if cb == 0 { callee_entry_params.end } else { c_range.start };
            for c_inst in start..c_range.end {
                if c_inst == c_range.end - 1 && callee.op(c_inst) == Op::Return {
                    let mut ro = callee.operands(c_inst);
                    let rvals = ro.values();
                    if let Some(rv) = rvals.iter().next() {
                        let mapped = callee_val_map[rv.index()];
                        let j_at = writer.jump(cont_block_new, &[Value(mapped)], call_loc);
                        if mapped == NONE_U32 {
                            with alloc = alloc {
                                callee_val_fixups.push((FixupSite::Extra(j_at + 2), rv.0));
                            }
                        }
                    } else {
                        let _ = writer.jump(cont_block_new, &[], call_loc);
                    }
                    continue;
                }
                let v = writer.copy_inst_remapped(
                    callee,
                    c_inst,
                    None,
                    |cv| callee_val_map[cv as usize],
                    |ob| callee_block_map[ob as usize],
                    |s| s + slot_offset,
                    |r| r,
                    |s| s,
                    |a| if a == 0 { 0 } else { a + attr_offset },
                    |site, cv| with alloc = alloc { callee_val_fixups.push((site, cv)) },
                    |site, ob| with alloc = alloc { callee_blk_fixups.push((site, ob)) },
                );
                writer.func.locs[v.index()] = call_loc;
                callee_val_map[c_inst] = v.0;
            }
        }

        for &(site, old_v) in callee_val_fixups.as_slice() {
            writer.patch(site, callee_val_map[old_v as usize]);
        }
        for &(site, old_b) in callee_blk_fixups.as_slice() {
            writer.patch(site, callee_block_map[old_b as usize]);
        }
        if let Some(site) = patch_jump_to_callee {
            writer.patch(site, callee_entry_new.0);
        }
    }

    for &(site, old_v) in val_fixups.as_slice() {
        writer.patch(site, caller_val_map[old_v as usize]);
    }
    for &(site, old_b) in blk_fixups.as_slice() {
        writer.patch(site, caller_block_map[old_b as usize]);
    }

    writer.finish_verified("pgo_inline")
}

/// Performs PGO-guided hot inlining on Stage B `view`, prioritizing hot/in-loop small/medium
/// callees while strictly refusing cold and panic callees (`#[cold]`, `core::panicking::*`,
/// `unwrap_failed`, `Flags::COLD`).
pub fn inline_hot_calls<'a, C: CalleeProvider>(
    view: View<'_>,
    profile: PgoProfileView<'_>,
    callees: &C,
    config: PgoInlineOutlineConfig,
    alloc: Alloc<'a>,
) -> Result<InlineHotOutput<'a>, StageBOptError> {
    verify_in(view, alloc).map_err(|error| StageBOptError::Verify {
        pass: "pgo_inline_entry",
        error,
    })?;

    let mut current = view.to_func_in(alloc);
    let mut hot_inlines = 0u32;
    let mut total_growth = 0u32;
    let mut changed = false;

    for _ in 0..config.max_inlines_per_func {
        // Profile IDs correspond to the original `view`; once an inline rewrites indices,
        // fall back cleanly to static loop-depth heuristics until provenance remapping lands.
        let active_profile = if changed { PgoProfileView::default() } else { profile };
        let cur_view = current.view();
        let cfg = CfgAnalysis::build(&cur_view, alloc);
        let loops = cfg.loops(alloc);
        let cold_blocks = guard_vec(
            classify_cold_blocks(cur_view, &cfg, active_profile, callees, config, alloc),
            alloc,
        );

        let mut best: Option<InlineCandidate<'_>> = None;
        for &b_u32 in &cfg.rpo {
            if cold_blocks[b_u32 as usize] {
                // Never inline call sites sitting inside cold/panic blocks (keeps L1i compact).
                continue;
            }
            let loop_depth = loops.depth(b_u32);
            let range = cur_view.block(Block(b_u32));
            for inst in range.start..range.end {
                if cur_view.op(inst) != Op::Call {
                    continue;
                }
                if is_call_cold_or_panic(cur_view, inst, callees) {
                    continue;
                }
                let mut o = cur_view.operands(inst);
                let ref_id = o.reference();
                let sig_id = o.sig();
                let call_arg_count = o.values().len();
                let Some(info) = callees.lookup_callee(ref_id) else {
                    continue;
                };
                if info.is_cold
                    || info.is_panic
                    || (info.view.head.attrs & FnAttrs::COLD != 0)
                    || is_cold_or_panic_name(info.name)
                {
                    continue;
                }
                if verify_in(info.view, alloc).is_err() {
                    continue;
                }
                let call_ty = cur_view.ty(Value(inst as u32));
                let Some(growth_delta) = callee_is_inlineable(
                    cur_view,
                    sig_id,
                    call_ty,
                    call_arg_count,
                    info.view,
                    config.max_callee_insts,
                ) else {
                    continue;
                };
                if total_growth.saturating_add(growth_delta) > config.max_total_growth {
                    continue;
                }

                // Prefer positional observations. Function entry weight also estimates
                // entry-block hotness when the profile contains body observations only.
                let explicit_weight = active_profile
                    .call_site_count(inst as u32)
                    .or_else(|| active_profile.block_count(b_u32))
                    .or_else(|| {
                        (b_u32 == 0 && active_profile.entry_count > 0)
                            .then_some(active_profile.entry_count)
                    });
                let (site_weight, is_hot) = match explicit_weight {
                    Some(w) => (w, w >= config.hot_site_threshold),
                    None => {
                        let static_w = 10u64.saturating_pow(loop_depth.min(4));
                        let hot = loop_depth > 0 || (info.view.len() as u32) <= config.tiny_callee_insts;
                        (static_w, hot)
                    }
                };
                if !is_hot {
                    continue;
                }

                let hot_term = (site_weight.min(1_000_000) as i64).saturating_mul(8);
                let loop_bonus = i64::from(loop_depth).saturating_mul(64);
                let single_bonus = if info.view.blocks() == 1 { 32i64 } else { 0 };
                let score = hot_term + loop_bonus + single_bonus - i64::from(growth_delta);

                let cand = InlineCandidate {
                    call_block: b_u32,
                    call_inst: inst,
                    callee: info.view,
                    score,
                    growth_delta,
                };
                let better = match best {
                    None => true,
                    Some(prev) => {
                        cand.score > prev.score
                            || (cand.score == prev.score && cand.call_inst < prev.call_inst)
                    }
                };
                if better {
                    best = Some(cand);
                }
            }
        }

        let Some(chosen) = best else {
            break;
        };
        current = splice_one_call(cur_view, chosen.call_block, chosen.call_inst, chosen.callee, alloc)?;
        hot_inlines = hot_inlines.saturating_add(1);
        total_growth = total_growth.saturating_add(chosen.growth_delta);
        changed = true;
    }

    Ok(InlineHotOutput { func: current, hot_inlines, changed })
}

// ---------------------------------------------------------------------------
// Pass 4: Cold / Panic Basic-Block Outlining (Hot Contiguous + Cold Tail)
// ---------------------------------------------------------------------------

/// Reorders basic blocks so all hot blocks sit contiguously from entry block `0` in RPO order
/// and all cold/panic/trap blocks are packed contiguously at the tail marked `BlockKind::Cold`
/// (signaling `.text.unlikely` / end-of-function layout with zero taken branches across hot
/// panic checks).
pub fn outline_cold_blocks<'a, C: CalleeProvider>(
    view: View<'_>,
    profile: PgoProfileView<'_>,
    callees: &C,
    config: PgoInlineOutlineConfig,
    alloc: Alloc<'a>,
) -> Result<ColdOutlineOutput<'a>, StageBOptError> {
    verify_in(view, alloc).map_err(|error| StageBOptError::Verify {
        pass: "pgo_outline_entry",
        error,
    })?;

    let n_blocks = view.blocks();
    let n_insts = view.len();
    if n_blocks <= 1 || n_insts == 0 {
        return Ok(ColdOutlineOutput {
            func: view.to_func_in(alloc),
            cold_blocks_outlined: 0,
            cold_tail_start: None,
            changed: false,
        });
    }

    let cfg = CfgAnalysis::build(&view, alloc);
    let is_cold = guard_vec(
        classify_cold_blocks(view, &cfg, profile, callees, config, alloc),
        alloc,
    );

    let mut hot_order = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks) }, alloc);
    let mut cold_order = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks) }, alloc);
    for &b_u32 in &cfg.rpo {
        if b_u32 == 0 || !is_cold[b_u32 as usize] {
            with alloc = alloc {
                hot_order.push(b_u32);
            }
        } else {
            with alloc = alloc {
                cold_order.push(b_u32);
            }
        }
    }

    if cold_order.is_empty() {
        return Ok(ColdOutlineOutput {
            func: view.to_func_in(alloc),
            cold_blocks_outlined: 0,
            cold_tail_start: None,
            changed: false,
        });
    }

    let cold_tail_start = hot_order.len() as u32;
    let cold_count = cold_order.len() as u32;

    // Combine into final layout order: `[hot RPO..., cold RPO...]`.
    let mut new_order = guard_vec(
        with alloc = alloc { Vec::with_capacity(hot_order.len() + cold_order.len()) },
        alloc,
    );
    with alloc = alloc {
        new_order.extend_from_slice(hot_order.as_slice());
        new_order.extend_from_slice(cold_order.as_slice());
    }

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

    let mut any_change = new_order.len() != n_blocks;
    for (new_idx, &old_b) in new_order.as_slice().iter().enumerate() {
        let orig_kind = view.block_kind(Block(old_b));
        let final_kind = if (new_idx as u32) >= cold_tail_start && !orig_kind.is_landing() {
            BlockKind::Cold
        } else {
            orig_kind
        };
        if new_idx != old_b as usize || final_kind != orig_kind {
            any_change = true;
        }
        let new_b = writer.begin_block(final_kind);
        block_map[old_b as usize] = new_b.0;

        let range = view.block(Block(old_b));
        for inst in range.start..range.end {
            // Attach branch expectation hints on hot -> cold guards (preserving `UNPREDICTABLE`)
            // so straight-line hot paths avoid taken branches across panic/error checks.
            let mut flags_override = None;
            if inst == range.end - 1 && view.op(inst) == Op::Br && !is_cold[old_b as usize] {
                let orig_flags = view.flags(inst);
                if !orig_flags.contains(Flags::UNPREDICTABLE) {
                    let mut o = view.operands(inst);
                    let _ = o.value();
                    let then_b = o.target().block.0;
                    let else_b = o.target().block.0;
                    if then_b != else_b {
                        let then_cold = is_cold[then_b as usize];
                        let else_cold = is_cold[else_b as usize];
                        let desired = if !then_cold && else_cold {
                            Some(Flags::EXPECT_TRUE)
                        } else if then_cold && !else_cold {
                            Some(Flags::EXPECT_FALSE)
                        } else {
                            None
                        };
                        if let Some(d) = desired {
                            if orig_flags != d {
                                flags_override = Some(d);
                                any_change = true;
                            }
                        }
                    }
                }
            }

            let v = writer.copy_inst_remapped(
                view,
                inst,
                flags_override,
                |ov| val_map[ov as usize],
                |ob| block_map[ob as usize],
                |s| s,
                |r| r,
                |s| s,
                |a| a,
                |site, ov| with alloc = alloc { val_fixups.push((site, ov)) },
                |site, ob| with alloc = alloc { blk_fixups.push((site, ob)) },
            );
            val_map[inst] = v.0;
        }
    }

    for &(site, old_v) in val_fixups.as_slice() {
        writer.patch(site, val_map[old_v as usize]);
    }
    for &(site, old_b) in blk_fixups.as_slice() {
        writer.patch(site, block_map[old_b as usize]);
    }

    let func = writer.finish_verified("pgo_outline")?;
    Ok(ColdOutlineOutput {
        func,
        cold_blocks_outlined: cold_count,
        cold_tail_start: Some(cold_tail_start),
        changed: any_change,
    })
}
