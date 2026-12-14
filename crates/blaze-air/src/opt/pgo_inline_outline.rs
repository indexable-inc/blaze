//! PGO-Guided Hot Inlining + Cold/Panic Basic-Block Outlining on Stage B AIR/LIR.
//!
//! Consumes normalized hotness weights via [`PgoProfileView`] (matching F4's `BPG3` counters)
//! and falls back deterministically to static loop-depth + `#[cold]`/panic heuristics when PGO
//! data is absent:
//! - **Hot Inlining ([`inline_hot_calls`]):** prioritizes small/medium hot callees inside hot
//!   loops while strictly refusing cold/panic callees (`core::panicking::*`, `#[cold]`,
//!   `unwrap_failed`, `Flags::COLD`) to preserve compact L1i hot code.
//! - **Cold/Panic Outlining ([`outline_cold_blocks`]):** extracts disjoint slow paths or
//!   rejoining cold regions, then packs cold blocks after the hot RPO layout with branch hints.
#![blaze::sans_io]

use blaze_lir::cfg::CfgAnalysis;
use blaze_lir::func::{
    BlockKind, Conv, Ext, FnAttrs, Inline, ParamKind, ParamRec, RefId, RefKind, RefRec,
    SigId, SigRec, SlotKind,
};
use blaze_lir::op::{Target, Word, walk};
use blaze_lir::{Block, Flags, Func, Layout, Op, Ty, Value, View, verify_in};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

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

    /// Resolve a reference in the function that owns its reference table.
    fn lookup_callee_from(&self, _caller: View<'_>, ref_id: RefId) -> Option<CalleeInfo<'_>> {
        self.lookup_callee(ref_id)
    }

    /// Rust call directories can name the interpreter's allocator intrinsics.
    fn models_rust_allocators(&self) -> bool {
        true
    }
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
    pub enable_fastpath_split: bool,
    pub enable_sese_outline: bool,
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
            enable_fastpath_split: true,
            enable_sese_outline: true,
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
            enable_fastpath_split: true,
            enable_sese_outline: true,
        }
    }
}

/// Telemetry counters for the PGO inline + cold outline pass.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PgoInlineOutlineStats {
    pub pgo_hot_inlines: u32,
    pub cold_blocks_outlined: u32,
    pub fastpath_splits: u32,
    pub sese_cold_outlined: u32,
}

/// Output of [`inline_hot_calls`].
pub struct InlineHotOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub hot_inlines: u32,
    pub changed: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutlinedKind {
    FastPathSlow,
    SeseCold(u32),
}

/// A helper body paired with its reference in the rewritten caller.
pub struct OutlinedHelper<'a> {
    pub kind: OutlinedKind,
    pub ref_id: RefId,
    pub func: Func<Alloc<'a>>,
}

/// Output of [`outline_cold_blocks`]. Bind all helper references before executing the caller.
pub struct ColdOutlineOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub cold_blocks_outlined: u32,
    pub fastpath_splits: u32,
    pub sese_cold_outlined: u32,
    pub outlined_helpers: Vec<OutlinedHelper<'a>>,
    /// Block index in `func` where the trailing `BlockKind::Cold` region begins, if any.
    pub cold_tail_start: Option<u32>,
    pub changed: bool,
}

impl<'a> ColdOutlineOutput<'a> {
    /// Releases the helper bodies when they are no longer needed.
    pub fn drop_helpers_with(self, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
        drop_outlined_helpers(self.outlined_helpers, alloc);
        self.func
    }
}

pub fn drop_outlined_helpers<'a>(mut helpers: Vec<OutlinedHelper<'a>>, alloc: Alloc<'a>) {
    // The capability vector's DropWith frees its buffer. Drop the owned bodies first.
    helpers.clear();
    helpers.drop_with(alloc);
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
    if let Some(info) = callees.lookup_callee_from(view, ref_id) {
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

    // Pre-index PGO block & branch weights in O(n_blocks + |profile|) so neither Phase 1 nor the
    // monotone fixpoint loop ever performs O(B * |profile|) / O(B * E * |branches|) linear scans.
    let block_counts = guard_vec(
        if profile.entry_count >= 10 && !profile.blocks.is_empty() {
            let mut tbl = with alloc = alloc { Vec::from_elem(None::<u64>, n_blocks) };
            for w in profile.blocks {
                if let Some(slot) = tbl.get_mut(w.block as usize)
                    && slot.is_none()
                {
                    *slot = Some(w.count);
                }
            }
            tbl
        } else {
            Vec::new()
        },
        alloc,
    );
    let branch_counts = guard_vec(
        if !profile.branches.is_empty() {
            let mut tbl = with alloc = alloc { Vec::from_elem(None::<(u64, u64)>, n_blocks) };
            for w in profile.branches {
                if let Some(slot) = tbl.get_mut(w.block as usize)
                    && slot.is_none()
                {
                    *slot = Some((w.taken_count, w.not_taken_count));
                }
            }
            tbl
        } else {
            Vec::new()
        },
        alloc,
    );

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
            && let Some(bc) = block_counts.get(b).copied().flatten()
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
        if let Some((taken, not_taken)) = branch_counts.get(pred as usize).copied().flatten() {
            let total = u128::from(taken) + u128::from(not_taken);
            let edge_c = u128::from(if succ == then_b { taken } else { not_taken });
            if total >= 10
                && edge_c * 100 < total.saturating_mul(u128::from(config.cold_percent_threshold))
            {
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
        || callee.features != caller.features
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
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_caller_insts / 4 + 8) }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_caller_blocks + 8) }, alloc);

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
        let mut callee_val_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_callee_insts / 4 + 8) }, alloc);
        let mut callee_blk_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_callee_blocks + 8) }, alloc);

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
    let (output, hot_inlines) = inline_changes::<C>(view, profile, callees, config, alloc)?;
    Ok(InlineHotOutput {
        changed: output.is_some(),
        func: output.unwrap_or_else(|| view.to_func_in(alloc)),
        hot_inlines,
    })
}

pub(super) fn inline_changes<'a, C: CalleeProvider>(
    view: View<'_>,
    profile: PgoProfileView<'_>,
    callees: &C,
    config: PgoInlineOutlineConfig,
    alloc: Alloc<'a>,
) -> super::PassResult<'a, u32> {
    verify_in(view, alloc).map_err(|error| StageBOptError::Verify {
        pass: "pgo_inline_entry",
        error,
    })?;

    let mut current: Option<Func<Alloc<'a>>> = None;
    let mut hot_inlines = 0u32;
    let mut total_growth = 0u32;

    for _ in 0..config.max_inlines_per_func {
        // Profile IDs correspond to the original `view`; once an inline rewrites indices,
        // fall back cleanly to static loop-depth heuristics until provenance remapping lands.
        let active_profile = if current.is_some() { PgoProfileView::default() } else { profile };
        let cur_view = current.as_ref().map_or(view, Func::view);
        let cfg = CfgAnalysis::build(&cur_view, alloc);
        let loops = cfg.loops(alloc);
        let cold_blocks = guard_vec(
            classify_cold_blocks(cur_view, &cfg, active_profile, callees, config, alloc),
            alloc,
        );
        let site_counts = guard_vec(
            if !active_profile.call_sites.is_empty() {
                let mut tbl = with alloc = alloc { Vec::from_elem(None::<u64>, cur_view.len()) };
                for w in active_profile.call_sites {
                    if let Some(slot) = tbl.get_mut(w.inst as usize)
                        && slot.is_none()
                    {
                        *slot = Some(w.count);
                    }
                }
                tbl
            } else {
                Vec::new()
            },
            alloc,
        );
        let block_counts = guard_vec(
            if !active_profile.blocks.is_empty() {
                let mut tbl = with alloc = alloc { Vec::from_elem(None::<u64>, cur_view.blocks()) };
                for w in active_profile.blocks {
                    if let Some(slot) = tbl.get_mut(w.block as usize)
                        && slot.is_none()
                    {
                        *slot = Some(w.count);
                    }
                }
                tbl
            } else {
                Vec::new()
            },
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
                let Some(info) = callees.lookup_callee_from(cur_view, ref_id) else {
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
                let explicit_weight = site_counts
                    .get(inst)
                    .copied()
                    .flatten()
                    .or_else(|| block_counts.get(b_u32 as usize).copied().flatten())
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
        current = Some(splice_one_call(
            cur_view, chosen.call_block, chosen.call_inst, chosen.callee, alloc,
        )?);
        hot_inlines = hot_inlines.saturating_add(1);
        total_growth = total_growth.saturating_add(chosen.growth_delta);
    }

    Ok((current, hot_inlines))
}

// ---------------------------------------------------------------------------
// Pass 4: Cold / Panic Basic-Block Outlining (Hot Contiguous + Cold Tail)
// ---------------------------------------------------------------------------

const MAX_OUTLINE_INPUTS: usize = 8;
const MAX_SESE_REGIONS: u32 = 4;

struct LiveIns {
    values: [Value; MAX_OUTLINE_INPUTS],
    len: usize,
}

impl LiveIns {
    fn new() -> Self {
        Self { values: [Value(NONE_U32); MAX_OUTLINE_INPUTS], len: 0 }
    }

    fn as_slice(&self) -> &[Value] {
        &self.values[..self.len]
    }

    fn insert(&mut self, view: View<'_>, value: Value) -> Option<()> {
        if self.as_slice().contains(&value) {
            return Some(());
        }
        if self.len == MAX_OUTLINE_INPUTS || !outline_scalar(view.ty(value)) {
            return None;
        }
        self.values[self.len] = value;
        self.len += 1;
        Some(())
    }
}

fn outline_scalar(ty: Ty) -> bool {
    ty.compound_row().is_none() && ty.is_scalar() && !ty.is_handle()
}

fn try_value_operands(
    view: View<'_>,
    inst: usize,
    mut visit: impl FnMut(Value) -> Option<()>,
) -> Option<()> {
    let data_field;
    let (words, fields) = match view.op(inst).info().layout {
        Layout::None => return Some(()),
        Layout::Data(field) => {
            data_field = [field];
            (core::slice::from_ref(&view.data[inst]), &data_field[..])
        }
        Layout::Extra(fields) => (&view.extra[view.data[inst] as usize..], fields),
    };
    walk(words, fields, Ty(view.tys[inst]), view.tys, &mut |word| {
        if let Word::Value(value) = word {
            visit(Value(value)).ok_or(())?;
        }
        Ok::<(), ()>(())
    })
    .ok()
    .map(|_| ())
}

fn outline_frame_op(op: Op) -> bool {
    matches!(
        op,
        Op::SlotAddr
            | Op::SlotLive
            | Op::SlotDead
            | Op::FrameAddress
            | Op::ReturnAddress
            | Op::StackPointer
            | Op::DynAlloca
            | Op::StackSave
            | Op::StackRestore
            | Op::Invoke
            | Op::InvokeIndirect
            | Op::Resume
            | Op::Suspend
            | Op::Cancelled
            | Op::Asm
            | Op::AsmBr
    )
}

fn host_outline_abi(view: View<'_>) -> bool {
    matches!(
        Conv::from_byte(view.sig(SigId(view.head.sig)).conv),
        Some(Conv::C | Conv::SysV64 | Conv::Win64 | Conv::Aapcs)
    ) && view.head.attrs & FnAttrs::NAKED == 0
}

/// Mark a successor closure, optionally stopping at the proposed SESE rejoin.
fn mark_region(
    cfg: &CfgAnalysis<Alloc<'_>>,
    root: u32,
    stop: u32,
    members: &mut [bool],
    work: &mut Vec<u32>,
    alloc: Alloc<'_>,
) {
    members.fill(false);
    members[root as usize] = true;
    with alloc = alloc { work.push(root) };
    while let Some(block) = work.pop() {
        for &succ in cfg.succs(block) {
            if succ != stop && !members[succ as usize] {
                members[succ as usize] = true;
                with alloc = alloc { work.push(succ) };
            }
        }
    }
}

struct Rejoin<'v> {
    target: Target<'v>,
    result_arg: Option<usize>,
}

enum OutlineExit<'v> {
    Tail(Target<'v>),
    Rejoin(Rejoin<'v>),
}

struct OutlineRegion<'v, 'r> {
    entry: Block,
    members: &'r [bool],
    inputs: LiveIns,
    exit: OutlineExit<'v>,
}

fn shares_local_data(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    members: &[bool],
    alloc: Alloc<'_>,
) -> bool {
    if view.datas.is_empty() {
        return false;
    }
    let mut outlined = guard_vec(with alloc = alloc { Vec::from_elem(false, view.datas.len()) }, alloc);
    let data_places = |block| {
        view.block(Block(block)).filter_map(move |inst| {
            if view.op(inst) != Op::DataAddr {
                return None;
            }
            let reference = view.reference(view.operands(inst).reference());
            (reference.kind == RefKind::Data as u32).then_some(reference.place as usize)
        })
    };
    for &block in cfg.rpo.iter().filter(|&&b| members[b as usize]) {
        for place in data_places(block) {
            outlined[place] = true;
        }
    }
    cfg.rpo.iter().copied().filter(|&b| !members[b as usize]).any(|block| {
        data_places(block).any(|place| outlined[place])
    })
}

fn split_frameless_fastpath<'a, C: CalleeProvider>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    is_cold: &mut Vec<bool>,
    profile: PgoProfileView<'_>,
    callees: &C,
    config: PgoInlineOutlineConfig,
    alloc: Alloc<'a>,
) -> Result<Option<(Func<Alloc<'a>>, OutlinedHelper<'a>)>, StageBOptError> {
    if view.blocks() < 3 || !host_outline_abi(view) || view.head.attrs & FnAttrs::COLD != 0 {
        return Ok(None);
    }
    let own = view.sig(SigId(view.head.sig));
    // Win64 has shared argument slots and requires caller-provided shadow space.
    if own.bits & SigRec::VARIADIC != 0
        || Conv::from_byte(own.conv) == Some(Conv::Win64)
        || own.params.iter().any(|param| param.kind != ParamKind::Value as u8)
    {
        return Ok(None);
    }
    let entry = view.block(Block(0));
    let terminator = entry.end - 1;
    let prevents_leaf = |op| {
        outline_frame_op(op)
            || matches!(
                op,
                Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect
                    | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::TlsAddr
            )
    };
    if view.op(terminator) != Op::Br || entry.clone().any(|i| prevents_leaf(view.op(i))) {
        return Ok(None);
    }
    let mut operands = view.operands(terminator);
    let _ = operands.value();
    let then_target = operands.target();
    let else_target = operands.target();
    if then_target.block == else_target.block {
        return Ok(None);
    }

    let mut then_blocks = guard_vec(with alloc = alloc { Vec::from_elem(false, view.blocks()) }, alloc);
    let mut else_blocks = guard_vec(with alloc = alloc { Vec::from_elem(false, view.blocks()) }, alloc);
    let mut work = guard_vec(with alloc = alloc { Vec::new() }, alloc);
    mark_region(cfg, then_target.block.0, NONE_U32, &mut then_blocks, &mut work, alloc);
    mark_region(cfg, else_target.block.0, NONE_U32, &mut else_blocks, &mut work, alloc);
    if then_blocks[0]
        || else_blocks[0]
        || then_blocks.iter().zip(else_blocks.iter()).any(|(&t, &e)| t && e)
    {
        return Ok(None);
    }

    for (slow, fast, slow_blocks, fast_blocks) in [
        (then_target, else_target, then_blocks.as_slice(), else_blocks.as_slice()),
        (else_target, then_target, else_blocks.as_slice(), then_blocks.as_slice()),
    ] {
        let cold_by_branch = profile.branch_counts(0).is_some_and(|(taken, not_taken)| {
            let slow_count = if slow.block == then_target.block { taken } else { not_taken };
            let total = u128::from(taken) + u128::from(not_taken);
            total > 0
                && u128::from(slow_count) * 100
                    < total.saturating_mul(u128::from(config.cold_percent_threshold))
        });
        let cold_by_block = profile.block_count(slow.block.0).is_some_and(|count| {
            profile.block_count(fast.block.0).or((profile.entry_count > 0).then_some(profile.entry_count))
                .is_some_and(|hot| {
                    u128::from(count) * 100
                        < u128::from(hot) * u128::from(config.cold_percent_threshold)
                })
        });
        let fast_root = view.block(fast.block);
        let cold_by_callee = fast_root.len() <= 8
            && view.op(fast_root.end - 1) == Op::Return
            && view.block(slow.block).any(|i| {
                view.op(i) == Op::Call && is_call_cold_or_panic(view, i, callees)
            });
        if !(is_cold[slow.block.index()] || cold_by_branch || cold_by_block || cold_by_callee) {
            continue;
        }

        let mut has_call = false;
        let valid_paths = cfg.rpo.iter().copied().all(|block| {
            if fast_blocks[block as usize] {
                return !view.block_kind(Block(block)).is_landing()
                    && view.block(Block(block)).all(|i| !prevents_leaf(view.op(i)));
            }
            if slow_blocks[block as usize] {
                return !view.block_kind(Block(block)).is_landing()
                    && view.block(Block(block)).all(|i| {
                        let op = view.op(i);
                        has_call |= matches!(op, Op::Call | Op::CallIndirect);
                        !outline_frame_op(op)
                    });
            }
            true
        });
        if !valid_paths || !has_call {
            continue;
        }

        let mut inputs = LiveIns::new();
        let valid_inputs = slow.args.iter().all(|v| inputs.insert(view, v).is_some())
            && cfg.rpo.iter().copied().filter(|&b| slow_blocks[b as usize]).all(|b| {
                view.block(Block(b)).all(|i| {
                    try_value_operands(view, i, |v| {
                        if entry.contains(&v.index()) {
                            inputs.insert(view, v)?;
                        }
                        Some(())
                    }).is_some()
                })
            });
        if valid_inputs && fastpath_register_inputs(view, inputs.as_slice())
            && !shares_local_data(view, cfg, slow_blocks, alloc)
        {
            let region = OutlineRegion {
                entry: slow.block,
                members: slow_blocks,
                inputs,
                exit: OutlineExit::Tail(slow),
            };
            return rewrite_outline(view, cfg, is_cold, region, OutlinedKind::FastPathSlow, alloc)
                .map(Some);
        }
    }
    Ok(None)
}

fn fastpath_register_inputs(view: View<'_>, inputs: &[Value]) -> bool {
    let mut gp_regs = 0;
    let mut fp_regs = 0;
    for &input in inputs {
        let ty = view.ty(input);
        if !outline_scalar(ty) {
            return false;
        }
        match ty {
            Ty::I128 => gp_regs += 2,
            Ty::F16 | Ty::F32 | Ty::F64 => fp_regs += 1,
            _ if ty.is_int() || ty.is_ptr() => gp_regs += 1,
            _ => return false,
        }
    }
    // Use the smaller of the SysV and AAPCS64 register banks.
    gp_regs <= 6 && fp_regs <= 8
}

fn for_each_plain_target<'v>(view: View<'v>, inst: usize, mut visit: impl FnMut(Target<'v>)) {
    let mut operands = view.operands(inst);
    match view.op(inst) {
        Op::Jump => visit(operands.target()),
        Op::Br => {
            let _ = operands.value();
            visit(operands.target());
            visit(operands.target());
        }
        Op::Switch => {
            let scrutinee = operands.value();
            visit(operands.target());
            for (_, target) in operands.cases(scrutinee) {
                visit(target);
            }
        }
        _ => {}
    }
}

fn find_sese_interface<'v>(
    view: View<'v>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    members: &[bool],
    entry: Block,
    rejoin: Block,
    first_helper_ref: usize,
) -> Option<(LiveIns, Rejoin<'v>)> {
    let is_member = |b: u32| members[b as usize];
    let defined_inside = |v: Value| {
        let block = view.block_starts.partition_point(|&start| start <= v.0) - 1;
        members[block]
    };
    let mut inputs = LiveIns::new();
    let entry_params = view.params(entry);
    let preds = cfg.preds(entry.0);
    // A non-fused entry still needs every argument for the helper's initial jump.
    if preds.iter().copied().any(is_member) {
        for i in entry_params.clone() {
            inputs.insert(view, Value(i as u32))?;
        }
    }
    let mut instr_count = 0usize;
    let mut boundary: Option<Rejoin<'v>> = None;
    for &b in &cfg.rpo {
        if !is_member(b) {
            // Region definitions may leave only as operands of edges inside the region.
            for i in view.block(Block(b)) {
                try_value_operands(view, i, |v| (!defined_inside(v)).then_some(()))?;
            }
            continue;
        }

        let block = Block(b);
        let successors = cfg.succs(b);
        if !matches!(view.block_kind(block), BlockKind::Normal | BlockKind::Cold)
            || !cfg.dominates(entry.0, b)
            || (block != entry && cfg.preds(b).iter().copied().any(|p| !is_member(p)))
            || successors.is_empty()
            || successors.iter().copied().any(|s| s != rejoin.0 && !is_member(s))
        {
            return None;
        }
        let instructions = view.block(block);
        let term = instructions.end - 1;
        if !matches!(view.op(term), Op::Jump | Op::Br | Op::Switch) {
            return None;
        }
        instr_count += instructions.len() - view.params(block).len();
        for i in instructions {
            let op = view.op(i);
            if outline_frame_op(op)
                || matches!(op, Op::TailCall | Op::TailCallIndirect)
                || (op == Op::Call && view.operands(i).reference().index() >= first_helper_ref)
            {
                return None;
            }
            try_value_operands(view, i, |v| {
                if !defined_inside(v) || entry_params.contains(&v.index()) {
                    inputs.insert(view, v)?;
                }
                Some(())
            })?;
        }

        let mut valid = true;
        for_each_plain_target(view, term, |target| {
            if target.block != rejoin || !valid {
                return;
            }
            let mut result_arg = None;
            for (index, v) in target.args.iter().enumerate() {
                if defined_inside(v) {
                    if result_arg.is_some() || !outline_scalar(view.ty(v)) {
                        valid = false;
                        return;
                    }
                    result_arg = Some(index);
                }
            }
            if let Some(first) = &boundary {
                // Every exit supplies the same caller operands in the non-result positions.
                valid = first.result_arg == result_arg
                    && first.target.args.iter().zip(target.args.iter()).enumerate().all(
                        |(index, (a, b))| Some(index) == result_arg || a == b,
                    );
            } else {
                boundary = Some(Rejoin { target, result_arg });
            }
        });
        if !valid {
            return None;
        }
    }
    (instr_count >= 2).then_some((inputs, boundary?))
}

fn outline_sese_cold_regions<'a>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    is_cold: &mut Vec<bool>,
    index: u32,
    first_helper_ref: usize,
    alloc: Alloc<'a>,
) -> Result<Option<(Func<Alloc<'a>>, OutlinedHelper<'a>)>, StageBOptError> {
    if view.blocks() < 3 || !host_outline_abi(view) {
        return Ok(None);
    }
    let is_entry = |b: u32, cold: &[bool]| {
        cold[b as usize]
            && matches!(view.block_kind(Block(b)), BlockKind::Normal | BlockKind::Cold)
            && cfg.preds(b).iter().any(|&p| !cold[p as usize])
    };
    if !cfg.rpo.iter().copied().any(|b| is_entry(b, is_cold)) {
        return Ok(None);
    }
    let virtual_exit = view.blocks() as u32;
    // CfgAnalysis runs bounded CHK in RPO. The reverse root reaches only blocks with
    // a path to a normal function exit, so traps and unwind exits do not seed its tree.
    let postdom = CfgAnalysis::build_from_edges(
        view.blocks() + 1,
        virtual_exit,
        |b, visit| {
            if b == virtual_exit {
                for &exit in &cfg.rpo {
                    if matches!(
                        view.op(view.terminator(Block(exit))),
                        Op::Return | Op::TailCall | Op::TailCallIndirect
                    ) {
                        visit(exit);
                    }
                }
            } else {
                for &pred in cfg.preds(b) {
                    visit(pred);
                }
            }
        },
        alloc,
    );
    let mut members = guard_vec(with alloc = alloc { Vec::from_elem(false, view.blocks()) }, alloc);
    let mut work = guard_vec(with alloc = alloc { Vec::new() }, alloc);
    for &entry in &cfg.rpo {
        if !is_entry(entry, is_cold) || !postdom.is_reachable(entry) {
            continue;
        }
        let mut rejoin = postdom.idom(entry);
        while rejoin < virtual_exit && is_cold[rejoin as usize] {
            rejoin = postdom.idom(rejoin);
        }
        if rejoin >= virtual_exit {
            continue;
        }
        mark_region(cfg, entry, rejoin, &mut members, &mut work, alloc);
        if members.iter().zip(is_cold.iter()).any(|(&member, &cold)| member && !cold) {
            continue;
        }
        let Some((inputs, boundary)) =
            find_sese_interface(view, cfg, &members, Block(entry), Block(rejoin), first_helper_ref)
        else {
            continue;
        };
        if shares_local_data(view, cfg, &members, alloc) {
            continue;
        }
        let region = OutlineRegion {
            entry: Block(entry),
            members: &members,
            inputs,
            exit: OutlineExit::Rejoin(boundary),
        };
        return rewrite_outline(view, cfg, is_cold, region, OutlinedKind::SeseCold(index), alloc)
            .map(Some);
    }
    Ok(None)
}

struct OutlineRemap {
    blocks: Vec<u32>,
    values: Vec<u32>,
    block_fixups: Vec<(FixupSite, u32)>,
    value_fixups: Vec<(FixupSite, u32)>,
}

impl OutlineRemap {
    fn new(view: View<'_>, alloc: Alloc<'_>) -> Self {
        with alloc = alloc {
            Self {
                blocks: Vec::from_elem(NONE_U32, view.blocks()),
                values: Vec::from_elem(NONE_U32, view.len()),
                block_fixups: Vec::new(),
                value_fixups: Vec::new(),
            }
        }
    }

    fn release(self, alloc: Alloc<'_>) {
        self.blocks.drop_with(alloc);
        self.values.drop_with(alloc);
        self.block_fixups.drop_with(alloc);
        self.value_fixups.drop_with(alloc);
    }

    fn copy(&mut self, writer: &mut FuncWriter<'_>, view: View<'_>, inst: usize, alloc: Alloc<'_>) {
        let value = writer.copy_inst_remapped(
            view,
            inst,
            None,
            |v| self.values[v as usize],
            |b| self.blocks[b as usize],
            |s| s,
            |r| r,
            |s| s,
            |a| a,
            |site, v| with alloc = alloc { self.value_fixups.push((site, v)) },
            |site, b| with alloc = alloc { self.block_fixups.push((site, b)) },
        );
        self.values[inst] = value.0;
    }

    fn patch(&self, writer: &mut FuncWriter<'_>) -> Result<(), StageBOptError> {
        for &(site, v) in self.value_fixups.as_slice() {
            let mapped = self.values[v as usize];
            if mapped == NONE_U32 {
                return Err(StageBOptError::Malformed {
                    pass: "pgo_outline",
                    detail: "unmapped outlined value",
                });
            }
            writer.patch(site, mapped);
        }
        for &(site, b) in self.block_fixups.as_slice() {
            let mapped = self.blocks[b as usize];
            if mapped == NONE_U32 {
                return Err(StageBOptError::Malformed {
                    pass: "pgo_outline",
                    detail: "unmapped outlined block",
                });
            }
            writer.patch(site, mapped);
        }
        Ok(())
    }

    fn push_operand(&mut self, writer: &mut FuncWriter<'_>, value: Value, alloc: Alloc<'_>) {
        let mapped = self.values[value.index()];
        if mapped == NONE_U32 {
            let site = FixupSite::Extra(writer.func.extra.len());
            with alloc = alloc { self.value_fixups.push((site, value.0)) };
        }
        writer.func.extra.push(mapped);
    }
}

fn outline_param(ty: Ty) -> ParamRec {
    ParamRec { ty: ty.0, kind: ParamKind::Value as u8, ext: Ext::None as u8, facts: 0 }
}

fn append_outline_sig(
    writer: &mut FuncWriter<'_>,
    view: View<'_>,
    inputs: &[Value],
    returns: &[ParamRec],
) -> SigId {
    let sig = SigId(writer.func.sigs.len() as u32);
    writer.func.sigs.push(SigRec {
        first: writer.func.sig_params.len() as u32,
        params: inputs.len() as u16,
        rets: returns.len() as u16,
        conv: view.sig(SigId(view.head.sig)).conv,
        bits: 0,
        pad: [0; 2],
    });
    for &v in inputs {
        writer.func.sig_params.push(outline_param(view.ty(v)));
    }
    writer.func.sig_params.extend_from_slice(returns);
    sig
}

fn write_outlined_helper<'a>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    region: &OutlineRegion<'_, '_>,
    returns: &[ParamRec],
    alloc: Alloc<'a>,
) -> Result<Func<Alloc<'a>>, StageBOptError> {
    let mut writer = FuncWriter::from_tables(view, alloc);
    writer.func.head.sig = append_outline_sig(&mut writer, view, region.inputs.as_slice(), returns).0;
    writer.func.head.attrs |= FnAttrs::COLD;
    if matches!(region.exit, OutlineExit::Rejoin(_)) {
        writer.func.head.attrs &= !FnAttrs::NORETURN;
    }
    let mut remap = LinearGuard::new(OutlineRemap::new(view, alloc), |maps| maps.release(alloc));
    let helper_entry = writer.begin_block(BlockKind::Normal);
    let entry = region.entry;
    let loc = view.locs[view.block(entry).start];
    for &input in region.inputs.as_slice() {
        remap.values[input.index()] = writer.param(view.ty(input), loc).0;
    }

    let params = view.params(entry);
    let entry_args = params.clone().enumerate().map(|(index, inst)| match &region.exit {
        OutlineExit::Tail(target) => target.args.get(index),
        OutlineExit::Rejoin(_) => Value(inst as u32),
    });
    let fuse_entry = !cfg.preds(entry.0).iter().any(|&p| region.members[p as usize]);
    if fuse_entry {
        // SESE inputs are already mapped above. Unused entry parameters
        // have no corresponding helper parameter.
        if let OutlineExit::Tail(target) = &region.exit {
            for (i, arg) in params.clone().zip(target.args.iter()) {
                remap.values[i] = remap.values[arg.index()];
            }
        }
    } else {
        // A fastpath edge can repeat the same input for many block parameters.
        let start = writer.func.extra.len();
        writer.func.extra.push(NONE_U32);
        writer.func.extra.push(params.len() as u32);
        for arg in entry_args {
            writer.func.extra.push(remap.values[arg.index()]);
        }
        writer.push_raw(Op::Jump, Flags::NONE, Ty::NONE, start as u32, 0, loc);
        with alloc = alloc { remap.block_fixups.push((FixupSite::Extra(start), entry.0)) };
    }

    let mut needs_return_block = false;
    for &b in &cfg.rpo {
        if !region.members[b as usize] {
            continue;
        }
        let block = Block(b);
        let mut range = view.block(block);
        let new_block = if block == entry && fuse_entry {
            range.start = params.end;
            helper_entry
        } else {
            writer.begin_block(view.block_kind(block))
        };
        remap.blocks[b as usize] = new_block.0;
        let terminator = range.end - 1;
        for inst in range {
            if inst == terminator
                && let OutlineExit::Rejoin(rejoin) = &region.exit
            {
                if view.op(inst) == Op::Jump {
                    let target = view.operands(inst).target();
                    if target.block == rejoin.target.block {
                        let at = writer.func.extra.len() as u32;
                        writer.func.extra.push(u32::from(rejoin.result_arg.is_some()));
                        if let Some(i) = rejoin.result_arg {
                            remap.push_operand(&mut writer, target.args.get(i), alloc);
                        }
                        writer.push_raw(Op::Return, Flags::NONE, Ty::NONE, at, 0, view.locs[inst]);
                        continue;
                    }
                } else {
                    needs_return_block |= cfg.succs(b).contains(&rejoin.target.block.0);
                }
            }
            remap.copy(&mut writer, view, inst, alloc);
        }
    }
    if needs_return_block && let OutlineExit::Rejoin(rejoin) = &region.exit {
        // Keep the original edge arities, even when a conditional or switch edge exits.
        let ret_block = writer.begin_block(BlockKind::Normal);
        remap.blocks[rejoin.target.block.index()] = ret_block.0;
        let loc = view.locs[view.block(rejoin.target.block).start];
        let mut result = None;
        for (index, v) in rejoin.target.args.iter().enumerate() {
            let param = writer.param(view.ty(v), loc);
            if rejoin.result_arg == Some(index) {
                result = Some(param);
            }
        }
        writer.ret(result.as_slice(), loc);
    }
    remap.patch(&mut writer)?;
    writer.finish_verified("pgo_outline_helper")
}

fn rewrite_outline<'a>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    is_cold: &mut Vec<bool>,
    region: OutlineRegion<'_, '_>,
    kind: OutlinedKind,
    alloc: Alloc<'a>,
) -> Result<(Func<Alloc<'a>>, OutlinedHelper<'a>), StageBOptError> {
    let own = view.sig(SigId(view.head.sig));
    let mut result = None;
    let (op, ty, returns) = match &region.exit {
        OutlineExit::Tail(_) => (Op::TailCall, Ty::NONE, own.rets),
        OutlineExit::Rejoin(rejoin) => {
            let ty = rejoin.result_arg.map_or(Ty::NONE, |i| view.ty(rejoin.target.args.get(i)));
            if !ty.is_none() {
                result = Some(outline_param(ty));
            }
            (Op::Call, ty, result.as_slice())
        }
    };
    let next_place = view.refs.iter()
        .filter(|r| r.kind == RefKind::Func as u32)
        .map(|r| r.place)
        .max()
        .map_or(Some(0), |place| place.checked_add(1))
        .ok_or(StageBOptError::Malformed {
            pass: "pgo_outline",
            detail: "outlined function place overflow",
        })?;
    let helper = write_outlined_helper(view, cfg, &region, returns, alloc)?;
    let mut writer = FuncWriter::from_tables(view, alloc);
    if matches!(region.exit, OutlineExit::Tail(_)) {
        // The remaining path has no slot users. Debug variables refer to slot rows.
        writer.func.variables.clear();
        writer.func.slots.clear();
    }
    let sig = append_outline_sig(&mut writer, view, region.inputs.as_slice(), returns);
    let reference = RefId(writer.func.refs.len() as u32);
    writer.func.refs.push(RefRec { place: next_place, kind: RefKind::Func as u32 });
    let mut remap = LinearGuard::new(OutlineRemap::new(view, alloc), |maps| maps.release(alloc));
    for b in 0..view.blocks() {
        let block = Block(b as u32);
        if block == region.entry {
            remap.blocks[b] = writer.begin_block(BlockKind::Cold).0;
            for inst in view.params(block) {
                remap.copy(&mut writer, view, inst, alloc);
            }
            let loc = view.locs[view.terminator(block)];
            let start = writer.func.extra.len() as u32;
            writer.func.extra.extend_from_slice(&[
                reference.0, sig.0, region.inputs.as_slice().len() as u32,
            ]);
            for &input in region.inputs.as_slice() {
                remap.push_operand(&mut writer, input, alloc);
            }
            let call = writer.push_raw(op, Flags::COLD, ty, start, 0, loc);
            if let OutlineExit::Rejoin(rejoin) = &region.exit {
                let at = writer.func.extra.len();
                writer.func.extra.push(NONE_U32);
                writer.func.extra.push(rejoin.target.args.len() as u32);
                for (i, arg) in rejoin.target.args.iter().enumerate() {
                    if rejoin.result_arg == Some(i) {
                        writer.func.extra.push(call.0);
                    } else {
                        remap.push_operand(&mut writer, arg, alloc);
                    }
                }
                writer.push_raw(Op::Jump, Flags::NONE, Ty::NONE, at as u32, 0, loc);
                with alloc = alloc {
                    remap.block_fixups.push((FixupSite::Extra(at), rejoin.target.block.0));
                }
            }
        } else if cfg.is_reachable(b as u32) && !region.members[b] {
            remap.blocks[b] = writer.begin_block(view.block_kind(block)).0;
            for inst in view.block(block) {
                remap.copy(&mut writer, view, inst, alloc);
            }
        }
    }
    remap.patch(&mut writer)?;
    let caller = writer.finish_verified("pgo_outline_caller")?;
    // Preserve original profile classification through caller renumbering.
    let mut next = 0;
    for (old, &new) in remap.blocks.iter().enumerate() {
        if new != NONE_U32 {
            is_cold[next] = old == region.entry.index() || is_cold[old];
            next += 1;
        }
    }
    is_cold.truncate(next);
    Ok((caller, OutlinedHelper { kind, ref_id: reference, func: helper }))
}

/// Extracts eligible cold paths and packs the remaining cold blocks at the end of the caller.
/// The returned helpers are in reference allocation order.
pub fn outline_cold_blocks<'a, C: CalleeProvider>(
    view: View<'_>,
    profile: PgoProfileView<'_>,
    callees: &C,
    config: PgoInlineOutlineConfig,
    alloc: Alloc<'a>,
) -> Result<ColdOutlineOutput<'a>, StageBOptError> {
    let out = outline_changes(view, profile, callees, config, true, alloc)?;
    Ok(ColdOutlineOutput {
        func: out.func.unwrap_or_else(|| view.to_func_in(alloc)),
        cold_blocks_outlined: out.cold_blocks_outlined,
        cold_tail_start: out.cold_tail_start,
        fastpath_splits: out.fastpath_splits,
        sese_cold_outlined: out.sese_cold_outlined,
        outlined_helpers: out.outlined_helpers,
        changed: out.changed,
    })
}

pub(super) struct ColdChanges<'a> {
    pub(super) func: Option<Func<Alloc<'a>>>,
    pub(super) cold_blocks_outlined: u32,
    pub(super) fastpath_splits: u32,
    pub(super) sese_cold_outlined: u32,
    pub(super) outlined_helpers: Vec<OutlinedHelper<'a>>,
    pub(super) cold_tail_start: Option<u32>,
    changed: bool,
}

pub(super) fn outline_changes<'a, C: CalleeProvider>(
    view: View<'_>,
    profile: PgoProfileView<'_>,
    callees: &C,
    config: PgoInlineOutlineConfig,
    pack_identity: bool,
    alloc: Alloc<'a>,
) -> Result<ColdChanges<'a>, StageBOptError> {
    verify_in(view, alloc).map_err(|error| StageBOptError::Verify {
        pass: "pgo_outline_entry",
        error,
    })?;

    let cfg = CfgAnalysis::build(&view, alloc);
    let mut is_cold = guard_vec(classify_cold_blocks(view, &cfg, profile, callees, config, alloc), alloc);
    let mut helpers = LinearGuard::new(
        with alloc = alloc { Vec::new() },
        |helpers| drop_outlined_helpers(helpers, alloc),
    );
    let mut current = None;
    let mut fastpath_splits = 0;
    let mut sese_cold_outlined = 0;
    if config.enable_fastpath_split
        && let Some((caller, helper)) =
            split_frameless_fastpath(view, &cfg, &mut is_cold, profile, callees, config, alloc)?
    {
        current = Some(caller);
        with alloc = alloc { helpers.push(helper) };
        fastpath_splits = 1;
    }

    // SESE stubs use ordinary calls. A successful fastpath split keeps its caller a leaf.
    if config.enable_sese_outline && fastpath_splits == 0 {
        let first_helper_ref = view.refs.len();
        for index in 0..MAX_SESE_REGIONS {
            let active = current.as_ref().map_or(view, |func| func.view());
            let new_cfg = current.as_ref().map(|_| CfgAnalysis::build(&active, alloc));
            let Some((caller, helper)) = outline_sese_cold_regions(
                active, new_cfg.as_ref().unwrap_or(&cfg), &mut is_cold, index, first_helper_ref, alloc,
            )? else {
                break;
            };
            current = Some(caller);
            with alloc = alloc { helpers.push(helper) };
            sese_cold_outlined += 1;
        }
    }

    let active = current.as_ref().map_or(view, |func| func.view());
    let new_cfg = current.as_ref().map(|_| CfgAnalysis::build(&active, alloc));
    let (packed, cold_tail_start, cold_blocks_outlined, layout_changed) = pack_cold_tail(
        active, new_cfg.as_ref().unwrap_or(&cfg), &is_cold, pack_identity || current.is_some(), alloc,
    )?;
    Ok(ColdChanges {
        changed: layout_changed || current.is_some(),
        func: packed.or(current),
        cold_blocks_outlined,
        cold_tail_start,
        fastpath_splits,
        sese_cold_outlined,
        outlined_helpers: LinearGuard::dismiss(helpers),
    })
}

fn pack_cold_tail<'a>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    is_cold: &[bool],
    pack_identity: bool,
    alloc: Alloc<'a>,
) -> Result<(Option<Func<Alloc<'a>>>, Option<u32>, u32, bool), StageBOptError> {
    let n_blocks = view.blocks();
    let n_insts = view.len();
    if n_blocks <= 1 || n_insts == 0 {
        return Ok((None, None, 0, false));
    }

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
        return Ok((None, None, 0, false));
    }

    let cold_tail_start = hot_order.len() as u32;
    let cold_count = cold_order.len() as u32;

    let order = || hot_order.as_slice().iter().chain(cold_order.as_slice());
    let kind = |index: usize, block: Block| {
        let original = view.block_kind(block);
        if index >= hot_order.len() && !original.is_landing() {
            BlockKind::Cold
        } else {
            original
        }
    };
    let branch_hint = |block: Block| {
        let inst = view.terminator(block);
        if is_cold[block.0 as usize] || view.op(inst) != Op::Br
            || view.flags(inst).contains(Flags::UNPREDICTABLE)
        {
            return None;
        }
        let mut operands = view.operands(inst);
        let _ = operands.value();
        let then_cold = is_cold[operands.target().block.0 as usize];
        let else_cold = is_cold[operands.target().block.0 as usize];
        let desired = match (then_cold, else_cold) {
            (false, true) => Flags::EXPECT_TRUE,
            (true, false) => Flags::EXPECT_FALSE,
            _ => return None,
        };
        (view.flags(inst) != desired).then_some(desired)
    };
    // The standalone pass returns a repacked body even for identity layouts.
    // The pipeline keeps its input in that case but still needs the cold tail counters.
    let any_change = hot_order.len() + cold_order.len() != n_blocks
        || order().enumerate().any(|(idx, &old)| {
            idx != old as usize || kind(idx, Block(old)) != view.block_kind(Block(old))
                || branch_hint(Block(old)).is_some()
        });
    if !any_change && !pack_identity {
        return Ok((None, Some(cold_tail_start), cold_count, false));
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
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_insts / 4 + 8) }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks + 8) }, alloc);

    for (new_idx, &old_b) in order().enumerate() {
        let block = Block(old_b);
        let new_b = writer.begin_block(kind(new_idx, block));
        block_map[old_b as usize] = new_b.0;

        let range = view.block(block);
        let hint = branch_hint(block);
        for inst in range.start..range.end {
            let flags_override = if inst == range.end - 1 { hint } else { None };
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
    Ok((Some(func), Some(cold_tail_start), cold_count, any_change))
}
