//! Interpreter / State-Machine `Switch` Tail Duplication (`blaze_lir::taildup`).
//!
//! Bytecode VMs (such as `revm` in `reth`), parsers, and state machines spend most of their time
//! jumping from each opcode arm back to a single shared `Op::Switch` dispatch block. A single
//! shared indirect jump (`br x17` / `jmp rax`) aliases every opcode transition in the CPU's
//! indirect branch target buffer (BTB), causing heavy mispredictions.
//!
//! This pass detects dense `Op::Switch` dispatch headers (`>= 4` cases, small read-only dispatch
//! logic) in both:
//! 1. **Direct 1-block dispatch**: `disp` ends in `Op::Switch` and arms end in `Jump(disp, args)`.
//! 2. **Bounded 2-block interpreter dispatch**: `guard` ends in `Op::Br(cond, decode, exit)` where
//!    `decode` has sole predecessor `guard` and ends in `Op::Switch`, and arms end in
//!    `Jump(guard, args)`.
//!
//! For each compact arm, the pass duplicates the bounds check (if any) + opcode fetch +
//! `Op::Switch` directly into the arm's tail (placing each arm's dedicated `decode_k` block
//! immediately after `arm_k` so live intervals stay disjoint across arms for zero-move register
//! coalescing and straight-line I-cache fallthrough) — giving the hardware branch predictor
//! **per-opcode indirect transition history** (computed-goto threaded dispatch with zero source
//! changes)!
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit allocator only.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::{
    SimplifyError,
    dce::{
        EmitVal, Item, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, each, for_each_use,
        push_mapped_extra,
    },
    at, idx_or_zero as to_idx, set_at, to_u32,
};
use crate::{
    Block, BlockKind, Flags, Func, Op, Ty, View,
    verify,
};

/// Telemetry returned by [`tail_duplicate_dispatch`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct TailDupStats {
    pub dispatches_found: u32,
    pub arms_duplicated: u32,
}

/// Output of [`tail_duplicate_dispatch`].
#[derive(Debug)]
pub struct TailDupOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: TailDupStats,
}

const MIN_SWITCH_CASES: usize = 4;
const MAX_DISPATCH_INSTS: usize = 12;
const MAX_GUARD_INSTS: usize = 6;
const MAX_ARM_INSTS: usize = 24;
const MAX_DUPLICATED_ARMS: usize = 16;

/// Sentinel in `unique_pred` indicating a block has 2 or more distinct predecessor blocks.
const MULTI_PRED: u32 = NONE - 1;

enum DispatchKind {
    /// Single-block dispatch: `disp` ends directly in `Op::Switch`.
    Direct { disp: usize },
    /// Two-block bounded dispatch: `guard` ends in `Op::Br(cond, decode, exit)` and `decode` ends
    /// in `Op::Switch`.
    Bounded {
        guard: usize,
        decode: usize,
        decode_is_then: bool,
    },
}

struct DispatchPlan<'a> {
    kind: DispatchKind,
    /// Flat CSR of promoted dispatch definitions per target block (`prom_off.len() == blocks + 1`).
    prom_off: crate::GuardedVec<'a, u32>,
    prom_data: crate::GuardedVec<'a, u32>,
    dup_arms: [u32; MAX_DUPLICATED_ARMS],
    dup_count: usize,
}

#[inline]
fn inc_at(s: &mut [u32], i: usize) {
    if let Some(slot) = s.get_mut(i) {
        *slot = slot.saturating_add(1);
    }
}

#[inline]
fn csr_slice<'a>(off: &[u32], data: &'a [u32], idx: usize) -> &'a [u32] {
    let start = to_idx(at(off, idx));
    let end = to_idx(at(off, idx.saturating_add(1)));
    data.get(start..end).unwrap_or(&[])
}

#[inline]
fn is_duplicable_dispatch_op(view: &View<'_>, inst: usize) -> bool {
    // The opcode fetch stays on its original path, after the guard. All other
    // instructions must be duplicable under the exhaustive loop classifier.
    let op = view.op(inst);
    if op == Op::Load {
        return !view.flags(inst).contains(Flags::VOLATILE);
    }
    super::licm::LoopPass::Nest.is_pure(op)
}

/// Resolves `old_val` through `val_map`, falling back to any active per-block pending param alias
/// before deferring on `old_val` itself.
fn resolve_with_aliases(val_map: &[u32], pending_aliases: &[(u32, u32)], old_val: u32) -> EmitVal {
    let mapped = at(val_map, to_idx(old_val));
    if mapped != NONE {
        return EmitVal::New(mapped);
    }
    for &(param_old, root_old) in pending_aliases.iter().rev() {
        if param_old == old_val {
            return EmitVal::Pending(root_old);
        }
    }
    EmitVal::Pending(old_val)
}

/// Emits `Op::Switch` at `inst`, remapping target blocks through `blk_map` and appending promoted
/// dispatch defs onto any target block's edge args.
fn copy_switch_with_promoted<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    val_map: &[u32],
    blk_map: &[u32],
    prom_off: &[u32],
    prom_data: &[u32],
    func: &mut Func<A>,
    fixups: &mut Vec<ValFixup, A>,
) -> u32 {
    let src = to_idx(at(view.data, inst));
    let dst = to_u32(func.extra.len());
    let scrutinee = at(view.extra, src);
    let w = to_idx(Ty(at(view.tys, to_idx(scrutinee))).const_words());
    push_mapped_extra(func, val_map, scrutinee, fixups);
    let mut p = src + 1;
    // Default target:
    let def_b = at(view.extra, p);
    let def_an = to_idx(at(view.extra, p + 1));
    let def_extra = csr_slice(prom_off, prom_data, to_idx(def_b));
    func.extra.push(at(blk_map, to_idx(def_b)));
    func.extra.push(to_u32(def_an + def_extra.len()));
    p += 2;
    for k in 0..def_an {
        push_mapped_extra(func, val_map, at(view.extra, p + k), fixups);
    }
    for &pv in def_extra.iter() {
        push_mapped_extra(func, val_map, pv, fixups);
    }
    p += def_an;
    // Cases:
    let n_cases_u32 = at(view.extra, p);
    let n_cases = to_idx(n_cases_u32);
    func.extra.push(n_cases_u32);
    p += 1;
    for _ in 0..n_cases {
        for k in 0..w {
            func.extra.push(at(view.extra, p + k));
        }
        p += w;
        let cb = at(view.extra, p);
        let can = to_idx(at(view.extra, p + 1));
        let c_extra = csr_slice(prom_off, prom_data, to_idx(cb));
        func.extra.push(at(blk_map, to_idx(cb)));
        func.extra.push(to_u32(can + c_extra.len()));
        p += 2;
        for k in 0..can {
            push_mapped_extra(func, val_map, at(view.extra, p + k), fixups);
        }
        for &pv in c_extra.iter() {
            push_mapped_extra(func, val_map, pv, fixups);
        }
        p += can;
    }
    let idx = to_u32(func.ops.len());
    func.ops.push(Op::Switch.to_byte());
    func.flags.push(at(view.flags, inst));
    func.tys.push(at(view.tys, inst));
    func.data.push(dst);
    func.attrs.push(at(view.attrs, inst));
    func.locs.push(at(view.locs, inst));
    idx
}

/// Emits the `Op::Br` terminator of a bounded 2-block dispatch `guard`, optionally redirecting its
/// `decode` edge to a dedicated per-arm `decode_override` block (with 0 args) and appending any
/// promoted `guard` defs onto the `exit` edge.
fn copy_br_for_guard<A: Allocator>(
    view: &View<'_>,
    guard_term: usize,
    val_map: &[u32],
    blk_map: &[u32],
    prom_off: &[u32],
    prom_data: &[u32],
    decode_is_then: bool,
    decode_override: Option<u32>,
    force_flags: Option<u8>,
    func: &mut Func<A>,
    fixups: &mut Vec<ValFixup, A>,
) -> u32 {
    let hat = to_idx(at(view.data, guard_term));
    let cond_v = at(view.extra, hat);
    let t_blk = at(view.extra, hat + 1);
    let t_argc = to_idx(at(view.extra, hat + 2));
    let e_at = hat + 3 + t_argc;
    let e_blk = at(view.extra, e_at);
    let e_argc = to_idx(at(view.extra, e_at + 1));

    let dst = to_u32(func.extra.len());
    push_mapped_extra(func, val_map, cond_v, fixups);

    // `then` edge:
    if decode_is_then {
        if let Some(dup_dec) = decode_override {
            func.extra.push(dup_dec);
            func.extra.push(0);
        } else {
            func.extra.push(at(blk_map, to_idx(t_blk)));
            func.extra.push(to_u32(t_argc));
            for k in 0..t_argc {
                push_mapped_extra(func, val_map, at(view.extra, hat + 3 + k), fixups);
            }
        }
    } else {
        let ex_extra = csr_slice(prom_off, prom_data, to_idx(t_blk));
        func.extra.push(at(blk_map, to_idx(t_blk)));
        func.extra.push(to_u32(t_argc + ex_extra.len()));
        for k in 0..t_argc {
            push_mapped_extra(func, val_map, at(view.extra, hat + 3 + k), fixups);
        }
        for &pv in ex_extra.iter() {
            push_mapped_extra(func, val_map, pv, fixups);
        }
    }

    // `else` edge:
    if !decode_is_then {
        if let Some(dup_dec) = decode_override {
            func.extra.push(dup_dec);
            func.extra.push(0);
        } else {
            func.extra.push(at(blk_map, to_idx(e_blk)));
            func.extra.push(to_u32(e_argc));
            for k in 0..e_argc {
                push_mapped_extra(func, val_map, at(view.extra, e_at + 2 + k), fixups);
            }
        }
    } else {
        let ex_extra = csr_slice(prom_off, prom_data, to_idx(e_blk));
        func.extra.push(at(blk_map, to_idx(e_blk)));
        func.extra.push(to_u32(e_argc + ex_extra.len()));
        for k in 0..e_argc {
            push_mapped_extra(func, val_map, at(view.extra, e_at + 2 + k), fixups);
        }
        for &pv in ex_extra.iter() {
            push_mapped_extra(func, val_map, pv, fixups);
        }
    }

    let idx = to_u32(func.ops.len());
    func.ops.push(Op::Br.to_byte());
    func.flags.push(force_flags.unwrap_or_else(|| at(view.flags, guard_term)));
    func.tys.push(at(view.tys, guard_term));
    func.data.push(dst);
    func.attrs.push(at(view.attrs, guard_term));
    func.locs.push(at(view.locs, guard_term));
    idx
}

/// Collects up to `MAX_DUPLICATED_ARMS` compact back-edge arms `arm > header` (excluding
/// `skip_a` and `skip_b`) from the precomputed flat CSR `back_jump` table in `O(1)` amortized time.
fn collect_dup_arms_csr(
    back_jump_off: &[u32],
    back_jump_data: &[u32],
    header: usize,
    skip_a: usize,
    skip_b: usize,
) -> ([u32; MAX_DUPLICATED_ARMS], usize) {
    let mut arms = [0u32; MAX_DUPLICATED_ARMS];
    let mut count = 0usize;
    for &arm_u32 in csr_slice(back_jump_off, back_jump_data, header) {
        let Some(slot) = arms.get_mut(count) else { break };
        let arm = to_idx(arm_u32);
        if arm == skip_a || arm == skip_b {
            continue;
        }
        *slot = arm_u32;
        count += 1;
    }
    (arms, count)
}

/// Packs `(target_block, promoted_val)` pairs into canonical sorted, deduplicated flat CSR.
fn build_promoted_csr<'a>(
    blocks: usize,
    prom_pairs: &mut [(u32, u32)],
    alloc: blaze_own::Alloc<'a>,
) -> (crate::GuardedVec<'a, u32>, crate::GuardedVec<'a, u32>) {
    prom_pairs.sort_unstable();
    let mut prom_off = super::scratch_vec(blocks.saturating_add(1), alloc);
    let mut prom_data = super::scratch_vec(prom_pairs.len(), alloc);
    let mut pi = 0usize;
    let mut prev: Option<(u32, u32)> = None;
    prom_off.push(0);
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        while let Some(&pair) = prom_pairs.get(pi) {
            if pair.0 > b_u32 {
                break;
            }
            pi = pi.saturating_add(1);
            if pair.0 == b_u32 && prev != Some(pair) {
                prev = Some(pair);
                prom_data.push(pair.1);
            }
        }
        prom_off.push(to_u32(prom_data.len()));
    }
    (prom_off, prom_data)
}

/// Duplicates compact `Op::Switch` interpreter dispatch headers (both direct 1-block `Switch`
/// headers and classic 2-block `dispatch(Br) -> decode(Switch)` bounded loops) directly into the
/// tails of hot arms that jump back to them, enabling per-opcode indirect branch prediction.
///
/// Runs in `O(N + E)` time via O(1) sole-predecessor tracking, flat CSR back-jump and external-use
/// tables, inclusion-exclusion backward-use checks, and O(1)-rollback `val_map` rewriting.
pub fn tail_duplicate_dispatch<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<TailDupOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    if blocks < 5 {
        return Ok(TailDupOutput { func: view.to_func_in(alloc), stats: TailDupStats::default() });
    }

    // Pass 1 (`O(N + E)`): map each inst -> block, track unique deduplicated predecessor per
    // block (`NONE` / sole pred / `MULTI_PRED`), and count compact back-edge `Jump` arms per target.
    let mut inst_block = super::scratch_filled(len, 0u32, wave_alloc);
    let mut unique_pred = super::scratch_filled(blocks, NONE, wave_alloc);
    let mut back_jump_deg = super::scratch_filled(blocks, 0u32, wave_alloc);
    let mut total_back_jumps: usize = 0;

    for b in 0..blocks {
        let b_u32 = to_u32(b);
        let range = view.block(Block(b_u32));
        let (start, end) = (range.start, range.end);
        for inst in start..end {
            set_at(&mut inst_block, inst, b_u32);
        }
        let term = end.saturating_sub(1);
        each(&view, term, |item| {
            if let Item::Edge(edge) = item {
                let tb = to_idx(edge.block);
                if let Some(slot) = unique_pred.get_mut(tb) {
                    if *slot == NONE {
                        *slot = b_u32;
                    } else if *slot != b_u32 {
                        *slot = MULTI_PRED;
                    }
                }
            }
        });
        if b > 0
            && view.block_kind(Block(b_u32)) == BlockKind::Normal
            && view.op(term) == Op::Jump
            && term.saturating_sub(start) <= MAX_ARM_INSTS
        {
            let jat = to_idx(at(view.data, term));
            let target = to_idx(at(view.extra, jat));
            let argc = to_idx(at(view.extra, jat.saturating_add(1)));
            if target < b && argc == view.params(Block(to_u32(target))).len() {
                inc_at(&mut back_jump_deg, target);
                total_back_jumps = total_back_jumps.saturating_add(1);
            }
        }
    }

    if total_back_jumps < 2 {
        return Ok(TailDupOutput { func: view.to_func_in(alloc), stats: TailDupStats::default() });
    }

    // Build flat CSR `back_jump_off`/`back_jump_data` (arms per header, ascending order).
    let mut back_jump_off = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks.saturating_add(1)) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut back_jump_cur = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut bj_acc = 0u32;
    with alloc = wave_alloc { back_jump_off.push(0) };
    for b in 0..blocks {
        with alloc = wave_alloc { back_jump_cur.push(bj_acc) };
        bj_acc = bj_acc.saturating_add(at(&back_jump_deg, b));
        with alloc = wave_alloc { back_jump_off.push(bj_acc) };
    }
    let mut back_jump_data = super::scratch_filled(total_back_jumps, 0u32, wave_alloc);
    for b in 1..blocks {
        let b_u32 = to_u32(b);
        if view.block_kind(Block(b_u32)) != BlockKind::Normal {
            continue;
        }
        let range = view.block(Block(b_u32));
        let term = range.end.saturating_sub(1);
        if view.op(term) != Op::Jump || term.saturating_sub(range.start) > MAX_ARM_INSTS {
            continue;
        }
        let jat = to_idx(at(view.data, term));
        let target = to_idx(at(view.extra, jat));
        let argc = to_idx(at(view.extra, jat.saturating_add(1)));
        if target < b && argc == view.params(Block(to_u32(target))).len() {
            if let Some(cur) = back_jump_cur.get_mut(target) {
                let pos = to_idx(*cur);
                *cur = cur.saturating_add(1);
                set_at(&mut back_jump_data, pos, b_u32);
            }
        }
    }

    // Pass 2 (`O(N + E)`): precompute backward cross-block use counts (for O(1) inclusion-exclusion
    // non-dispatch backward-use checks) and flat CSR `ext_use` (cross-block uses keyed by `def_b >= 1`).
    let mut total_bwd: u64 = 0;
    let mut bwd_by_def = super::scratch_filled(blocks, 0u32, wave_alloc);
    let mut bwd_by_use = super::scratch_filled(blocks, 0u32, wave_alloc);
    let mut ext_use_deg = super::scratch_filled(blocks, 0u32, wave_alloc);
    let mut total_ext_uses: usize = 0;

    for ob in 0..blocks {
        let ob_u32 = to_u32(ob);
        for inst in view.block(Block(ob_u32)) {
            let mut count_use = |v: u32| {
                let def_b = at(&inst_block, to_idx(v));
                let def_bi = to_idx(def_b);
                if def_bi > ob {
                    total_bwd = total_bwd.saturating_add(1);
                    inc_at(&mut bwd_by_def, def_bi);
                    inc_at(&mut bwd_by_use, ob);
                }
                if def_b != 0 && def_bi != ob {
                    inc_at(&mut ext_use_deg, def_bi);
                    total_ext_uses = total_ext_uses.saturating_add(1);
                }
            };
            for_each_use(&view, inst, |v| count_use(v));
        }
    }

    let mut ext_use_off = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks.saturating_add(1)) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut ext_use_cur = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut eu_acc = 0u32;
    with alloc = wave_alloc { ext_use_off.push(0) };
    for b in 0..blocks {
        with alloc = wave_alloc { ext_use_cur.push(eu_acc) };
        eu_acc = eu_acc.saturating_add(at(&ext_use_deg, b));
        with alloc = wave_alloc { ext_use_off.push(eu_acc) };
    }
    let mut ext_use_val = super::scratch_filled(total_ext_uses, 0u32, wave_alloc);
    let mut ext_use_blk = super::scratch_filled(total_ext_uses, 0u32, wave_alloc);
    for ob in 0..blocks {
        let ob_u32 = to_u32(ob);
        for inst in view.block(Block(ob_u32)) {
            let mut record_use = |v: u32| {
                let def_b = at(&inst_block, to_idx(v));
                let def_bi = to_idx(def_b);
                if def_b != 0 && def_bi != ob {
                    if let Some(cur) = ext_use_cur.get_mut(def_bi) {
                        let pos = to_idx(*cur);
                        *cur = cur.saturating_add(1);
                        set_at(&mut ext_use_val, pos, v);
                        set_at(&mut ext_use_blk, pos, ob_u32);
                    }
                }
            };
            for_each_use(&view, inst, |v| record_use(v));
        }
    }

    // Pass 3 (`O(N + E)` total across all candidates): find an eligible direct 1-block `Switch`
    // or bounded 2-block `guard(Br) -> decode(Switch)` dispatch using O(1) stamp + CSR lookups.
    let mut sw_target_stamp = super::scratch_filled(blocks, 0u32, wave_alloc);
    let mut sw_stamp: u32 = 0;
    let mut prom_pairs = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, u32)>| with alloc = wave_alloc { v.free() },
    );
    let mut plan: Option<DispatchPlan<'_>> = None;

    for b in 1..blocks {
        let b_u32 = to_u32(b);
        if view.block_kind(Block(b_u32)) != BlockKind::Normal {
            continue;
        }
        let range = view.block(Block(b_u32));
        let params = view.params(Block(b_u32));
        let term = range.end.saturating_sub(1);
        let term_op = view.op(term);

        if term_op == Op::Switch {
            let body_len = term.saturating_sub(params.end);
            // Each promoted header def can be appended to every case of a
            // repeated target. Bound params too, to keep emitted edge data linear.
            if body_len > MAX_DISPATCH_INSTS || params.len() > MAX_DISPATCH_INSTS {
                continue;
            }
            let sw_at = to_idx(at(view.data, term));
            let def_argc = to_idx(at(view.extra, sw_at + 2));
            let n_cases = to_idx(at(view.extra, sw_at + 3 + def_argc));
            if n_cases < MIN_SWITCH_CASES {
                continue;
            }
            if !(params.end..term).all(|i| is_duplicable_dispatch_op(&view, i)) {
                continue;
            }

            let (dup_arms, dup_count) =
                collect_dup_arms_csr(&back_jump_off, &back_jump_data, b, blocks, blocks);
            if dup_count < 2 {
                continue;
            }

            // O(1) check for any non-dispatch backward cross-block def-use (`def_b != b && ob != b`).
            let covered_bwd = u64::from(at(&bwd_by_def, b)) + u64::from(at(&bwd_by_use, b));
            if total_bwd > covered_bwd {
                continue;
            }

            sw_stamp = sw_stamp.wrapping_add(1);
            if sw_stamp == 0 {
                for s in sw_target_stamp.iter_mut() {
                    *s = 0;
                }
                sw_stamp = 1;
            }
            each(&view, term, |item| {
                if let Item::Edge(edge) = item {
                    set_at(&mut sw_target_stamp, to_idx(edge.block), sw_stamp);
                }
            });

            prom_pairs.clear();
            let mut escapes = false;
            let u_start = to_idx(at(&ext_use_off, b));
            let u_end = to_idx(at(&ext_use_off, b.saturating_add(1)));
            for idx in u_start..u_end {
                let v = at(&ext_use_val, idx);
                let ob_u32 = at(&ext_use_blk, idx);
                let ob = to_idx(ob_u32);
                if at(&sw_target_stamp, ob) == sw_stamp && at(&unique_pred, ob) == b_u32 {
                    with alloc = wave_alloc { prom_pairs.push((ob_u32, v)) };
                } else {
                    escapes = true;
                    break;
                }
            }
            if escapes {
                continue;
            }

            // Ensure all outside values read by `disp` (including switch edge args!) come from entry block `0`.
            let mut uses_ok = true;
            for inst in params.end..range.end {
                let mut check_src = |v: u32| {
                    let vb = to_idx(at(&inst_block, to_idx(v)));
                    if vb != b && vb != 0 {
                        uses_ok = false;
                    }
                };
                for_each_use(&view, inst, |v| check_src(v));
                if !uses_ok {
                    break;
                }
            }
            if !uses_ok {
                continue;
            }

            let (prom_off, prom_data) = build_promoted_csr(blocks, &mut prom_pairs, wave_alloc);
            plan = Some(DispatchPlan {
                kind: DispatchKind::Direct { disp: b },
                prom_off,
                prom_data,
                dup_arms,
                dup_count,
            });
            break;
        }

        if term_op == Op::Br {
            let guard = b;
            let guard_u32 = b_u32;
            let guard_body_len = term.saturating_sub(params.end);
            if guard_body_len > MAX_GUARD_INSTS || params.len() > MAX_DISPATCH_INSTS {
                continue;
            }
            if !(params.end..term).all(|i| is_duplicable_dispatch_op(&view, i)) {
                continue;
            }
            let hat = to_idx(at(view.data, term));
            let t_blk = at(view.extra, hat + 1);
            let t_argc = to_idx(at(view.extra, hat + 2));
            let e_at = hat + 3 + t_argc;
            let e_blk = at(view.extra, e_at);
            let e_argc = to_idx(at(view.extra, e_at + 1));
            if t_blk == e_blk {
                continue;
            }

            let candidates = [(t_blk, e_blk, t_argc, true), (e_blk, t_blk, e_argc, false)];
            let mut matched_bounded = None;
            for (dec_u32, exit_u32, dec_br_argc, decode_is_then) in candidates {
                let dec = to_idx(dec_u32);
                let exit_b = to_idx(exit_u32);
                if dec <= guard || exit_b == guard || exit_b == dec {
                    continue;
                }
                if view.block_kind(Block(dec_u32)) != BlockKind::Normal {
                    continue;
                }
                if at(&unique_pred, dec) != guard_u32 {
                    continue;
                }
                let dec_params = view.params(Block(dec_u32));
                if dec_params.len() != dec_br_argc || dec_params.len() > MAX_DISPATCH_INSTS {
                    continue;
                }
                let dec_range = view.block(Block(dec_u32));
                let dec_term = dec_range.end.saturating_sub(1);
                if view.op(dec_term) != Op::Switch {
                    continue;
                }
                let dec_body_len = dec_term.saturating_sub(dec_params.end);
                if dec_body_len > MAX_DISPATCH_INSTS
                    || guard_body_len + dec_body_len > MAX_DISPATCH_INSTS
                {
                    continue;
                }
                if !(dec_params.end..dec_term).all(|i| is_duplicable_dispatch_op(&view, i)) {
                    continue;
                }
                let sw_at = to_idx(at(view.data, dec_term));
                let def_argc = to_idx(at(view.extra, sw_at + 2));
                let n_cases = to_idx(at(view.extra, sw_at + 3 + def_argc));
                if n_cases < MIN_SWITCH_CASES {
                    continue;
                }

                let (dup_arms, dup_count) =
                    collect_dup_arms_csr(&back_jump_off, &back_jump_data, guard, dec, exit_b);
                if dup_count < 2 {
                    continue;
                }

                // Exact inclusion-exclusion O(1) check for non-dispatch backward def-uses.
                // Since `guard < dec`, the only overlap between `def_b in {guard, dec}` and
                // `ob in {guard, dec}` with `def_b > ob` is `def_b == dec && ob == guard`.
                let mut overlap_dec_in_guard: u64 = 0;
                for inst in view.block(Block(guard_u32)) {
                    let mut check_ov = |v: u32| {
                        if at(&inst_block, to_idx(v)) == dec_u32 {
                            overlap_dec_in_guard = overlap_dec_in_guard.saturating_add(1);
                        }
                    };
                    each(&view, inst, |item| match item {
                        Item::Value(v) => check_ov(v),
                        Item::Edge(edge) => {
                            if let Some((start, count)) = edge.args {
                                for k in 0..count {
                                    check_ov(at(view.extra, start + k));
                                }
                            }
                        }
                    });
                }
                let covered_bwd = (u64::from(at(&bwd_by_def, guard))
                    + u64::from(at(&bwd_by_def, dec))
                    + u64::from(at(&bwd_by_use, guard))
                    + u64::from(at(&bwd_by_use, dec)))
                .saturating_sub(overlap_dec_in_guard);
                if total_bwd > covered_bwd {
                    continue;
                }

                sw_stamp = sw_stamp.wrapping_add(1);
                if sw_stamp == 0 {
                    for s in sw_target_stamp.iter_mut() {
                        *s = 0;
                    }
                    sw_stamp = 1;
                }
                each(&view, dec_term, |item| {
                    if let Item::Edge(edge) = item {
                        set_at(&mut sw_target_stamp, to_idx(edge.block), sw_stamp);
                    }
                });

                prom_pairs.clear();
                let mut escapes = false;
                for def_bi in [guard, dec] {
                    let is_guard_def = def_bi == guard;
                    let u_start = to_idx(at(&ext_use_off, def_bi));
                    let u_end = to_idx(at(&ext_use_off, def_bi.saturating_add(1)));
                    for idx in u_start..u_end {
                        let v = at(&ext_use_val, idx);
                        let ob_u32 = at(&ext_use_blk, idx);
                        let ob = to_idx(ob_u32);
                        if ob == guard || ob == dec {
                            continue;
                        }
                        let sw_arm_ok = at(&sw_target_stamp, ob) == sw_stamp
                            && at(&unique_pred, ob) == dec_u32;
                        let exit_ok = ob == exit_b
                            && is_guard_def
                            && at(&sw_target_stamp, ob) != sw_stamp
                            && at(&unique_pred, ob) == guard_u32;
                        if sw_arm_ok || exit_ok {
                            with alloc = wave_alloc { prom_pairs.push((ob_u32, v)) };
                        } else {
                            escapes = true;
                            break;
                        }
                    }
                    if escapes {
                        break;
                    }
                }
                if escapes {
                    continue;
                }

                // Ensure outside values read by `guard` come from entry block `0`, and outside
                // values read by `decode` come from entry block `0` or `guard`.
                let mut uses_ok = true;
                for inst in params.end..range.end {
                    let mut check_src = |v: u32| {
                        let vb = to_idx(at(&inst_block, to_idx(v)));
                        if vb != guard && vb != 0 {
                            uses_ok = false;
                        }
                    };
                    for_each_use(&view, inst, |v| check_src(v));
                    if !uses_ok {
                        break;
                    }
                }
                if uses_ok {
                    for inst in dec_params.end..dec_range.end {
                        let mut check_src = |v: u32| {
                            let vb = to_idx(at(&inst_block, to_idx(v)));
                            if vb != dec && vb != guard && vb != 0 {
                                uses_ok = false;
                            }
                        };
                        for_each_use(&view, inst, |v| check_src(v));
                        if !uses_ok {
                            break;
                        }
                    }
                }
                if !uses_ok {
                    continue;
                }

                let (prom_off, prom_data) = build_promoted_csr(blocks, &mut prom_pairs, wave_alloc);
                matched_bounded = Some(DispatchPlan {
                    kind: DispatchKind::Bounded { guard, decode: dec, decode_is_then },
                    prom_off,
                    prom_data,
                    dup_arms,
                    dup_count,
                });
                break;
            }
            if matched_bounded.is_some() {
                plan = matched_bounded;
                break;
            }
        }
    }

    let Some(DispatchPlan { kind, prom_off, prom_data, dup_arms, dup_count }) = plan else {
        return Ok(TailDupOutput { func: view.to_func_in(alloc), stats: TailDupStats::default() });
    };

    let mut dup_arm = super::scratch_filled(blocks, false, wave_alloc);
    for &arm in dup_arms.get(..dup_count).unwrap_or(&[]) {
        set_at(&mut dup_arm, to_idx(arm), true);
    }

    // Assign new block numbers: for `Bounded`, place each arm's dedicated `decode_k` block
    // immediately after `arm_k` so live ranges across arms stay disjoint (zero-move coalescing)
    // and hot fallthrough stays contiguous in L1i!
    let is_bounded = matches!(kind, DispatchKind::Bounded { .. });
    let mut blk_map = super::scratch_filled(blocks, 0u32, wave_alloc);
    let mut dup_decode_blk = super::scratch_filled(blocks, NONE, wave_alloc);
    let mut next_blk = 0u32;
    for b in 0..blocks {
        set_at(&mut blk_map, b, next_blk);
        next_blk += 1;
        if is_bounded && at(&dup_arm, b) {
            set_at(&mut dup_decode_blk, b, next_blk);
            next_blk += 1;
        }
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

    // Single `val_map` with O(1) rollback undo log (eliminates O(B * N) full-array clones!).
    let mut val_map = super::scratch_filled(len, NONE, wave_alloc);
    let mut undo = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(usize, u32)>| with alloc = wave_alloc { v.free() },
    );
    let mut arg_buf = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
    );
    let mut pending_aliases = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, u32)>| with alloc = wave_alloc { v.free() },
    );
    let mut fixups: Vec<ValFixup, A> = Vec::new_in(alloc);
    let mut local_fixups: Vec<ValFixup, A> = Vec::new_in(alloc);

    let (entry_hdr, switch_blk) = match kind {
        DispatchKind::Direct { disp } => (disp, disp),
        DispatchKind::Bounded { guard, decode, .. } => (guard, decode),
    };
    let entry_hdr_u32 = to_u32(entry_hdr);
    let entry_hdr_params = view.params(Block(entry_hdr_u32));
    let entry_hdr_range = view.block(Block(entry_hdr_u32));
    let entry_hdr_term = entry_hdr_range.end - 1;
    let switch_blk_u32 = to_u32(switch_blk);
    let switch_blk_params = view.params(Block(switch_blk_u32));
    let switch_blk_range = view.block(Block(switch_blk_u32));
    let switch_blk_term = switch_blk_range.end - 1;

    for b in 0..blocks {
        let b_u32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(b_u32));
        let params_end = view.params(Block(b_u32)).end;

        if let (true, DispatchKind::Bounded { decode_is_then, .. }) = (b == entry_hdr, &kind) {
            for inst in range.start..entry_hdr_term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            let mapped = copy_br_for_guard(
                &view,
                entry_hdr_term,
                &val_map,
                &blk_map,
                &prom_off,
                &prom_data,
                *decode_is_then,
                None,
                None,
                &mut func,
                &mut fixups,
            );
            set_at(&mut val_map, entry_hdr_term, mapped);
            continue;
        }

        if b == switch_blk {
            for inst in range.start..switch_blk_term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            let mapped = copy_switch_with_promoted(
                &view,
                switch_blk_term,
                &val_map,
                &blk_map,
                &prom_off,
                &prom_data,
                &mut func,
                &mut fixups,
            );
            set_at(&mut val_map, switch_blk_term, mapped);
            continue;
        }

        // Emit `b`'s own `Op::Param`s (permanent writes into `val_map`), then temporarily overlay
        // any promoted `Op::Param`s using the rollback undo log.
        for inst in range.start..params_end {
            let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
            set_at(&mut val_map, inst, mapped);
        }
        for &pv in csr_slice(&prom_off, &prom_data, b) {
            let new_p = to_u32(func.ops.len());
            func.ops.push(Op::Param.to_byte());
            func.flags.push(0);
            func.tys.push(at(view.tys, to_idx(pv)));
            func.data.push(0);
            func.attrs.push(0);
            func.locs.push(0);
            let pvi = to_idx(pv);
            with alloc = wave_alloc { undo.push((pvi, at(&val_map, pvi))) };
            set_at(&mut val_map, pvi, new_p);
        }

        if at(&dup_arm, b) {
            let term = range.end - 1;
            for inst in params_end..term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut local_fixups);
                set_at(&mut val_map, inst, mapped);
            }
            // Buffer `Jump` args before writing temporary header-param overlays (handles param swaps).
            let jat = to_idx(at(view.data, term));
            arg_buf.clear();
            for k in 0..entry_hdr_params.len() {
                let raw_arg = at(view.extra, jat + 2 + k);
                with alloc = wave_alloc { arg_buf.push(resolve_with_aliases(&val_map, &pending_aliases, raw_arg)) };
            }
            for k in 0..entry_hdr_params.len() {
                let pi = entry_hdr_params.start + k;
                with alloc = wave_alloc { undo.push((pi, at(&val_map, pi))) };
                match arg_buf.get(k).copied().unwrap_or(EmitVal::Pending(to_u32(pi))) {
                    EmitVal::New(v) => set_at(&mut val_map, pi, v),
                    EmitVal::Pending(root_old) => {
                        set_at(&mut val_map, pi, NONE);
                        with alloc = wave_alloc { pending_aliases.push((to_u32(pi), root_old)) };
                    }
                }
            }
            match kind {
                DispatchKind::Direct { .. } => {
                    // Splice `disp`'s body + promoted `Op::Switch` directly into the tail of `arm`!
                    for d_inst in entry_hdr_params.end..entry_hdr_term {
                        let mapped = copy_remapped_with_fixups(&view, d_inst, &val_map, Some(&blk_map), &mut func, &mut local_fixups);
                        with alloc = wave_alloc { undo.push((d_inst, at(&val_map, d_inst))) };
                        set_at(&mut val_map, d_inst, mapped);
                    }
                    let mapped = copy_switch_with_promoted(
                        &view,
                        entry_hdr_term,
                        &val_map,
                        &blk_map,
                        &prom_off,
                        &prom_data,
                        &mut func,
                        &mut local_fixups,
                    );
                    with alloc = wave_alloc { undo.push((entry_hdr_term, at(&val_map, entry_hdr_term))) };
                    set_at(&mut val_map, entry_hdr_term, mapped);
                }
                DispatchKind::Bounded { decode, decode_is_then, .. } => {
                    // 1. Splice `guard`'s loop-exit test + `Op::Br(cond, decode_k(), exit(args...))` into `arm`.
                    for g_inst in entry_hdr_params.end..entry_hdr_term {
                        let mapped = copy_remapped_with_fixups(&view, g_inst, &val_map, Some(&blk_map), &mut func, &mut local_fixups);
                        with alloc = wave_alloc { undo.push((g_inst, at(&val_map, g_inst))) };
                        set_at(&mut val_map, g_inst, mapped);
                    }
                    let dup_dec = at(&dup_decode_blk, b);
                    let br_flags: Option<u8> = None;
                    let br_mapped = copy_br_for_guard(
                        &view,
                        entry_hdr_term,
                        &val_map,
                        &blk_map,
                        &prom_off,
                        &prom_data,
                        decode_is_then,
                        Some(dup_dec),
                        br_flags,
                        &mut func,
                        &mut local_fixups,
                    );
                    with alloc = wave_alloc { undo.push((entry_hdr_term, at(&val_map, entry_hdr_term))) };
                    set_at(&mut val_map, entry_hdr_term, br_mapped);

                    // 2. Emit dedicated per-arm `decode_k` block immediately after `arm` with its own
                    //    opcode load, `pc + 1`, and dedicated `Op::Switch` indirect branch!
                    func.block_starts.push(to_u32(func.ops.len()));
                    func.block_kinds.push(at(view.block_kinds, decode));
                    if !switch_blk_params.is_empty() {
                        let hat = to_idx(at(view.data, entry_hdr_term));
                        let t_argc = to_idx(at(view.extra, hat + 2));
                        let dec_args_at = if decode_is_then { hat + 3 } else { hat + 3 + t_argc + 2 };
                        arg_buf.clear();
                        for k in 0..switch_blk_params.len() {
                            let raw_arg = at(view.extra, dec_args_at + k);
                            with alloc = wave_alloc { arg_buf.push(resolve_with_aliases(&val_map, &pending_aliases, raw_arg)) };
                        }
                        for k in 0..switch_blk_params.len() {
                            let pi = switch_blk_params.start + k;
                            with alloc = wave_alloc { undo.push((pi, at(&val_map, pi))) };
                            match arg_buf.get(k).copied().unwrap_or(EmitVal::Pending(to_u32(pi))) {
                                EmitVal::New(v) => set_at(&mut val_map, pi, v),
                                EmitVal::Pending(root_old) => {
                                    set_at(&mut val_map, pi, NONE);
                                    with alloc = wave_alloc { pending_aliases.push((to_u32(pi), root_old)) };
                                }
                            }
                        }
                    }
                    for d_inst in switch_blk_params.end..switch_blk_term {
                        let mapped = copy_remapped_with_fixups(&view, d_inst, &val_map, Some(&blk_map), &mut func, &mut local_fixups);
                        with alloc = wave_alloc { undo.push((d_inst, at(&val_map, d_inst))) };
                        set_at(&mut val_map, d_inst, mapped);
                    }
                    let sw_mapped = copy_switch_with_promoted(
                        &view,
                        switch_blk_term,
                        &val_map,
                        &blk_map,
                        &prom_off,
                        &prom_data,
                        &mut func,
                        &mut local_fixups,
                    );
                    with alloc = wave_alloc { undo.push((switch_blk_term, at(&val_map, switch_blk_term))) };
                    set_at(&mut val_map, switch_blk_term, sw_mapped);
                }
            }
        } else {
            for inst in params_end..range.end {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
        }

        // Resolve any per-arm pending param aliases on deferred fixups before rolling back `undo`.
        for fix in local_fixups.drain(..) {
            let remap_old = |v: u32| -> u32 {
                for &(param_old, root_old) in pending_aliases.iter().rev() {
                    if param_old == v {
                        return root_old;
                    }
                }
                v
            };
            fixups.push(match fix {
                ValFixup::Data { inst, old_val } => ValFixup::Data { inst, old_val: remap_old(old_val) },
                ValFixup::Extra { pos, old_val } => ValFixup::Extra { pos, old_val: remap_old(old_val) },
            });
        }
        pending_aliases.clear();

        // Roll back all per-block promoted/spliced overlays in reverse order.
        while let Some((idx, old)) = undo.pop() {
            set_at(&mut val_map, idx, old);
        }
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in tail_duplicate_dispatch")?;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(TailDupOutput {
        func,
        stats: TailDupStats {
            dispatches_found: 1,
            arms_duplicated: to_u32(dup_count),
        },
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;
    use super::*;
    use crate::{
        Flags, IntCond,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Val},
        func::Conv,
    };

    #[test]
    fn tail_duplicate_dispatch_duplicates_switch_into_vm_arms_and_matches_eval() {
        // Mini 4-opcode state machine (opcode = state & 3):
        //   0: acc += 3; state = 1
        //   1: acc ^= 7; state = 2
        //   2: acc += 11; state = 3
        //   3: acc += 1; state = 0 (until steps == 0 -> halt!)
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, disp, op0, op1, op2, op3, halt] = [(); 7].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let steps = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let k1 = b.iconst(Ty::I64, 1);
        let k3 = b.iconst(Ty::I64, 3);
        let k4 = b.iconst(Ty::I64, 4);
        let k7 = b.iconst(Ty::I64, 7);
        let k11 = b.iconst(Ty::I64, 11);
        b.jump((disp, &[steps, z, z]));

        b.begin(disp);
        let rem = b.param(Ty::I64);
        let st = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let is_z = b.icmp(crate::IntCond::Eq, rem, z);
        let code = b.select(Flags::NONE, is_z, k4, st);
        b.switch(
            code,
            (halt, &[acc]),
            &[
                (0, (op0, &[rem, acc])),
                (1, (op1, &[rem, acc])),
                (2, (op2, &[rem, acc])),
                (3, (op3, &[rem, acc])),
            ],
        );

        let arms = [(op0, Op::Add, k3, 1u128), (op1, Op::Xor, k7, 2), (op2, Op::Add, k11, 3), (op3, Op::Add, k1, 0)];
        for (blk, alu, kv, next_st) in arms {
            b.begin(blk);
            let r = b.param(Ty::I64);
            let a = b.param(Ty::I64);
            let r2 = b.binary(Op::Sub, Flags::NONE, r, k1);
            let a2 = b.binary(alu, Flags::NONE, a, kv);
            let ns = b.iconst(Ty::I64, next_st);
            b.jump((disp, &[r2, ns, a2]));
        }
        b.begin(halt);
        let out = b.param(Ty::I64);
        b.ret(&[out]);
        let func = b.finish_checked().unwrap();

        let dup = tail_duplicate_dispatch(func.view(), TestHeap).unwrap();
        assert_eq!(dup.stats.dispatches_found, 1);
        assert_eq!(dup.stats.arms_duplicated, 4);
        let sw_count = (0..dup.func.view().len()).filter(|&i| dup.func.view().op(i) == Op::Switch).count();
        assert_eq!(sw_count, 5, "expected 1 initial + 4 per-arm Switch dispatches!");

        for &n in &[0u128, 1, 2, 3, 4, 15, 40] {
            let Outcome::Returned(a) = eval::run_in(func.view(), &[Val::Int(n)], 50_000, TestHeap).unwrap() else { panic!() };
            let Outcome::Returned(c) = eval::run_in(dup.func.view(), &[Val::Int(n)], 50_000, TestHeap).unwrap() else { panic!() };
            assert_eq!(a, c, "taildup mismatch at n={n}");
        }
    }

    fn build_bounded_bytecode_vm(decode_in_then: bool) -> Func<TestHeap> {
        // Exact 2-block bounded interpreter loop shape (`dispatch -> Br -> decode(Switch) -> arms -> dispatch`)
        // matching `opt_vs_llvm::lir_bytecode_vm`, reading opcodes from an embedded 32-byte datum.
        let opcodes: [u8; 32] = [
            0, 2, 5, 1, 4, 3, 6, 7, 2, 0, 4, 6, 1, 5, 7, 3,
            3, 6, 0, 4, 2, 7, 5, 1, 6, 1, 3, 0, 5, 2, 4, 7,
        ];
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let ops_data = b.data(&opcodes, 0, &[]);

        let entry = b.create_block(BlockKind::Normal);
        let dispatch = b.create_block(BlockKind::Normal);
        let decode = b.create_block(BlockKind::Normal);
        let arms = [(); 8].map(|_| b.create_block(BlockKind::Normal));
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let ops = b.data_addr(ops_data);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((dispatch, &[zero, one]));

        b.begin(dispatch);
        let pc = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        if decode_in_then {
            let keep = b.icmp(IntCond::Ult, pc, n);
            b.br(Flags::NONE, keep, (decode, &[]), (exit, &[acc]));
        } else {
            let done = b.icmp(IntCond::Uge, pc, n);
            b.br(Flags::NONE, done, (exit, &[acc]), (decode, &[]));
        }

        b.begin(decode);
        let p = b.ptr_add(Flags::NONE, ops, pc);
        let op = b.load(Ty::I8, Flags::NONE, p, 0, MemAttrs::aligned(0));
        let pc2 = b.binary(Op::Add, Flags::NONE, pc, one);
        b.switch(
            op,
            (arms[7], &[]),
            &[
                (0, (arms[0], &[])),
                (1, (arms[1], &[])),
                (2, (arms[2], &[])),
                (3, (arms[3], &[])),
                (4, (arms[4], &[])),
                (5, (arms[5], &[])),
                (6, (arms[6], &[])),
            ],
        );

        b.begin(arms[0]);
        let c3 = b.iconst(Ty::I64, 3);
        let a0 = b.binary(Op::Add, Flags::NONE, acc, c3);
        b.jump((dispatch, &[pc2, a0]));

        b.begin(arms[1]);
        let a1 = b.binary(Op::Sub, Flags::NONE, acc, one);
        b.jump((dispatch, &[pc2, a1]));

        b.begin(arms[2]);
        let c5 = b.iconst(Ty::I64, 5);
        let a2 = b.binary(Op::Mul, Flags::NONE, acc, c5);
        b.jump((dispatch, &[pc2, a2]));

        b.begin(arms[3]);
        let cx = b.iconst(Ty::I64, 0x55aa);
        let a3 = b.binary(Op::Xor, Flags::NONE, acc, cx);
        b.jump((dispatch, &[pc2, a3]));

        b.begin(arms[4]);
        let s3 = b.iconst(Ty::I64, 3);
        let sh = b.binary(Op::Ashr, Flags::NONE, acc, s3);
        let a4 = b.binary(Op::Add, Flags::NONE, acc, sh);
        b.jump((dispatch, &[pc2, a4]));

        b.begin(arms[5]);
        let sh1 = b.binary(Op::Shl, Flags::NONE, acc, one);
        let c7 = b.iconst(Ty::I64, 7);
        let a5 = b.binary(Op::Xor, Flags::NONE, sh1, c7);
        b.jump((dispatch, &[pc2, a5]));

        b.begin(arms[6]);
        let c17 = b.iconst(Ty::I64, 17);
        let a6 = b.binary(Op::Add, Flags::NONE, acc, c17);
        b.jump((dispatch, &[pc2, a6]));

        b.begin(arms[7]);
        let a7 = b.binary(Op::Xor, Flags::NONE, acc, one);
        b.jump((dispatch, &[pc2, a7]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        b.finish_checked().unwrap()
    }

    #[test]
    fn tail_duplicate_dispatch_duplicates_bounded_2block_bytecode_vm_and_matches_eval() {
        for decode_in_then in [true, false] {
            let func = build_bounded_bytecode_vm(decode_in_then);
            let dup = tail_duplicate_dispatch(func.view(), TestHeap).unwrap();
            assert_eq!(dup.stats.dispatches_found, 1);
            assert_eq!(dup.stats.arms_duplicated, 8, "expected all 8 bytecode arms duplicated (decode_in_then={decode_in_then})");
            let sw_count = (0..dup.func.view().len()).filter(|&i| dup.func.view().op(i) == Op::Switch).count();
            assert_eq!(sw_count, 9, "expected 1 initial + 8 per-arm Switch dispatches!");
            verify(dup.func.view()).unwrap();

            for &n in &[0u128, 1, 2, 3, 7, 16, 32] {
                let Outcome::Returned(a) = eval::run_in(func.view(), &[Val::Int(n)], 50_000, TestHeap).unwrap() else { panic!() };
                let Outcome::Returned(c) = eval::run_in(dup.func.view(), &[Val::Int(n)], 50_000, TestHeap).unwrap() else { panic!() };
                assert_eq!(a, c, "bounded 2-block taildup mismatch at n={n}, decode_in_then={decode_in_then}");
            }
        }
    }

    #[test]
    fn tail_duplicate_dispatch_handles_256_way_switch_mega_cfg_linearly() {
        // 256-way switch dispatch with heavy parallel edges (64 cases per arm) plus 64 non-dispatch
        // decoy switches beforehand to exercise the linear O(N + E) CSR candidate scan & O(1) rollback.
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let wave_allocator_decoys = blaze_own::Erased::new(alloc);
        let wave_alloc_decoys = wave_allocator_decoys.handle();
        let mut decoys = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_decoys { blaze_own::cap::Vec::with_capacity(32) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_decoys { v.free() },
        );
        for _ in 0..32 {
            with alloc = wave_alloc_decoys { decoys.push(b.create_block(BlockKind::Normal)) };
        }
        let disp = b.create_block(BlockKind::Normal);
        let arms = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        let halt = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let steps = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let k1 = b.iconst(Ty::I64, 1);
        let k3 = b.iconst(Ty::I64, 3);
        let k7 = b.iconst(Ty::I64, 7);
        let k11 = b.iconst(Ty::I64, 11);
        let k255 = b.iconst(Ty::I64, 255);
        b.jump((decoys[0], &[steps]));

        for i in 0..32 {
            b.begin(decoys[i]);
            let s = b.param(Ty::I64);
            let next = if i + 1 < 32 { decoys[i + 1] } else { disp };
            let arg1 = [s];
            let arg3 = [s, z, z];
            let target_args: &[crate::Value] = if i + 1 < 32 { &arg1 } else { &arg3 };
            let mut cases = super::super::scratch_vec(8, wave_alloc_decoys);
            for c in 0u128..8 {
                cases.push((c, (next, target_args)));
            }
            b.switch(s, (next, target_args), cases.as_slice());
        }

        b.begin(disp);
        let rem = b.param(Ty::I64);
        let st = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let is_z = b.icmp(IntCond::Eq, rem, z);
        let byte = b.binary(Op::And, Flags::NONE, st, k255);
        let code = b.select(Flags::NONE, is_z, k255, byte);
        let arm_args = [rem, acc];
        let mut cases = super::super::scratch_vec(255, wave_alloc_decoys);
        for c in 0u128..255 {
            let target_arm = arms[usize::try_from(c % 4).unwrap_or(0)];
            cases.push((c, (target_arm, arm_args.as_slice())));
        }
        b.switch(code, (halt, &[acc]), cases.as_slice());

        let arm_ops = [
            (arms[0], Op::Add, k3, 1u128),
            (arms[1], Op::Xor, k7, 2),
            (arms[2], Op::Add, k11, 3),
            (arms[3], Op::Add, k1, 0),
        ];
        for (blk, alu, kv, next_st) in arm_ops {
            b.begin(blk);
            let r = b.param(Ty::I64);
            let a = b.param(Ty::I64);
            let r2 = b.binary(Op::Sub, Flags::NONE, r, k1);
            let a2 = b.binary(alu, Flags::NONE, a, kv);
            let ns = b.iconst(Ty::I64, next_st);
            b.jump((disp, &[r2, ns, a2]));
        }

        b.begin(halt);
        let out = b.param(Ty::I64);
        b.ret(&[out]);

        let func = b.finish_checked().unwrap();
        let dup = tail_duplicate_dispatch(func.view(), alloc).unwrap();
        assert_eq!(dup.stats.dispatches_found, 1);
        assert_eq!(dup.stats.arms_duplicated, 4);
        verify(dup.func.view()).unwrap();

        for &n in &[0u128, 1, 4, 15, 32] {
            let Outcome::Returned(a) = eval::run_in(func.view(), &[Val::Int(n)], 50_000, alloc).unwrap() else { panic!() };
            let Outcome::Returned(c) = eval::run_in(dup.func.view(), &[Val::Int(n)], 50_000, alloc).unwrap() else { panic!() };
            assert_eq!(a, c, "256-way switch taildup mismatch at n={n}");
        }
    }
}
