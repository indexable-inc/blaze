//! Move a verified AArch64 save/restore frame off acyclic early-return paths.

use core::ops::Range;

use blaze_own::{Alloc, cap::Vec};

use crate::{ScratchVecGuard, scalar::{to_idx, vec_filled}, scratch_vec};

use super::edge_csel::{explicit_phys_masks, raw_cfg_or_layout_dependent, retarget};
use super::mfunc::{
    AddrMode, MBlock, MFunc, MInstFlags, MNoteKind, MOp, MReg, MemSize, NO_NOTE, NO_VFLAG, PReg,
    a64_abi,
};

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ShrinkWrapStats {
    pub shrink_wrapped_fns: u32,
    pub frameless_leaf_fns: u32,
    pub early_returns_freed: u32,
    pub preheaders_inserted: u32,
}

const FP: MReg = MReg::p(PReg::FP);
const LR: MReg = MReg::p(PReg::LR);
const BRANCH: MInstFlags = MInstFlags::TERMINATOR;

fn index(block: MBlock) -> usize {
    usize::try_from(block.0).unwrap_or(usize::MAX)
}

fn pinned_op(func: &MFunc<'_>, i: usize) -> Option<MOp> {
    let op = *func.ops.get(i)?;
    if func.flags.get(i) != Some(&frame_flags(op))
        || func.note_idx.get(i) != Some(&NO_NOTE)
        || func.vflag_def.get(i) != Some(&NO_VFLAG)
        || func.vflag_use.get(i) != Some(&NO_VFLAG)
    {
        return None;
    }
    Some(op)
}

fn frame_flags(op: MOp) -> MInstFlags {
    let flags = if matches!(op, MOp::Stp { .. } | MOp::Str { .. }) {
        MInstFlags::MEM_WRITE
    } else if matches!(op, MOp::Ldp { .. } | MOp::Ldr { .. }) {
        MInstFlags::MEM_READ
    } else {
        MInstFlags::NONE
    };
    MInstFlags::PINNED.union(flags)
}

fn stack_add(imm12: u16, shift12: bool) -> MOp {
    MOp::AddImm { dst: MReg::SP, rn: MReg::SP, imm12, shift12, wide: true, sets_flags: false }
}

fn stack_adjust_inverse(op: MOp) -> Option<MOp> {
    let MOp::SubImm {
        dst: MReg::SP,
        rn: MReg::SP,
        imm12: imm12 @ 1..=4095,
        shift12,
        wide: true,
        sets_flags: false,
    } = op else {
        return None;
    };
    let bytes = u32::from(imm12) << if shift12 { 12 } else { 0 };
    (bytes & 15 == 0).then_some(stack_add(imm12, shift12))
}

fn frame_record() -> MOp {
    MOp::Stp {
        src0: FP,
        src1: LR,
        base: MReg::SP,
        off: -16,
        size: MemSize::X64,
        post_idx: false,
        pre_idx: true,
    }
}

fn restore_pair(dst0: MReg, dst1: MReg, off: i16, size: MemSize, post_idx: bool) -> MOp {
    MOp::Ldp { dst0, dst1, base: MReg::SP, off, size, post_idx, pre_idx: false }
}

fn save_bit(reg: MReg, size: MemSize) -> Option<u64> {
    match size {
        MemSize::X64 => {
            let MReg::P(PReg::Gpr(r)) = reg else { return None };
            a64_abi::is_callee_saved_gpr(r, true).then(|| 1u64 << r)
        }
        MemSize::D64 | MemSize::Q128 => {
            let MReg::P(PReg::V(r)) = reg else { return None };
            a64_abi::is_callee_saved_fp(r).then(|| 1u64 << (32 + r))
        }
        MemSize::B8 | MemSize::H16 | MemSize::W32 | MemSize::S32 => None,
    }
}

fn save_pair_mask(a: MReg, b: MReg, size: MemSize) -> Option<u64> {
    (a != b).then_some(())?;
    Some(save_bit(a, size)? | save_bit(b, size)?)
}

fn prologue<'a>(
    func: &MFunc<'a>,
    entry: MBlock,
) -> Option<(Range<usize>, ScratchVecGuard<'a, MOp>, u64)> using alloc: Alloc<'a> {
    let bounds = func.block_inst_range(entry);
    let mut pos = bounds.start;
    let at = |i| (i < bounds.end).then(|| pinned_op(func, i)).flatten();
    let mut mirror = scratch_vec(Vec::new());
    let mut saved = 0;
    if at(pos)? == frame_record() {
        let set_fp = MOp::AddImm {
            dst: FP,
            rn: MReg::SP,
            imm12: 0,
            shift12: false,
            wide: true,
            sets_flags: false,
        };
        if at(pos + 1)? != set_fp {
            return None;
        }
        mirror.0.push(restore_pair(FP, LR, 16, MemSize::X64, true));
        saved = save_pair_mask(FP, LR, MemSize::X64)?;
        pos += 2;
        let mut last_pair = None;
        while let Some(MOp::Stp {
            src0,
            src1,
            base: MReg::SP,
            off: -16,
            size,
            post_idx: false,
            pre_idx: true,
        }) = at(pos)
        {
            let pair = (src0, src1, size);
            if !matches!(pair, (MReg::P(PReg::Gpr(hi)), MReg::P(PReg::Gpr(lo)), MemSize::X64)
                if a64_abi::is_canonical_unwind_x_pair(hi, lo))
                && !matches!(pair, (MReg::P(PReg::V(hi)), MReg::P(PReg::V(lo)), MemSize::D64)
                    if a64_abi::is_canonical_unwind_d_pair(hi, lo))
            {
                return None;
            }
            let bits = save_pair_mask(src0, src1, size)?;
            let pair = bits.trailing_zeros();
            if saved & bits != 0 || last_pair.is_some_and(|last| last >= pair) {
                return None;
            }
            last_pair = Some(pair);
            saved |= bits;
            mirror.0.push(restore_pair(src0, src1, 16, size, true));
            pos += 1;
        }
        if let Some(add) = at(pos).and_then(stack_adjust_inverse) {
            mirror.0.push(add);
            pos += 1;
        }
        mirror.as_mut_slice().reverse();
    } else {
        let sub = at(pos)?;
        let add = stack_adjust_inverse(sub)?;
        let MOp::SubImm { imm12, shift12, .. } = sub else { return None };
        let bytes = u32::from(imm12) << if shift12 { 12 } else { 0 };
        let mut last_end = 0;
        pos += 1;
        while let Some(op) = at(pos) {
            // An in-frame offset can still be unencodable. Validate before removing
            // any save/restore that would otherwise be checked by post-RA mverify.
            let (restore, bits, off, width) = if let MOp::Stp {
                src0,
                src1,
                base: MReg::SP,
                off,
                size,
                post_idx: false,
                pre_idx: false,
            } = op {
                super::mopt::legal_pair_offset(i32::from(off), size)?;
                (
                    restore_pair(src0, src1, off, size, false),
                    save_pair_mask(src0, src1, size)?,
                    i32::from(off),
                    2 * size.byte_size(),
                )
            } else if let MOp::Str { src, addr: AddrMode::BaseOff { base: MReg::SP, off }, size } = op {
                super::misel::fits_base_off_checked(i64::from(off), size)?;
                (
                    MOp::Ldr {
                        dst: src,
                        addr: AddrMode::BaseOff { base: MReg::SP, off },
                        size,
                        signed: false,
                    },
                    save_bit(src, size)?,
                    off,
                    size.byte_size(),
                )
            } else {
                break;
            };
            let off = u32::try_from(off).ok()?;
            if saved & bits != 0 || off < last_end || off.checked_add(width)? > bytes {
                return None;
            }
            last_end = off + width;
            saved |= bits;
            mirror.0.push(restore);
            pos += 1;
        }
        if mirror.is_empty() {
            return None;
        }
        // Offset restores issued by insert_prologue_epilogue use the same order as the saves.
        mirror.0.push(add);
    }
    if pos < bounds.end
        && func.flags.get(pos)?.contains(MInstFlags::PINNED)
        && matches!(
            func.ops.get(pos)?,
            MOp::Stp { .. }
                | MOp::Str { .. }
                | MOp::SubImm { dst: MReg::SP, .. }
                | MOp::LogicalImm { dst: MReg::SP, .. }
                | MOp::MovSp { src: MReg::SP, .. }
                | MOp::AddImm { dst: FP, .. }
                | MOp::MovImm { dst: MReg::P(PReg::X17), .. }
        )
    {
        return None;
    }
    Some((bounds.start..pos, mirror, saved))
}

// Kahn traversal consumes the predecessor counts before rebuilding assigns preheaders.
#[derive(Clone, Copy, Default)]
enum BlockVisit {
    #[default]
    Unseen,
    Pending(u32),
    Preheader(MBlock),
}

#[derive(Clone, Copy, Default)]
struct BlockState {
    visit: BlockVisit,
    clean: bool,
    early_ret: bool,
    prefix: bool,
    direct_save: bool,
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<BlockState>() == 12);

// Every deferred definition must dominate every exit from entry. Its source
// survives the verified prologue (only SP and FP are written there).
#[derive(Default)]
struct EntryCopies {
    insts: [usize; a64_abi::CALLEE_SAVED_GPRS.len()],
    dsts: u64,
    srcs: u64,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<EntryCopies>() == 96);

impl EntryCopies {
    // Each deferred copy defines a different callee-saved register.
    fn len(&self) -> usize {
        to_idx(self.dsts.count_ones())
    }

    fn defer(&mut self, func: &MFunc<'_>, i: usize) -> bool {
        // Exclude IP0/IP1 (veneer scratch), platform X18, and all frame and saved registers.
        let Some(&MOp::Mov {
            dst: MReg::P(PReg::Gpr(dst)),
            src: MReg::P(PReg::Gpr(src @ 0..=15)),
            ..
        }) = func.ops.get(i) else {
            return false;
        };
        if !a64_abi::is_callee_saved_gpr(dst, false)
            || self.dsts & (1 << dst) != 0
            || func.flags.get(i).copied() != Some(MInstFlags::NONE)
            || func.note_idx.get(i).copied() != Some(NO_NOTE)
            || func.vflag_def.get(i).copied() != Some(NO_VFLAG)
            || func.vflag_use.get(i).copied() != Some(NO_VFLAG)
        {
            return false;
        }
        let len = self.len();
        let Some(slot) = self.insts.get_mut(len) else { return false };
        *slot = i;
        self.dsts |= 1 << dst;
        self.srcs |= 1 << src;
        true
    }

    fn insts(&self) -> &[usize] {
        self.insts.get(..self.len()).unwrap_or_default()
    }

    // Only substitute ordinary GPR reads. A W copy clears the upper half,
    // so forwarding an X read from its untruncated source would be wrong.
    fn rewrite(&self, func: &MFunc<'_>, op: &mut MOp, clobbered: u64) -> bool {
        let replace = |reg: &mut MReg, wide: bool| {
            for &i in self.insts() {
                let Some(&MOp::Mov { dst, src: MReg::P(PReg::Gpr(src)), wide: full }) = func.ops.get(i)
                else {
                    return false;
                };
                if *reg == dst {
                    if (wide && !full) || clobbered & (1 << src) != 0 {
                        return false;
                    }
                    *reg = MReg::gpr(src);
                    break;
                }
            }
            true
        };
        if let MOp::Mov { src: r, wide, .. }
        | MOp::Cbz { rt: r, wide, .. }
        | MOp::Cbnz { rt: r, wide, .. }
        | MOp::CmpImm { rn: r, wide, .. }
        | MOp::CcmpImm { rn: r, wide, .. }
        | MOp::TstImm { rn: r, wide, .. }
        | MOp::AddImm { rn: r, wide, .. }
        | MOp::SubImm { rn: r, wide, .. }
        | MOp::LogicalImm { rn: r, wide, .. } = op
        {
            replace(r, *wide)
        } else if let MOp::Tbz { rt, bit, .. } | MOp::Tbnz { rt, bit, .. } = op {
            replace(rt, *bit >= 32)
        } else if let MOp::CmpReg { rn, rm, wide, .. }
        | MOp::CcmpReg { rn, rm, wide, .. }
        | MOp::TstReg { rn, rm, wide, .. }
        | MOp::AddReg { rn, rm, wide, .. }
        | MOp::SubReg { rn, rm, wide, .. }
        | MOp::LogicalReg { rn, rm, wide, .. }
        | MOp::Csel { rn, rm, wide, .. } = op
        {
            replace(rn, *wide) && replace(rm, *wide)
        } else {
            false
        }
    }
}

fn clean_inst(func: &MFunc<'_>, i: usize, saved: u64, entry: Option<&mut EntryCopies>) -> bool {
    let (Some(op), Some(flags), Some(&note_head)) =
        (func.ops.get(i), func.flags.get(i), func.note_idx.get(i))
    else {
        return false;
    };
    if matches!(
        op,
        MOp::Bl
            | MOp::Blr { .. }
            | MOp::BExt
            | MOp::Br { .. }
            | MOp::RawWord { .. }
            | MOp::Ldr { .. }
            | MOp::Str { .. }
            | MOp::Ldp { .. }
            | MOp::Stp { .. }
            | MOp::Ldar { .. }
            | MOp::Stlr { .. }
            | MOp::Ldxr { .. }
            | MOp::Stxr { .. }
            | MOp::LseRmw { .. }
            | MOp::LseCas { .. }
            | MOp::Prfm { .. }
            | MOp::Brk { .. }
            | MOp::Udf
    ) || flags.0
        & (MInstFlags::MAY_TRAP.0
            | MInstFlags::CALL.0
            | MInstFlags::MEM_READ.0
            | MInstFlags::MEM_WRITE.0
            | MInstFlags::MEM_BARRIER.0
            | MInstFlags::VOLATILE.0)
        != 0
    {
        return false;
    }
    let mut head = note_head;
    for _ in 0..func.notes().len() {
        if head == NO_NOTE {
            break;
        }
        let Some(note) = func.notes().get(usize::try_from(head).unwrap_or(usize::MAX)) else {
            return false;
        };
        if matches!(note.kind, MNoteKind::Trap { .. } | MNoteKind::Unwind { .. }) {
            return false;
        }
        head = note.next;
    }
    let (uses, defs) = explicit_phys_masks(op, &func.copy_pairs);
    let frame_regs = (1 << 31) | (1 << 30) | (1 << 29);
    head == NO_NOTE
        && (uses | defs) & frame_regs == 0
        && (defs & saved == 0 || entry.is_some_and(|copies| copies.defer(func, i)))
}

pub fn shrink_wrap_mfunc<'a>(func: &mut MFunc<'a>, alloc: Alloc<'a>) -> ShrinkWrapStats {
    with alloc = alloc { try_shrink_wrap(func).unwrap_or_default() }
}

fn try_shrink_wrap<'a>(func: &mut MFunc<'a>) -> Option<ShrinkWrapStats> using alloc: Alloc<'a> {
    let mut stats = ShrinkWrapStats::default();
    let &entry = func.block_order.first()?;
    let n_blocks = func.block_insts.len();
    if func.is_ssa || func.ops.is_empty()
        || func.block_align16.len() != n_blocks
        || func.flags.len() != func.ops.len()
        || func.note_idx.len() != func.ops.len()
        || func.vflag_def.len() != func.ops.len()
        || func.vflag_use.len() != func.ops.len()
        || func.block_order.iter().any(|&block| index(block) >= n_blocks)
        || func.ops.iter().zip(func.flags.iter()).any(|(op, flags)| {
            op.branch_target().is_some_and(|target| index(target) >= n_blocks)
                || matches!(op, MOp::Br { .. }) && !flags.contains(MInstFlags::CALL)
                || matches!(*op, MOp::RawWord { word, .. } if raw_cfg_or_layout_dependent(word)
                    || flags.contains(MInstFlags::CALL))
        })
        // The unwind landing targets live outside MFunc and are missing from the rebuilt CFG.
        || func.notes().iter().any(|note| matches!(note.kind,
            MNoteKind::JumpTableAnchor { .. } | MNoteKind::Unwind { .. }))
    {
        return None;
    }
    func.rebuild_cfg(alloc);
    if !func.block_preds(entry).is_empty() {
        return None;
    }
    let (save, restore, saved) = prologue(func, entry)?;
    let restore = restore.as_slice();
    let mut blocks = vec_filled(n_blocks, BlockState::default());
    let blocks = blocks.as_mut_slice();
    let mut reachable = scratch_vec(Vec::with_capacity(n_blocks));
    reachable.0.push(entry);
    let mut copies = EntryCopies::default();
    blocks.get_mut(index(entry))?.visit = BlockVisit::Pending(0);
    let mut cursor = 0;
    while let Some(&block) = reachable.as_slice().get(cursor) {
        cursor += 1;
        for &succ in func.block_succs(block) {
            let state = blocks.get_mut(index(succ))?;
            if matches!(state.visit, BlockVisit::Unseen) {
                // Predecessor CSR offsets are u32.
                let Ok(count) = u32::try_from(func.block_preds(succ).len()) else { return None };
                state.visit = BlockVisit::Pending(count);
                reachable.0.push(succ);
            }
        }
        let range = func.block_inst_range(block);
        func.ops.get(range.clone())?;
        let body_start = if block == entry { save.end } else { range.start };
        let last = range.end.checked_sub(1).filter(|&i| i >= body_start);
        let exit = last
            .and_then(|i| func.ops.get(i))
            .filter(|op| matches!(op, MOp::Ret | MOp::BExt | MOp::Br { .. }));
        let ret = exit == Some(&MOp::Ret);
        let mut skip = range.end..range.end;
        if exit.is_some() {
            let start = (range.end - 1).checked_sub(restore.len())?;
            if start < body_start
                || restore.iter().enumerate().any(|(i, &op)| pinned_op(func, start + i) != Some(op))
            {
                return None;
            }
            if ret {
                skip = start..range.end - 1;
            }
        }
        let state = blocks.get_mut(index(block))?;
        state.early_ret = ret;
        let mut before_branch = block == entry;
        state.clean = (body_start..range.end).all(|i| {
            let clean = skip.contains(&i)
                || clean_inst(func, i, saved, before_branch.then_some(&mut copies));
            let Some(op) = func.ops.get(i) else { return false };
            before_branch = before_branch && op.branch_target().is_none() && !op.is_unconditional_terminator();
            clean
        });
    }
    if !blocks.get(index(entry))?.clean {
        return None;
    }

    // Kahn readiness includes every predecessor so no external edge can enter a clean block.
    let mut clean = scratch_vec(Vec::with_capacity(reachable.len()));
    let mut early = scratch_vec(Vec::with_capacity(reachable.len()));
    clean.0.push(entry);
    cursor = 0;
    while let Some(&block) = clean.as_slice().get(cursor) {
        cursor += 1;
        if blocks.get(index(block))?.early_ret {
            early.0.push(block);
        }
        for &succ in func.block_succs(block) {
            let state = blocks.get_mut(index(succ))?;
            let BlockVisit::Pending(count) = &mut state.visit else { return None };
            *count = count.saturating_sub(1);
            if *count == 0 && state.clean {
                clean.0.push(succ);
            }
        }
    }
    if early.is_empty() {
        return None;
    }
    if clean.len() == reachable.len() {
        stats.frameless_leaf_fns = stats.frameless_leaf_fns.saturating_add(1);
        for &block in clean.as_slice() {
            blocks.get_mut(index(block))?.prefix = true;
        }
    } else {
        stats.shrink_wrapped_fns = stats.shrink_wrapped_fns.saturating_add(1);
        for &block in early.as_slice() {
            blocks.get_mut(index(block))?.prefix = true;
        }
        // Every predecessor of an early return is in the Kahn prefix. Walking backwards
        // identifies the smallest prefix that still contains all paths to those returns.
        while let Some(block) = early.0.pop() {
            for &pred in func.block_preds(block) {
                let state = blocks.get_mut(index(pred))?;
                if !state.prefix {
                    state.prefix = true;
                    early.0.push(pred);
                }
            }
        }
    }

    let mut direct_saves = 0usize;
    let mut preheader_targets = early;
    preheader_targets.0.clear();
    for &block in reachable.as_slice() {
        if blocks.get(index(block))?.prefix {
            continue;
        }
        let preds = func.block_preds(block);
        let mut from_prefix = 0;
        for &pred in preds {
            if blocks.get(index(pred))?.prefix {
                from_prefix += 1;
            }
        }
        if from_prefix != 0 {
            if from_prefix == preds.len() {
                blocks.get_mut(index(block))?.direct_save = true;
                direct_saves = direct_saves.saturating_add(1);
            } else {
                preheader_targets.0.push(block);
            }
        }
    }

    let prologue_insts = || save.clone().chain(copies.insts().iter().copied());
    let preheader_count = preheader_targets.len();
    let extra_insts = direct_saves
        .saturating_add(preheader_count)
        .saturating_mul(save.len().saturating_add(copies.len()))
        .saturating_add(preheader_count)
        .saturating_add(func.block_order.len());
    if u32::try_from(n_blocks.checked_add(preheader_count)?).is_err()
        || u32::try_from(func.ops.len().checked_add(extra_insts)?).is_err()
    {
        return None;
    }
    let mut rebuilt = MFunc::with_rebuild_capacity(func, false, extra_insts, preheader_count, alloc);
    rebuilt.copy_metadata_from(func);
    for &align in func.block_align16.iter() {
        rebuilt.new_block(align);
    }
    for &block in preheader_targets.as_slice() {
        blocks.get_mut(index(block))?.visit = BlockVisit::Preheader(rebuilt.new_block(false));
        stats.preheaders_inserted = stats.preheaders_inserted.saturating_add(1);
    }
    let mut active = EntryCopies::default();
    for (pos, &block) in func.block_order.iter().enumerate() {
        let state = *blocks.get(index(block))?;
        rebuilt.begin_block(block);
        if state.direct_save {
            for i in prologue_insts() {
                rebuilt.copy_inst_from(func, i)?;
            }
        }
        let range = func.block_inst_range(block);
        let remove_restore = state.prefix && state.early_ret;
        if remove_restore {
            stats.early_returns_freed = stats.early_returns_freed.saturating_add(1);
        }
        let restore_start = if remove_restore { range.end - 1 - restore.len() } else { range.end };
        let mut falls_through = true;
        let mut clobbered = 0;
        let terminal = state.early_ret && func.block_succs(block).is_empty();
        for i in range.clone() {
            if (block == entry && save.contains(&i))
                || (remove_restore && (restore_start..range.end - 1).contains(&i))
            {
                continue;
            }
            let mut op = *func.ops.get(i)?;
            let mut changed = false;
            falls_through &= !op.is_unconditional_terminator();
            if state.prefix {
                if block == entry && copies.insts().get(active.len()) == Some(&i) {
                    // Reads before this definition still see the caller's register.
                    if !active.defer(func, i) {
                        return None;
                    }
                    continue;
                }
                if active.dsts != 0 {
                    let (uses, defs) = explicit_phys_masks(&op, &func.copy_pairs);
                    if uses & active.dsts != 0 {
                        if func.flags.get(i)?.contains(MInstFlags::PINNED)
                            || func.note_idx.get(i).copied() != Some(NO_NOTE)
                            || !active.rewrite(func, &mut op, clobbered)
                        {
                            return None;
                        }
                        if matches!(op, MOp::Mov { dst, src, wide: true } if dst == src)
                            && func.flags.get(i)?.is_empty()
                            && *func.vflag_def.get(i)? == NO_VFLAG
                            && *func.vflag_use.get(i)? == NO_VFLAG
                        {
                            continue;
                        }
                        changed = true;
                    }
                    // A terminal return may consume the last use and then reuse
                    // the source, e.g. add x0, x19, x1. No successor needs it.
                    clobbered |= defs & active.srcs;
                    if clobbered != 0 && !terminal {
                        return None;
                    }
                }
                if let Some(BlockVisit::Preheader(preheader)) =
                    op.branch_target().and_then(|b| blocks.get(index(b))).map(|s| s.visit)
                {
                    op = retarget(op, preheader);
                    changed = true;
                }
            }
            rebuilt.copy_inst_from(func, i)?;
            if changed {
                *rebuilt.ops.last_mut()? = op;
            }
        }
        if state.prefix && falls_through {
            if let Some(BlockVisit::Preheader(target)) =
                func.block_order.get(pos + 1).and_then(|&b| blocks.get(index(b))).map(|s| s.visit)
            {
                rebuilt.try_push_inst(MOp::B { target }, BRANCH)?;
            }
        }
        rebuilt.end_block(block);
    }
    for &target in preheader_targets.as_slice() {
        let BlockVisit::Preheader(preheader) = blocks.get(index(target))?.visit else { return None };
        rebuilt.begin_block(preheader);
        for i in prologue_insts() {
            rebuilt.copy_inst_from(func, i)?;
        }
        rebuilt.try_push_inst(MOp::B { target }, BRANCH)?;
        rebuilt.end_block(preheader);
    }
    rebuilt.rebuild_cfg(alloc);
    *func = rebuilt;
    Some(stats)
}

#[cfg(test)]
mod tests {
    use crate::test_support::{must_ok_msg, must_some_msg};
    use blaze_sim::{Broke, Config, Tape};
    use blaze_tier::Os;

    use blaze_own::Alloc;

    use super::{
        BRANCH, FP, LR, ShrinkWrapStats, frame_flags, frame_record, restore_pair,
        shrink_wrap_mfunc, stack_add,
    };
    use crate::opt::mfunc::{
        AddrMode, DEFAULT_RET_LIVE_GPRS, MBlock, MFunc, MFuncOpts, MInstFlags, MOp, MReg, MemSize,
        PReg, mverify,
    };

    const X0: MReg = MReg::p(PReg::X0);
    const X1: MReg = MReg::p(PReg::X1);
    const X2: MReg = MReg::p(PReg::X2);
    const X19: MReg = MReg::p(PReg::X19);
    const X20: MReg = MReg::p(PReg::X20);
    const PLAIN: MInstFlags = MInstFlags::NONE;

    const SUB_SP: MOp = MOp::SubImm {
        dst: MReg::SP,
        rn: MReg::SP,
        imm12: 16,
        shift12: false,
        wide: true,
        sets_flags: false,
    };
    const SET_FP: MOp = MOp::AddImm {
        dst: FP,
        rn: MReg::SP,
        imm12: 0,
        shift12: false,
        wide: true,
        sets_flags: false,
    };
    const CANONICAL_SAVE: MOp = MOp::Stp {
        src0: X20,
        src1: X19,
        base: MReg::SP,
        off: -16,
        size: MemSize::X64,
        post_idx: false,
        pre_idx: true,
    };
    const LEAF_SAVE: MOp = MOp::Stp {
        src0: X19,
        src1: X20,
        base: MReg::SP,
        off: 0,
        size: MemSize::X64,
        post_idx: false,
        pre_idx: false,
    };

    #[derive(Clone, Copy)]
    enum Frame {
        Canonical,
        Leaf,
    }

    #[derive(Clone, Copy)]
    enum SlowPath {
        Return,
        Clobber,
        UseCopies,
        Loop,
        EntryBackedge,
    }

    fn mov(dst: MReg, src: MReg) -> MOp {
        MOp::Mov { dst, src, wide: true }
    }

    fn fixture(
        alloc: Alloc<'static>,
        frame: Frame,
        path: SlowPath,
        entry_op: Option<MOp>,
    ) -> MFunc<'static> {
        guard_fixture(alloc, frame, path, entry_op.as_slice(), X0, &[])
    }

    fn guard_fixture(
        alloc: Alloc<'static>,
        frame: Frame,
        path: SlowPath,
        entry_ops: &[MOp],
        guard: MReg,
        early_ops: &[MOp],
    ) -> MFunc<'static> {
        let mut func = MFunc::new(MFuncOpts {
            os: Os::MacOs,
            is_ssa: false,
            ret_live_gprs: DEFAULT_RET_LIVE_GPRS,
            alloc,
        });
        let entry = func.new_block(false);
        let slow = func.new_block(false);
        let early = func.new_block(false);
        let slow_exit = matches!(path, SlowPath::Loop).then(|| func.new_block(false));

        func.begin_block(entry);
        match frame {
            Frame::Canonical => {
                for op in [frame_record(), SET_FP, CANONICAL_SAVE, SUB_SP] {
                    func.push_inst(op, frame_flags(op));
                }
            }
            Frame::Leaf => {
                func.push_inst(SUB_SP, frame_flags(SUB_SP));
                func.push_inst(LEAF_SAVE, frame_flags(LEAF_SAVE));
            }
        }
        for &op in entry_ops {
            func.push_inst(op, PLAIN);
        }
        func.push_inst(MOp::Cbz { rt: guard, target: early, wide: true }, BRANCH);
        func.end_block(entry);

        func.begin_block(slow);
        match path {
            SlowPath::Return => finish_return(&mut func, frame),
            SlowPath::UseCopies => {
                func.push_inst(
                    MOp::AddReg {
                        dst: X19, rn: X19, rm: X20, shift: None, wide: true, sets_flags: false,
                    },
                    PLAIN,
                );
                finish_slow(&mut func, frame);
            }
            SlowPath::EntryBackedge => {
                func.push_inst(MOp::B { target: entry }, BRANCH);
            }
            SlowPath::Clobber | SlowPath::Loop => {
                if slow_exit.is_some() {
                    func.push_inst(
                        MOp::AddImm {
                            dst: X0,
                            rn: X0,
                            imm12: 1,
                            shift12: false,
                            wide: true,
                            sets_flags: false,
                        },
                        PLAIN,
                    );
                }
                func.push_inst(mov(X19, X0), PLAIN);
                func.push_inst(mov(X20, X2), PLAIN);
                if slow_exit.is_some() {
                    func.push_inst(
                        MOp::SubImm {
                            dst: X1,
                            rn: X1,
                            imm12: 1,
                            shift12: false,
                            wide: true,
                            sets_flags: false,
                        },
                        PLAIN,
                    );
                    func.push_inst(MOp::Cbnz { rt: X1, target: slow, wide: true }, BRANCH);
                } else {
                    finish_slow(&mut func, frame);
                }
            }
        }
        func.end_block(slow);

        if let Some(exit) = slow_exit {
            func.begin_block(exit);
            finish_slow(&mut func, frame);
            func.end_block(exit);
        }
        func.begin_block(early);
        for &op in early_ops {
            func.push_inst(op, PLAIN);
        }
        finish_return(&mut func, frame);
        func.end_block(early);
        func.rebuild_cfg(alloc);
        func
    }

    fn finish_return(func: &mut MFunc<'_>, frame: Frame) {
        match frame {
            Frame::Canonical => {
                for op in [
                    stack_add(16, false),
                    restore_pair(X20, X19, 16, MemSize::X64, true),
                    restore_pair(FP, LR, 16, MemSize::X64, true),
                ] {
                    func.push_inst(op, frame_flags(op));
                }
            }
            Frame::Leaf => {
                let restore = restore_pair(X19, X20, 0, MemSize::X64, false);
                let adjust = stack_add(16, false);
                func.push_inst(restore, frame_flags(restore));
                func.push_inst(adjust, frame_flags(adjust));
            }
        }
        func.push_inst(MOp::Ret, BRANCH);
    }

    fn finish_slow(func: &mut MFunc<'_>, frame: Frame) {
        func.push_inst(
            MOp::AddReg { dst: X0, rn: X19, rm: X20, shift: None, wide: true, sets_flags: false },
            PLAIN,
        );
        finish_return(func, frame);
    }

    fn ops_in<'a>(func: &'a MFunc<'_>, block: MBlock) -> &'a [MOp] {
        must_some_msg(func.ops.get(func.block_inst_range(block)), "fixture block range")
    }

    fn has_frame_op(ops: &[MOp]) -> bool {
        ops.iter().any(|op| {
            matches!(
                op,
                MOp::Stp { .. }
                    | MOp::Ldp { .. }
                    | MOp::SubImm { dst: MReg::SP, .. }
                    | MOp::AddImm { dst: MReg::SP, .. }
            )
        })
    }

    #[test]
    fn shrink_wrap_canonical_frame_makes_early_return_frameless() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut func = fixture(alloc, Frame::Canonical, SlowPath::Clobber, None);
        let [entry, slow, early] = &*func.block_order else { panic!("expected three blocks") };
        let (entry, slow, early) = (*entry, *slow, *early);
        assert_eq!(mverify(&func), Ok(()));
        let stats = shrink_wrap_mfunc(&mut func, alloc);
        assert_eq!(stats.shrink_wrapped_fns, 1);
        assert_eq!(stats.early_returns_freed, 1);
        assert!(!has_frame_op(ops_in(&func, entry)));
        assert!(!has_frame_op(ops_in(&func, early)));
        let body = ops_in(&func, slow);
        assert!(body.starts_with(&[frame_record(), SET_FP, CANONICAL_SAVE, SUB_SP]));
        assert!(body.ends_with(&[
            stack_add(16, false),
            restore_pair(X20, X19, 16, MemSize::X64, true),
            restore_pair(FP, LR, 16, MemSize::X64, true),
            MOp::Ret,
        ]));
        assert_eq!(mverify(&func), Ok(()));
    }

    #[test]
    fn shrink_wrap_leaf_frame_makes_early_return_frameless() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut func = fixture(alloc, Frame::Leaf, SlowPath::Clobber, None);
        let [entry, slow, early] = &*func.block_order else { panic!("expected three blocks") };
        let (entry, slow, early) = (*entry, *slow, *early);
        assert_eq!(mverify(&func), Ok(()));
        let stats = shrink_wrap_mfunc(&mut func, alloc);
        assert_eq!(stats.shrink_wrapped_fns, 1);
        assert_eq!(stats.early_returns_freed, 1);
        assert!(!has_frame_op(ops_in(&func, entry)));
        assert!(!has_frame_op(ops_in(&func, early)));
        assert!(ops_in(&func, slow).starts_with(&[SUB_SP, LEAF_SAVE]));
        assert_eq!(mverify(&func), Ok(()));
    }

    #[test]
    fn shrink_wrap_loop_header_boundary_inserts_preheader() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut func = fixture(alloc, Frame::Canonical, SlowPath::Loop, None);
        let entry = func.block_order[0];
        let header = func.block_order[1];
        assert_eq!(mverify(&func), Ok(()));
        let stats = shrink_wrap_mfunc(&mut func, alloc);
        assert_eq!(stats.shrink_wrapped_fns, 1);
        assert_eq!(stats.preheaders_inserted, 1);
        assert!(!has_frame_op(ops_in(&func, header)));
        let preheader = *must_some_msg(func.block_order.last(), "appended preheader");
        let ops = ops_in(&func, preheader);
        assert!(ops.iter().any(|op| matches!(op, MOp::Stp { .. })));
        assert_eq!(ops.last(), Some(&MOp::B { target: header }));
        assert!(func.block_succs(entry).contains(&preheader));
        assert!(func.block_succs(header).contains(&header));
        assert_eq!(mverify(&func), Ok(()));
    }

    #[test]
    fn shrink_wrap_frameless_leaf_fastpath_strips_dead_frame() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut func = fixture(alloc, Frame::Leaf, SlowPath::Return, None);
        assert_eq!(mverify(&func), Ok(()));
        let stats = shrink_wrap_mfunc(&mut func, alloc);
        assert_eq!(stats.frameless_leaf_fns, 1);
        assert!(stats.early_returns_freed >= 1);
        assert!(!has_frame_op(&func.ops));
        assert_eq!(mverify(&func), Ok(()));
    }

    #[test]
    fn shrink_wrap_defers_guard_copies_after_saves_and_forwards_early_reads() {
        let alloc = blaze_own::testing::heap().alloc();
        let copies = [mov(X19, X0), mov(X20, X1)];
        for frame in [Frame::Canonical, Frame::Leaf] {
            let mut func = guard_fixture(
                alloc, frame, SlowPath::UseCopies, &copies, X19, &[mov(X0, X20)],
            );
            let entry = func.block_order[0];
            let slow = func.block_order[1];
            let early = func.block_order[2];
            assert_eq!(mverify(&func), Ok(()));
            assert_eq!(run_fixture(&func, 0, 7, 0), 7);
            assert_eq!(run_fixture(&func, 1, 7, 0), 15);
            assert_eq!(shrink_wrap_mfunc(&mut func, alloc).shrink_wrapped_fns, 1);
            assert_eq!(ops_in(&func, entry), &[MOp::Cbz { rt: X0, target: early, wide: true }]);
            assert_eq!(ops_in(&func, early), &[mov(X0, X1), MOp::Ret]);
            let body = ops_in(&func, slow);
            let canonical = [frame_record(), SET_FP, CANONICAL_SAVE, SUB_SP];
            let saves: &[MOp] = match frame {
                Frame::Canonical => &canonical,
                Frame::Leaf => &[SUB_SP, LEAF_SAVE],
            };
            assert!(body.starts_with(saves));
            assert!(body[saves.len()..].starts_with(&copies));
            assert_eq!(mverify(&func), Ok(()));
            assert_eq!(run_fixture(&func, 0, 7, 0), 7);
            assert_eq!(run_fixture(&func, 1, 7, 0), 15);
        }
    }

    #[test]
    fn shrink_wrap_defers_copy_once_before_loop_and_drops_identity_return() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut func = guard_fixture(
            alloc, Frame::Leaf, SlowPath::Loop, &[mov(X19, X0)], X19, &[mov(X0, X19)],
        );
        let header = func.block_order[1];
        let early = *must_some_msg(func.block_order.last(), "early return");
        assert_eq!(shrink_wrap_mfunc(&mut func, alloc).preheaders_inserted, 1);
        let preheader = *must_some_msg(func.block_order.last(), "loop preheader");
        assert_eq!(
            ops_in(&func, preheader),
            &[SUB_SP, LEAF_SAVE, mov(X19, X0), MOp::B { target: header }],
        );
        assert_eq!(ops_in(&func, early), &[MOp::Ret]);
        assert_eq!(mverify(&func), Ok(()));
        assert_eq!(run_fixture(&func, 0, 3, 5), 0);
        assert_eq!(run_fixture(&func, 1, 3, 5), 9);
    }

    #[test]
    fn shrink_wrap_preserves_pre_copy_reads_and_rejects_bypassed_copies() {
        let alloc = blaze_own::testing::heap().alloc();
        let before = mov(X2, X19);
        let copy = mov(X19, X0);
        let mut func = guard_fixture(
            alloc, Frame::Leaf, SlowPath::Clobber, &[before, copy], X19, &[mov(X0, X2)],
        );
        let entry = func.block_order[0];
        let early = func.block_order[2];
        assert_eq!(shrink_wrap_mfunc(&mut func, alloc).shrink_wrapped_fns, 1);
        assert_eq!(ops_in(&func, entry), &[before, MOp::Cbz { rt: X0, target: early, wide: true }]);
        assert_eq!(run_fixture(&func, 0, 0, 0), !0u64);

        let mut bypass = guard_fixture(
            alloc, Frame::Leaf, SlowPath::Clobber, &[MOp::Nop, copy], X19, &[],
        );
        let guard = bypass.block_inst_range(bypass.block_order[0]).start + 2;
        bypass.ops[guard] = MOp::Cbz { rt: X1, target: bypass.block_order[2], wide: true };
        bypass.flags[guard] = BRANCH;
        assert_eq!(shrink_wrap_mfunc(&mut bypass, alloc), ShrinkWrapStats::default());
    }

    #[test]
    fn shrink_wrap_forwards_word_copy_to_word_reads_only() {
        let alloc = blaze_own::testing::heap().alloc();
        let copy = MOp::Mov { dst: X19, src: X0, wide: false };
        let read = MOp::Mov { dst: X0, src: X19, wide: false };
        let mut func = guard_fixture(
            alloc, Frame::Leaf, SlowPath::Clobber, &[copy], X1, &[read],
        );
        let slow = func.block_order[1];
        let early = func.block_order[2];
        assert_eq!(shrink_wrap_mfunc(&mut func, alloc).shrink_wrapped_fns, 1);
        assert!(ops_in(&func, slow).starts_with(&[SUB_SP, LEAF_SAVE, copy]));
        // mov w0, w0 still zero-extends the result.
        assert_eq!(
            ops_in(&func, early),
            &[MOp::Mov { dst: X0, src: X0, wide: false }, MOp::Ret],
        );
        assert_eq!(mverify(&func), Ok(()));
    }

    #[test]
    fn shrink_wrap_rejects_clobbered_sources_redefined_copies_and_widened_reads() {
        let alloc = blaze_own::testing::heap().alloc();
        let copy = mov(X19, X0);
        let clobber = mov(X0, X1);
        let redefine = mov(X19, X2);
        let narrow = MOp::Mov { dst: X19, src: X0, wide: false };
        let cases: &[(&[MOp], &[MOp])] = &[
            (&[copy, clobber], &[]),
            (&[copy, redefine], &[]),
            (&[copy], &[clobber, mov(X0, X19)]),
            (&[copy], &[redefine]),
            (&[narrow], &[]),
        ];
        for &(guard, early) in cases {
            let mut func = guard_fixture(
                alloc, Frame::Leaf, SlowPath::Clobber, guard, X19, early,
            );
            assert_eq!(mverify(&func), Ok(()));
            assert_eq!(shrink_wrap_mfunc(&mut func, alloc), ShrinkWrapStats::default());
            assert!(func.ops.starts_with(&[SUB_SP, LEAF_SAVE]));
        }
    }

    #[test]
    fn shrink_wrap_rejects_stack_use_faulting_load_saved_write_and_entry_backedge() {
        let alloc = blaze_own::testing::heap().alloc();
        for (path, entry_op) in [
            (
                SlowPath::Clobber,
                Some(MOp::Ldr {
                    dst: X1,
                    addr: AddrMode::BaseOff { base: MReg::SP, off: 16 },
                    size: MemSize::X64,
                    signed: false,
                }),
            ),
            (
                SlowPath::Clobber,
                Some(MOp::Ldr {
                    dst: X1,
                    addr: AddrMode::BaseOff { base: X2, off: 0 },
                    size: MemSize::X64,
                    signed: false,
                }),
            ),
            (SlowPath::Clobber, Some(mov(X19, X20))),
            (SlowPath::EntryBackedge, None),
        ] {
            let mut func = fixture(alloc, Frame::Leaf, path, entry_op);
            assert_eq!(mverify(&func), Ok(()));
            assert_eq!(shrink_wrap_mfunc(&mut func, alloc), ShrinkWrapStats::default());
        }
    }

    // Execute the fixture subset on any host, checking that every return restores its frame.
    fn run_fixture(func: &MFunc<'_>, x0: u64, x1: u64, x2: u64) -> u64 {
        const INITIAL_SP: u64 = 48;
        let mut regs = [0; 32];
        regs[..3].copy_from_slice(&[x0, x1, x2]);
        regs[19] = !x0;
        regs[20] = !x2;
        regs[29] = 0x1000;
        regs[30] = 0x2000;
        regs[31] = INITIAL_SP;
        let mut stack = [None; 6];
        let reg = |operand| match operand {
            MReg::P(PReg::Gpr(n)) => usize::from(n),
            MReg::SP => 31,
            MReg::V(_) | MReg::P(PReg::Xzr | PReg::V(_) | PReg::Nzcv) => {
                panic!("unexpected register {operand:?}")
            }
        };
        let mut block = func.block_order[0];
        for _ in 0..24 {
            let mut target = None;
            for &op in ops_in(func, block) {
                match op {
                    MOp::Stp {
                        src0,
                        src1,
                        base: MReg::SP,
                        off,
                        pre_idx,
                        post_idx: false,
                        size: MemSize::X64,
                    } => {
                        let at = regs[31].wrapping_add_signed(i64::from(off));
                        let slot = must_ok_msg(usize::try_from(at / 8), "fixture stack offset");
                        assert_eq!(at % 16, 0);
                        assert_eq!((stack[slot], stack[slot + 1]), (None, None));
                        stack[slot] = Some(regs[reg(src0)]);
                        stack[slot + 1] = Some(regs[reg(src1)]);
                        if pre_idx {
                            regs[31] = at;
                        }
                    }
                    MOp::Ldp {
                        dst0,
                        dst1,
                        base: MReg::SP,
                        off,
                        pre_idx: false,
                        post_idx,
                        size: MemSize::X64,
                    } => {
                        let adjusted = regs[31].wrapping_add_signed(i64::from(off));
                        let at = if post_idx { regs[31] } else { adjusted };
                        let slot = must_ok_msg(usize::try_from(at / 8), "fixture stack offset");
                        assert_eq!(at % 16, 0);
                        regs[reg(dst0)] = must_some_msg(stack[slot].take(), "restore first saved register");
                        regs[reg(dst1)] =
                            must_some_msg(stack[slot + 1].take(), "restore second saved register");
                        if post_idx {
                            regs[31] = adjusted;
                        }
                    }
                    MOp::Mov { dst, src, wide: true } => regs[reg(dst)] = regs[reg(src)],
                    MOp::AddImm {
                        dst,
                        rn,
                        imm12,
                        shift12: false,
                        wide: true,
                        sets_flags: false,
                    } => regs[reg(dst)] = regs[reg(rn)].wrapping_add(u64::from(imm12)),
                    MOp::SubImm {
                        dst,
                        rn,
                        imm12,
                        shift12: false,
                        wide: true,
                        sets_flags: false,
                    } => regs[reg(dst)] = regs[reg(rn)].wrapping_sub(u64::from(imm12)),
                    MOp::AddReg { dst, rn, rm, shift: None, wide: true, sets_flags: false } => {
                        regs[reg(dst)] = regs[reg(rn)].wrapping_add(regs[reg(rm)])
                    }
                    MOp::Cbz { rt, target: next, wide: true } if regs[reg(rt)] == 0 => {
                        target = Some(next)
                    }
                    MOp::Cbnz { rt, target: next, wide: true } if regs[reg(rt)] != 0 => {
                        target = Some(next)
                    }
                    MOp::Cbz { wide: true, .. } | MOp::Cbnz { wide: true, .. } => {}
                    MOp::B { target: next } => target = Some(next),
                    MOp::Ret => {
                        assert_eq!((regs[19], regs[20]), (!x0, !x2));
                        assert_eq!((regs[29], regs[30], regs[31]), (0x1000, 0x2000, INITIAL_SP));
                        assert_eq!(stack, [None; 6]);
                        return regs[0];
                    }
                    MOp::Mov { .. } | MOp::MovImm { .. } | MOp::MovSp { .. } | MOp::AddImm { .. }
                    | MOp::SubImm { .. } | MOp::AddReg { .. } | MOp::SubReg { .. }
                    | MOp::AddExt { .. } | MOp::SubExt { .. } | MOp::LogicalImm { .. }
                    | MOp::LogicalReg { .. } | MOp::Mvn { .. } | MOp::ShiftVar { .. }
                    | MOp::Ubfm { .. } | MOp::Sbfm { .. } | MOp::Bfxil { .. } | MOp::Extr { .. }
                    | MOp::Rbit { .. } | MOp::Clz { .. } | MOp::Rev { .. } | MOp::Mul { .. }
                    | MOp::Madd { .. } | MOp::Msub { .. } | MOp::Umulh { .. } | MOp::Smulh { .. }
                    | MOp::CarryAddSub { .. } | MOp::Udiv { .. } | MOp::Sdiv { .. }
                    | MOp::Umin { .. } | MOp::Umax { .. } | MOp::Smin { .. } | MOp::Smax { .. }
                    | MOp::CmpImm { .. } | MOp::CmpReg { .. } | MOp::TstImm { .. }
                    | MOp::TstReg { .. } | MOp::CcmpImm { .. } | MOp::CcmpReg { .. }
                    | MOp::Csel { .. } | MOp::Csinc { .. } | MOp::Csinv { .. } | MOp::Csneg { .. }
                    | MOp::Ldr { .. } | MOp::Str { .. } | MOp::Ldp { .. } | MOp::Stp { .. }
                    | MOp::FpAlu { .. } | MOp::FpCmp { .. } | MOp::Fcsel { .. }
                    | MOp::VecAlu { .. } | MOp::Adrp { .. } | MOp::AddLo12 { .. }
                    | MOp::AdrTable { .. } | MOp::Bl | MOp::BExt | MOp::Blr { .. } | MOp::Br { .. }
                    | MOp::BCond { .. } | MOp::Cbz { .. } | MOp::Cbnz { .. } | MOp::Tbz { .. }
                    | MOp::Tbnz { .. } | MOp::Brk { .. } | MOp::Prfm { .. } | MOp::Crc32 { .. }
                    | MOp::Sha256H { .. } | MOp::Sha256H2 { .. } | MOp::Sha256Su0 { .. }
                    | MOp::Sha256Su1 { .. } | MOp::Ldar { .. } | MOp::Stlr { .. }
                    | MOp::LseRmw { .. } | MOp::LseCas { .. } | MOp::Ldxr { .. } | MOp::Stxr { .. }
                    | MOp::Udf | MOp::Nop | MOp::ParallelCopy { .. } | MOp::RawWord { .. } => {
                        panic!("unexpected fixture instruction {op:?}")
                    }
                }
                if target.is_some() {
                    break;
                }
            }
            block = target.unwrap_or_else(|| {
                *must_some_msg(func.block_order.iter().skip_while(|&&id| id != block).nth(1), "fallthrough")
            });
        }
        panic!("fixture did not return");
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn call_with_saved_registers(
        entry: extern "C" fn(u64, u64, u64) -> u64,
        mut x0: u64,
        x1: u64,
        x2: u64,
    ) -> u64 {
        let saved19 = !x0;
        let saved20 = !x2;
        let actual19: u64;
        let actual20: u64;
        // SAFETY: Pass the typed AAPCS64 entry directly in x16 and its arguments in x0..x2.
        // The 16-byte push preserves SP alignment and saves Rust's x19/x20 across the probe.
        // Restore both and SP, report the observed values in x9/x10, and declare C clobbers
        // (including the link register overwritten by blr).
        unsafe {
            core::arch::asm!(
                "stp x19, x20, [sp, #-16]!",
                "mov x19, x9",
                "mov x20, x10",
                "blr x16",
                "mov x9, x19",
                "mov x10, x20",
                "ldp x19, x20, [sp], #16",
                inlateout("x0") x0,
                in("x1") x1,
                in("x2") x2,
                in("x16") entry,
                inout("x9") saved19 => actual19,
                inout("x10") saved20 => actual20,
                clobber_abi("C"),
            );
        }
        assert_eq!((actual19, actual20), (saved19, saved20));
        x0
    }

    #[test]
    fn shrink_wrap_blaze_sim_differential_and_native_parity() {
        let alloc = blaze_own::testing::heap().alloc();
        blaze_sim::check(Config::cases(48), |tape: &Tape| -> Result<(), Broke> {
            let frame = if tape.coin("use leaf frame") { Frame::Leaf } else { Frame::Canonical };
            let path =
                if tape.coin("loop on slow path") { SlowPath::Loop } else { SlowPath::Clobber };
            let original = fixture(alloc, frame, path, None);
            let mut optimized = fixture(alloc, frame, path, None);
            assert_eq!(mverify(&original), Ok(()));
            assert_eq!(shrink_wrap_mfunc(&mut optimized, alloc).shrink_wrapped_fns, 1);
            assert_eq!(mverify(&optimized), Ok(()));

            let slow_input = 1 + tape.below(512, "nonzero x0");
            let iterations = 1 + tape.below(16, "loop iterations");
            let addend = tape.next_u64("slow path addend");
            let increments = if matches!(path, SlowPath::Loop) { iterations } else { 0 };
            let slow_result = slow_input.wrapping_add(addend).wrapping_add(increments);
            let cases = [(0, 0), (slow_input, slow_result)];
            for (input, expected) in cases {
                assert_eq!(run_fixture(&original, input, iterations, addend), expected);
                assert_eq!(run_fixture(&optimized, input, iterations, addend), expected);
            }

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                use crate::opt::edge_csel::test_executable;

                let before = test_executable(&original, alloc);
                let after = test_executable(&optimized, alloc);
                // SAFETY: Both verified fixtures take three u64s and return x0. The interpreter
                // above checked balanced frames and aligned stack slots for both paths. Both
                // RX mappings outlive every call below.
                let (baseline_fn, optimized_fn) = unsafe { (before.as_fn(), after.as_fn()) };
                for (input, expected) in cases {
                    let baseline = call_with_saved_registers(baseline_fn, input, iterations, addend);
                    assert_eq!(baseline, expected);
                    assert_eq!(
                        call_with_saved_registers(optimized_fn, input, iterations, addend),
                        baseline
                    );
                }
            }
            Ok(())
        });
    }

    #[test]
    fn shrink_wrap_rebuild_pre_sizes_mfunc_without_bump_doubling() {
        use blaze_own::testing::{TestArena, TestArenaOpts};

        let arena = TestArena::new(TestArenaOpts { chunk: 256 << 10 });
        let alloc = arena.arena().alloc();
        let mut func = MFunc::with_capacity(
            MFuncOpts {
                os: Os::MacOs,
                is_ssa: false,
                ret_live_gprs: DEFAULT_RET_LIVE_GPRS,
                alloc,
            },
            32,
            4,
            0,
        );
        let entry = func.new_block(false);
        let slow = func.new_block(false);
        let early = func.new_block(false);
        func.begin_block(entry);
        func.push_inst(frame_record(), frame_flags(frame_record()));
        func.push_inst(SET_FP, frame_flags(SET_FP));
        func.push_inst(CANONICAL_SAVE, frame_flags(CANONICAL_SAVE));
        func.push_inst(MOp::Cbz { rt: X0, target: early, wide: true }, BRANCH);
        func.push_inst(MOp::B { target: slow }, BRANCH);
        func.end_block(entry);
        func.begin_block(slow);
        func.push_inst(MOp::Mov { dst: X19, src: X0, wide: true }, PLAIN);
        func.push_inst(MOp::Mov { dst: X0, src: X19, wide: true }, PLAIN);
        let r_cs = restore_pair(X20, X19, 16, MemSize::X64, true);
        let r_fp = restore_pair(FP, LR, 16, MemSize::X64, true);
        func.push_inst(r_cs, frame_flags(r_cs));
        func.push_inst(r_fp, frame_flags(r_fp));
        func.push_inst(MOp::Ret, BRANCH);
        func.end_block(slow);
        func.begin_block(early);
        func.push_inst(MOp::MovImm { dst: X0, imm: 0, wide: true }, PLAIN);
        func.push_inst(r_cs, frame_flags(r_cs));
        func.push_inst(r_fp, frame_flags(r_fp));
        func.push_inst(MOp::Ret, BRANCH);
        func.end_block(early);

        let before = arena.used();
        let stats = shrink_wrap_mfunc(&mut func, alloc);
        let delta = arena.used().saturating_sub(before);
        assert_eq!(stats.shrink_wrapped_fns, 1);
        assert_eq!(stats.early_returns_freed, 1);
        assert_eq!(mverify(&func), Ok(()));
        assert!(delta < 8192, "pre-sized shrink_wrap rebuild must stay compact on bump arena (used {delta} B)");
    }
}
