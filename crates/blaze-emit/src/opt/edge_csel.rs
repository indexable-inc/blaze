//! Post-allocation AArch64 edge-move hoisting and diamond lowering.

use blaze_lir::cfg::CfgAnalysis;
use blaze_own::{Alloc, BrandedAlloc, LinearGuard, cap::BrandedVec};
use blaze_tier::CallClobbers;

use crate::ScratchVecGuard;
use crate::scalar::{at, set_at, vec_filled};
use super::mfunc::{
    MBlock, MCond, MFunc, MInstFlags, MNoteKind, MOp, MReg, NO_NOTE, NO_VFLAG, PReg,
    a64_abi,
};
use super::mra::{to_idx, visit_op_defs, visit_op_uses};

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct EdgeCselStats {
    pub moves_hoisted: u32,
    pub csels_emitted: u32,
    pub trampolines_eliminated: u32,
}

const CALLEE_SAVED: u64 = a64_abi::CALLEE_SAVED_WITH_SP_MASK;
const CALL_ARGS: u64 = a64_abi::ALL_CALL_ARG_PHYS_MASK;
const CALL_CLOBBERS: u64 = CallClobbers::C_ABI_ARM64.clobbered.0;

fn preg_mask(reg: PReg) -> u64 {
    match reg {
        PReg::Gpr(n @ 0..=30) => 1 << n,
        PReg::Sp => 1 << 31,
        PReg::V(n @ 0..=31) => 1 << (32 + n),
        PReg::Gpr(31..) | PReg::V(32..) | PReg::Xzr | PReg::Nzcv => 0,
    }
}

fn reg_mask(reg: MReg) -> u64 {
    reg.as_phys().map_or(0, preg_mask)
}

pub(super) fn retarget(mut op: MOp, to: MBlock) -> MOp {
    let _ = op.retarget_branch(to);
    op
}

fn flags(func: &MFunc<'_>, i: usize) -> MInstFlags {
    func.flags.get(i).copied().unwrap_or(MInstFlags::NONE)
}

fn movable(func: &MFunc<'_>, i: usize) -> bool {
    let protected = MInstFlags::PINNED.0
        | MInstFlags::VOLATILE.0
        | MInstFlags::MAY_TRAP.0
        | MInstFlags::CALL.0
        | MInstFlags::MEM_BARRIER.0;
    (flags(func, i).0 & protected) == 0 && func.note_idx.get(i) == Some(&NO_NOTE)
}

fn call_clobbers(func: &MFunc<'_>, i: usize) -> u64 {
    let mut head = func.note_idx.get(i).copied().unwrap_or(NO_NOTE);
    for _ in 0..func.notes().len() {
        let Some(note) = func.notes().get(to_idx(head)) else { break };
        if let MNoteKind::CallClobbers { mask } = note.kind {
            return mask | (1 << 30);
        }
        head = note.next;
    }
    CALL_CLOBBERS
}

fn live_in<'a>(func: &MFunc<'_>, alloc: Alloc<'a>) -> ScratchVecGuard<'a, (u64, u64)> {
    let n_blocks = func.block_insts.len();
    BrandedAlloc::scope(alloc, |cx| {
        let mut gen_kill = LinearGuard::new(BrandedVec::from_elem_in(cx, (0u64, 0u64), n_blocks), |v| v.free(cx));
        let mut worklist = LinearGuard::new(BrandedVec::with_capacity_in(cx, n_blocks), |v| v.free(cx));
        let mut in_queue = LinearGuard::new(BrandedVec::from_elem_in(cx, false, n_blocks), |v| v.free(cx));
        let mut live = with alloc = alloc { vec_filled(n_blocks, (0u64, 0u64)) };
        for &block in func.block_order.as_slice() {
            let mut incoming = 0;
            let mut kill = 0;
            for i in func.block_inst_range(block).rev() {
                let Some(op) = func.ops.get(i) else { continue };
                let (mut uses, mut defs) = explicit_phys_masks(op, &func.copy_pairs);
                if matches!(op, MOp::Ret) {
                    uses |= CALLEE_SAVED | u64::from(func.ret_live_gprs) | (0xffu64 << 32);
                } else if matches!(op, MOp::Bl | MOp::Blr { .. }) {
                    uses |= CALL_ARGS | preg_mask(PReg::Sp);
                    defs |= call_clobbers(func, i);
                } else if matches!(op, MOp::BExt | MOp::Br { .. }) {
                    uses |= CALL_ARGS | CALLEE_SAVED;
                }
                incoming = uses | (incoming & !defs);
                kill |= defs;
            }
            let id = to_idx(block.0);
            if let Some(slot) = gen_kill.get_mut(id) {
                *slot = (incoming, kill);
                worklist.push(cx, block);
                set_at(&mut in_queue, id, true);
            }
        }
        // Pop in reverse layout order initially. Only live-in propagates across an edge.
        while let Some(block) = worklist.pop() {
            let id = to_idx(block.0);
            set_at(&mut in_queue, id, false);
            let out = func.block_succs(block).iter().fold(0, |mask, succ| {
                mask | live.as_slice().get(to_idx(succ.0)).map_or(u64::MAX, |&(ins, _)| ins)
            });
            let (incoming, kill): (u64, u64) = at(&gen_kill, id, (u64::MAX, 0));
            let ins = incoming | (out & !kill);
            let prev_in: u64 = at(live.as_slice(), id, (u64::MAX, 0)).0;
            set_at(live.as_mut_slice(), id, (ins, out));
            if ins != prev_in {
                for &pred in func.block_preds(block) {
                    if let Some(queued) = in_queue.get_mut(to_idx(pred.0)) {
                        if !*queued {
                            *queued = true;
                            worklist.push(cx, pred);
                        }
                    }
                }
            }
        }
        live
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Reg(MReg),
    Imm(u64),
}

#[derive(Clone, Copy)]
struct Move {
    inst: usize,
    dst: MReg,
    value: Value,
    wide: bool,
}

struct Edge {
    join: MBlock,
    moves: [Option<Move>; 4],
}

impl Edge {
    fn moves(&self) -> impl Iterator<Item = Move> + '_ {
        self.moves.iter().flatten().copied()
    }
}

fn edge(func: &MFunc<'_>, pred: MBlock, block: MBlock, max: usize) -> Option<Edge> {
    if block == pred
        || func.block_order.first() == Some(&block)
        || func.block_preds(block) != [pred]
    {
        return None;
    }
    let [join] = *func.block_succs(block) else { return None };
    if join == block {
        return None;
    }
    let range = func.block_inst_range(block);
    let mut moves = [None; 4];
    let mut count = 0;
    for i in range.clone() {
        if !movable(func, i) {
            return None;
        }
        let op = *func.ops.get(i)?;
        let (dst, value, wide) = if let MOp::Mov { dst, src, wide } = op {
            src.as_phys()?.gpr_or_zr_enc()?;
            (dst, Value::Reg(src), wide)
        } else if let MOp::MovImm { dst, imm, wide } = op {
            (dst, Value::Imm(if wide { imm } else { imm & 0xffff_ffff }), wide)
        } else if matches!(op, MOp::Nop) {
            continue;
        } else if matches!(op, MOp::B { target } if target == join && i + 1 == range.end) {
            break;
        } else {
            return None;
        };
        if !matches!(dst, MReg::P(PReg::Gpr(0..=30))) || count == max {
            return None;
        }
        *moves.get_mut(count)? = Some(Move { inst: i, dst, value, wide });
        count += 1;
    }
    (count != 0).then_some(Edge { join, moves })
}

struct Branch {
    block: MBlock,
    inst: usize,
    op: MOp,
    taken: MBlock,
    other: MBlock,
    has_b: bool,
}

fn branch(func: &MFunc<'_>, block: MBlock, next: Option<MBlock>) -> Option<Branch> {
    let range = func.block_inst_range(block);
    let mut inst = range.end.checked_sub(1)?;
    let (other, has_b) = if let MOp::B { target } = *func.ops.get(inst)? {
        if !movable(func, inst) {
            return None;
        }
        inst = inst.checked_sub(1)?;
        (target, true)
    } else {
        (next?, false)
    };
    if inst < range.start || !movable(func, inst) {
        return None;
    }
    let op = *func.ops.get(inst)?;
    if !op.is_conditional_branch()
        || op.is_unconditional_terminator()
        || func.ops.get(range.start..inst)?.iter().any(MOp::is_conditional_branch)
        || func.block_succs(block).len() != 2
    {
        return None;
    }
    let taken = op.branch_target()?;
    (taken != other).then_some(Branch { block, inst, op, taken, other, has_b })
}

enum Replacement {
    Hoist { edge: Edge, removed: MBlock, taken: MBlock, other: MBlock },
    Select { ops: [Option<MOp>; 3], join: MBlock, removed: [Option<MBlock>; 2] },
}

impl Replacement {
    fn removes(&self, block: MBlock) -> bool {
        match self {
            Self::Hoist { removed, .. } => *removed == block,
            Self::Select { removed, .. } => removed.contains(&Some(block)),
        }
    }
}

fn hoist(func: &MFunc<'_>, br: &Branch, live: &[(u64, u64)]) -> Option<Replacement> {
    let tested = if let MOp::Cbz { rt, .. } | MOp::Cbnz { rt, .. }
        | MOp::Tbz { rt, .. } | MOp::Tbnz { rt, .. } = br.op
    {
        reg_mask(rt)
    } else {
        0
    };
    for (removed, opposite) in [(br.taken, br.other), (br.other, br.taken)] {
        let Some(edge) = edge(func, br.block, removed, 4) else { continue };
        let blocked = tested | live.get(to_idx(opposite.0))?.0;
        if edge.moves().any(|mov| reg_mask(mov.dst) & blocked != 0) {
            continue;
        }
        let (taken, other) =
            if removed == br.taken { (edge.join, br.other) } else { (br.taken, edge.join) };
        return Some(Replacement::Hoist { edge, removed, taken, other });
    }
    None
}

fn select(dst: MReg, lhs: Value, rhs: Value, cond: MCond, wide: bool) -> Option<MOp> {
    let reg = |value| match value {
        Value::Reg(reg) => Some(reg),
        Value::Imm(0) => Some(MReg::XZR),
        Value::Imm(_) => None,
    };
    if let (Some(rn), Some(rm)) = (reg(lhs), reg(rhs)) {
        return Some(MOp::Csel { dst, rn, rm, cond, wide });
    }
    let (rn, imm, cond) = match (lhs, rhs) {
        (Value::Reg(rn), Value::Imm(imm)) => (rn, imm, cond),
        (Value::Imm(0), Value::Imm(imm)) => (MReg::XZR, imm, cond),
        (Value::Imm(imm), b) => (reg(b)?, imm, cond.invert()),
        (Value::Reg(_), Value::Reg(_)) => return None,
    };
    let rm = MReg::XZR;
    match imm {
        1 => Some(MOp::Csinc { dst, rn, rm, cond, wide }),
        u64::MAX => Some(MOp::Csinv { dst, rn, rm, cond, wide }),
        0xffff_ffff if !wide => Some(MOp::Csinv { dst, rn, rm, cond, wide }),
        _ => None,
    }
}

fn sequential_dependency(edge: &Edge) -> bool {
    let mut written = 0;
    let mut read = 0;
    for mov in edge.moves() {
        let dst = reg_mask(mov.dst);
        let src = match mov.value {
            Value::Reg(reg) => reg_mask(reg),
            Value::Imm(_) => 0,
        };
        if written & (dst | src) != 0 || read & dst != 0 {
            return true;
        }
        written |= dst;
        read |= src;
    }
    false
}

fn diamond(func: &MFunc<'_>, br: &Branch) -> Option<Replacement> {
    let MOp::BCond { mut cond, .. } = br.op else { return None };
    let start = func.block_inst_range(br.block).start;
    let last_flags = (start..br.inst).rev().find(|&i| {
        func.ops.get(i).is_some_and(MOp::writes_flags) || flags(func, i).contains(MInstFlags::CALL)
    })?;
    let bcond_vuse = *func.vflag_use.get(br.inst)?;
    if matches!(func.ops.get(last_flags)?, MOp::Bl | MOp::Blr { .. } | MOp::BExt | MOp::Br { .. })
        || flags(func, last_flags).contains(MInstFlags::CALL)
        || (bcond_vuse != NO_VFLAG && bcond_vuse != *func.vflag_def.get(last_flags)?)
    {
        return None;
    }
    let t = edge(func, br.block, br.taken, 3);
    let f = edge(func, br.block, br.other, 3);
    let (a, b, removed) = if t.as_ref().is_some_and(|edge| edge.join == br.other) {
        (t?, None, [Some(br.taken), None])
    } else if f.as_ref().is_some_and(|edge| edge.join == br.taken) {
        cond = cond.invert();
        (f?, None, [Some(br.other), None])
    } else {
        let (t, f) = (t?, f?);
        if t.join != f.join || t.moves().count() != f.moves().count() {
            return None;
        }
        (t, Some(f), [Some(br.taken), Some(br.other)])
    };
    if sequential_dependency(&a) || b.as_ref().is_some_and(sequential_dependency) {
        return None;
    }
    let mut ops = [None; 3];
    let mut written = 0;
    let mut read = 0;
    for (slot, mov) in ops.iter_mut().zip(a.moves()) {
        let other = if let Some(b) = &b {
            b.moves().find(|other| other.dst == mov.dst && other.wide == mov.wide)?.value
        } else {
            if !mov.wide {
                return None;
            }
            Value::Reg(mov.dst)
        };
        let op = select(mov.dst, mov.value, other, cond, mov.wide)?;
        let (uses, defs) = explicit_phys_masks(&op, &[]);
        if written & (uses | defs) != 0 || read & defs != 0 {
            return None;
        }
        written |= defs;
        read |= uses;
        *slot = Some(op);
    }
    Some(Replacement::Select { ops, join: a.join, removed })
}

fn rewrite<'a>(func: &mut MFunc<'a>, br: &Branch, replacement: &Replacement, alloc: Alloc<'a>) -> Option<()> {
    let mut out = MFunc::with_rebuild_capacity(func, false, 8, 0, alloc);
    for &align in func.block_align16.as_slice() {
        out.new_block(align);
    }
    out.copy_metadata_from(func);
    let next = func
        .block_order
        .iter()
        .skip_while(|&&block| block != br.block)
        .skip(1)
        .copied()
        .find(|&block| !replacement.removes(block));
    for &block in func.block_order.as_slice() {
        if replacement.removes(block) {
            continue;
        }
        out.begin_block(block);
        let range = func.block_inst_range(block);
        if block == br.block {
            for i in range.start..br.inst {
                out.copy_inst_from(func, i)?;
            }
            let use_flag = func.vflag_use.get(br.inst).copied().unwrap_or(NO_VFLAG);
            match replacement {
                Replacement::Hoist { edge, taken, other, .. } => {
                    for mov in edge.moves() {
                        out.copy_inst_from(func, mov.inst)?;
                    }
                    if taken != other {
                        let inst = out.try_push_inst(retarget(br.op, *taken), flags(func, br.inst))?;
                        out.set_vflag_use(inst, use_flag);
                    }
                    if Some(*other) != next || (taken != other && br.has_b) {
                        out.try_push_inst(MOp::B { target: *other }, MInstFlags::TERMINATOR)?;
                    }
                }
                Replacement::Select { ops, join, .. } => {
                    for &op in ops.iter().flatten() {
                        let inst = out.try_push_inst(op, MInstFlags::NONE)?;
                        out.set_vflag_use(inst, use_flag);
                    }
                    if Some(*join) != next {
                        out.try_push_inst(MOp::B { target: *join }, MInstFlags::TERMINATOR)?;
                    }
                }
            }
        } else {
            for i in range {
                out.copy_inst_from(func, i)?;
            }
        }
        out.end_block(block);
    }
    out.rebuild_cfg(alloc);
    *func = out;
    Some(())
}

// Layout rewrites and shrink wrapping also need to guard implicit register
// effects of system instructions, including SP and LR in PACIASP.
pub(super) const fn raw_cfg_or_layout_dependent(word: u32) -> bool {
    (word >> 24) == 0xd5 || raw_control_or_pc_relative(word)
}

// The branch/exception/system encoding group includes D5 system words such
// as DMB and CLREX. Local passes can pin these at the instruction itself.
pub(super) const fn raw_control_or_pc_relative(word: u32) -> bool {
    ((word & 0x1c00_0000) == 0x1400_0000 && (word >> 24) != 0xd5)
        || (word & 0x1f00_0000) == 0x1000_0000
        || (word & 0x3b00_0000) == 0x1800_0000
}

pub fn optimize_edge_csel_post_ra<'a>(func: &mut MFunc<'a>, alloc: Alloc<'a>) -> EdgeCselStats {
    let mut stats = EdgeCselStats::default();
    if func.is_ssa
        || func.ops.is_empty()
        || func.block_order.len() < 2
        || func.notes().iter().any(|note| {
            matches!(note.kind, MNoteKind::JumpTableAnchor { .. } | MNoteKind::Unwind { .. })
        })
        || func.ops.iter().enumerate().any(|(i, op)| {
            if let MOp::RawWord { word, .. } = *op {
                raw_cfg_or_layout_dependent(word) || flags(func, i).contains(MInstFlags::CALL)
            } else {
                matches!(op, MOp::Br { .. }) && !flags(func, i).contains(MInstFlags::CALL)
            }
        })
    {
        return stats;
    }
    func.rebuild_cfg(alloc);
    // Rewrites only contract single-predecessor move blocks. Paths between
    // surviving blocks retain their dominance relationships and block IDs.
    let mut dominators = None;
    let Some(&entry) = func.block_order.first() else { return stats };
    let mut is_backedge = |func: &MFunc<'_>, block: MBlock, join: MBlock| {
        if join == entry || join == block {
            return true;
        }
        // A reachable header needs an entry path besides the two diamond arms.
        if func.block_preds(join).len() <= 2 {
            return false;
        }
        let cfg = dominators.get_or_insert_with(|| {
            CfgAnalysis::build_from_edges(
                func.block_insts.len(),
                entry.0,
                |b, emit| {
                    for succ in func.block_succs(MBlock(b)) {
                        emit(succ.0);
                    }
                },
                alloc,
            )
        });
        cfg.dominates(join.0, block.0)
    };
    for _ in 0..16 {
        let live = live_in(func, alloc);
        let mut find = |phase_a| {
            func.block_order.iter().enumerate().find_map(|(i, &block)| {
                let br = branch(func, block, func.block_order.get(i + 1).copied())?;
                let replacement =
                    if phase_a { hoist(func, &br, live.as_slice()) } else { diamond(func, &br) }?;
                if let Replacement::Select { join, .. } = &replacement {
                    // A select feeding the loop header makes the next iteration
                    // wait on this comparison.
                    if is_backedge(func, block, *join) {
                        return None;
                    }
                }
                Some((br, replacement))
            })
        };
        let Some((br, replacement)) = find(false).or_else(|| find(true)) else { break };
        if rewrite(func, &br, &replacement, alloc).is_none() {
            break;
        }
        match &replacement {
            Replacement::Hoist { edge, .. } => {
                stats.moves_hoisted += u32::try_from(edge.moves().count()).unwrap_or(0);
                stats.trampolines_eliminated += 1;
            }
            Replacement::Select { ops, removed, .. } => {
                stats.csels_emitted += u32::try_from(ops.iter().flatten().count()).unwrap_or(0);
                stats.trampolines_eliminated +=
                    u32::try_from(removed.iter().flatten().count()).unwrap_or(0);
            }
        }
    }
    stats
}

/// Returns `(phys_uses_mask, phys_defs_mask)` for the explicit physical operands of `op`
/// (including `RawWord` bitmasks, excluding implicit call/ret conventions). SP occupies bit 31 here.
pub(super) fn explicit_phys_masks(op: &MOp, copy_pairs: &[(MReg, MReg)]) -> (u64, u64) {
    if let MOp::RawWord { defs_gpr, uses_gpr, defs_fp, uses_fp, .. } = *op {
        let uses = u64::from(uses_gpr) | (u64::from(uses_fp) << 32);
        let defs = u64::from(defs_gpr) | (u64::from(defs_fp) << 32);
        return (uses, defs);
    }
    let mut uses: u64 = 0;
    let mut defs: u64 = 0;
    visit_op_uses(op, copy_pairs, |r| {
        if let MReg::P(p) = r {
            uses |= preg_mask(p);
        }
    });
    visit_op_defs(op, copy_pairs, |r| {
        if let MReg::P(p) = r {
            defs |= preg_mask(p);
        }
    });
    (uses, defs)
}

#[cfg(all(test, target_arch = "aarch64", target_os = "macos"))]
pub(super) fn test_executable<'a>(
    func: &MFunc<'a>,
    alloc: Alloc<'a>,
) -> blaze_launch_rt::exec::Executable {
    use super::mfunc::{mencode_preverified, mverify};
    use blaze_launch_rt::exec::Executable;

    assert_eq!(mverify(func), Ok(()));
    let encoded = crate::test_support::must_ok_msg(mencode_preverified(func, alloc), "encode verified fixture");
    crate::test_support::must_ok_msg(Executable::written(encoded.words.len() * 4, 0, |code, _| {
        for (out, word) in code.chunks_exact_mut(4).zip(encoded.words.as_slice()) {
            out.copy_from_slice(&word.to_le_bytes());
        }
    }), "map fixture executable")
}

#[cfg(test)]
mod tests {
    use crate::test_support::{must_ok_msg, must_some_msg};
    use blaze_own::Alloc;
    use blaze_sim::{Broke, Config, Tape};
    use blaze_tier::Os;

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    use super::test_executable;
    use super::{EdgeCselStats, optimize_edge_csel_post_ra};
    use crate::opt::mfunc::{
        DEFAULT_RET_LIVE_GPRS, MCond, MFunc, MFuncOpts, MInstFlags, MOp, MReg, NO_VFLAG, PReg,
        mverify,
    };

    const X0: MReg = MReg::p(PReg::X0);
    const X1: MReg = MReg::p(PReg::X1);
    const X2: MReg = MReg::p(PReg::X2);
    const X3: MReg = MReg::p(PReg::X3);
    const X9: MReg = MReg::p(PReg::X9);
    const TERM: MInstFlags = MInstFlags::TERMINATOR;
    const VFLAG: u32 = 7;

    fn new_func(alloc: Alloc<'static>) -> MFunc<'static> {
        MFunc::new(MFuncOpts {
            os: Os::MacOs,
            is_ssa: false,
            ret_live_gprs: DEFAULT_RET_LIVE_GPRS,
            alloc,
        })
    }

    fn mov(dst: MReg, src: MReg) -> MOp {
        MOp::Mov { dst, src, wide: true }
    }

    fn imm(dst: MReg, imm: u64) -> MOp {
        MOp::MovImm { dst, imm, wide: true }
    }

    fn trampoline(
        alloc: Alloc<'static>,
        dst: MReg,
        tested: MReg,
        separate_exit: bool,
    ) -> MFunc<'static> {
        let mut func = new_func(alloc);
        let entry = func.new_block(false);
        let edge = func.new_block(false);
        let other = func.new_block(false);
        let join = if separate_exit { func.new_block(false) } else { other };
        func.begin_block(entry);
        func.push_inst(MOp::Cbz { rt: tested, target: edge, wide: true }, TERM);
        func.push_inst(MOp::B { target: other }, TERM);
        func.end_block(entry);
        func.begin_block(edge);
        func.push_inst(mov(dst, X1), MInstFlags::NONE);
        func.push_inst(MOp::B { target: join }, TERM);
        func.end_block(edge);
        func.begin_block(other);
        func.push_inst(MOp::Ret, TERM);
        func.end_block(other);
        if separate_exit {
            func.begin_block(join);
            func.push_inst(mov(X0, dst), MInstFlags::NONE);
            func.push_inst(MOp::Ret, TERM);
            func.end_block(join);
        }
        func.rebuild_cfg(alloc);
        func
    }

    fn diamond_fixture(
        alloc: Alloc<'static>,
        taken: &[MOp],
        other: &[MOp],
        compare: bool,
        vuse: u32,
    ) -> MFunc<'static> {
        let mut func = new_func(alloc);
        let entry = func.new_block(false);
        let true_edge = func.new_block(false);
        let false_edge = if other.is_empty() { None } else { Some(func.new_block(false)) };
        let join = func.new_block(false);
        func.begin_block(entry);
        if compare {
            let cmp = func.push_inst(
                MOp::CmpImm { rn: X0, imm12: 0, shift12: false, wide: true },
                MInstFlags::NONE,
            );
            func.set_vflag_def(cmp, VFLAG);
        }
        let branch = func.push_inst(MOp::BCond { cond: MCond::Eq, target: true_edge }, TERM);
        func.set_vflag_use(branch, vuse);
        func.push_inst(MOp::B { target: false_edge.unwrap_or(join) }, TERM);
        func.end_block(entry);
        for (block, moves) in [(Some(true_edge), taken), (false_edge, other)] {
            if let Some(block) = block {
                func.begin_block(block);
                for &op in moves {
                    func.push_inst(op, MInstFlags::NONE);
                }
                func.push_inst(MOp::B { target: join }, TERM);
                func.end_block(block);
            }
        }
        func.begin_block(join);
        func.push_inst(MOp::Ret, TERM);
        func.end_block(join);
        func.rebuild_cfg(alloc);
        func
    }

    #[test]
    fn live_in_propagates_around_backedge_and_through_entry_chain() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut func = new_func(alloc);
        let entry = func.new_block(false);
        let setup = func.new_block(false);
        let header = func.new_block(false);
        let latch = func.new_block(false);
        func.begin_block(entry);
        func.push_inst(MOp::B { target: setup }, TERM);
        func.end_block(entry);
        func.begin_block(setup);
        func.push_inst(mov(X9, X1), MInstFlags::NONE);
        func.push_inst(MOp::B { target: header }, TERM);
        func.end_block(setup);
        func.begin_block(header);
        func.push_inst(mov(X0, X9), MInstFlags::NONE);
        func.push_inst(MOp::B { target: latch }, TERM);
        func.end_block(header);
        func.begin_block(latch);
        func.push_inst(mov(X3, X2), MInstFlags::NONE);
        func.push_inst(MOp::B { target: header }, TERM);
        func.end_block(latch);
        func.rebuild_cfg(alloc);

        let live = super::live_in(&func, alloc);
        let before_setup: u64 = (1 << 1) | (1 << 2);
        let in_loop: u64 = (1 << 2) | (1 << 9);
        assert_eq!(live.as_slice(), &[
            (before_setup, before_setup),
            (before_setup, in_loop),
            (in_loop, in_loop),
            (in_loop, in_loop),
        ]);
    }

    #[test]
    fn edge_hoist_eliminates_dead_move_trampoline() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut func = trampoline(alloc, X9, X0, false);
        assert_eq!(mverify(&func), Ok(()));
        let blocks = func.block_order.len();
        let stats = optimize_edge_csel_post_ra(&mut func, alloc);
        assert!(stats.moves_hoisted > 0 && stats.trampolines_eliminated > 0);
        assert!(func.block_order.len() < blocks);
        assert_eq!(&*func.ops, &[mov(X9, X1), MOp::Ret]);
        assert_eq!(mverify(&func), Ok(()));
    }

    #[test]
    fn edge_hoist_refuses_live_opposite_or_tested_reg() {
        let alloc = blaze_own::testing::heap().alloc();
        for (dst, tested) in [(X0, X9), (X9, X9)] {
            let mut func = trampoline(alloc, dst, tested, false);
            assert_eq!(mverify(&func), Ok(()));
            assert_eq!(optimize_edge_csel_post_ra(&mut func, alloc), EdgeCselStats::default());
        }
    }

    #[test]
    fn edge_csel_lowers_csel_csinc_csinv_and_eliminates_trampolines() {
        let alloc = blaze_own::testing::heap().alloc();
        let taken = [mov(X0, X1), imm(X2, 0), imm(X3, 0)];
        let other = [mov(X0, X9), imm(X2, 1), imm(X3, u64::MAX)];
        for (taken, other, vuse) in
            [(&taken[..], &other[..], VFLAG), (&[mov(X0, X1)][..], &[][..], NO_VFLAG)]
        {
            let mut func = diamond_fixture(alloc, taken, other, true, vuse);
            assert_eq!(mverify(&func), Ok(()));
            let stats = optimize_edge_csel_post_ra(&mut func, alloc);
            assert_eq!(
                must_ok_msg(usize::try_from(stats.csels_emitted), "fixture select count"),
                taken.len()
            );
            assert!(stats.trampolines_eliminated > 0);
            let fallback = if other.is_empty() { X0 } else { X9 };
            assert_eq!(
                func.ops.get(1),
                Some(&MOp::Csel { dst: X0, rn: X1, rm: fallback, cond: MCond::Eq, wide: true })
            );
            if !other.is_empty() {
                assert!(matches!(func.ops.get(2), Some(MOp::Csinc { dst: X2, .. })));
                assert!(matches!(func.ops.get(3), Some(MOp::Csinv { dst: X3, .. })));
            }
            assert!(func.vflag_use.iter().skip(1).take(taken.len()).all(|&id| id == vuse));
            assert_eq!(mverify(&func), Ok(()));
        }
    }

    #[test]
    fn edge_csel_guards_loop_carried_moves_independent_of_layout() {
        let alloc = blaze_own::testing::heap().alloc();
        for backedge in [true, false] {
            let mut func = new_func(alloc);
            let entry = func.new_block(false);
            let join = func.new_block(false);
            let branch = func.new_block(false);
            let edge = func.new_block(false);
            let exit = func.new_block(false);
            func.begin_block(entry);
            if !backedge {
                func.push_inst(MOp::Cbz { rt: X3, target: branch, wide: true }, TERM);
            }
            func.push_inst(MOp::B { target: join }, TERM);
            func.end_block(entry);
            // Lay out the join before the branch even in the acyclic case.
            func.begin_block(join);
            if backedge {
                func.push_inst(MOp::Cbz { rt: X0, target: branch, wide: true }, TERM);
            } else {
                func.push_inst(mov(X1, X0), MInstFlags::NONE);
            }
            func.push_inst(MOp::B { target: exit }, TERM);
            func.end_block(join);
            func.begin_block(branch);
            let cmp = func.push_inst(
                MOp::CmpImm { rn: X1, imm12: 0, shift12: false, wide: true },
                MInstFlags::NONE,
            );
            func.set_vflag_def(cmp, VFLAG);
            let br = func.push_inst(MOp::BCond { cond: MCond::Eq, target: edge }, TERM);
            func.set_vflag_use(br, VFLAG);
            func.push_inst(MOp::B { target: join }, TERM);
            func.end_block(branch);
            func.begin_block(edge);
            func.push_inst(mov(X0, X2), MInstFlags::NONE);
            func.push_inst(MOp::B { target: join }, TERM);
            func.end_block(edge);
            func.begin_block(exit);
            func.push_inst(MOp::Ret, TERM);
            func.end_block(exit);
            func.rebuild_cfg(alloc);
            assert_eq!(func.block_preds(join).len(), 3);
            assert_eq!(mverify(&func), Ok(()));
            let stats = optimize_edge_csel_post_ra(&mut func, alloc);
            assert_eq!(stats.csels_emitted, u32::from(!backedge));
            assert_eq!(func.block_order.contains(&edge), backedge);
            assert_eq!(mverify(&func), Ok(()));
        }
    }

    #[test]
    fn edge_csel_refuses_aliasing_and_missing_live_flags() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut alias = diamond_fixture(
            alloc,
            &[mov(X0, X1), mov(X1, X2)],
            &[mov(X1, X0), mov(X0, X3)],
            true,
            VFLAG,
        );
        let mut no_flags = diamond_fixture(alloc, &[mov(X0, X1)], &[mov(X0, X2)], false, NO_VFLAG);
        assert_eq!(mverify(&alias), Ok(()));
        assert_eq!(optimize_edge_csel_post_ra(&mut alias, alloc), EdgeCselStats::default());
        assert_eq!(mverify(&no_flags), Ok(()));
        assert_eq!(optimize_edge_csel_post_ra(&mut no_flags, alloc).csels_emitted, 0);
        assert_eq!(mverify(&no_flags), Ok(()));
    }

    #[test]
    fn edge_csel_preserves_upper_bits_on_the_unmodified_path() {
        let alloc = blaze_own::testing::heap().alloc();
        let zero = MOp::MovImm { dst: X0, imm: 1 << 32, wide: false };
        let one = MOp::MovImm { dst: X0, imm: (1 << 32) + 1, wide: false };
        let mut one_sided = diamond_fixture(alloc, &[zero], &[], true, VFLAG);
        assert_eq!(optimize_edge_csel_post_ra(&mut one_sided, alloc), EdgeCselStats::default());
        assert_eq!(mverify(&one_sided), Ok(()));

        let mut two_sided = diamond_fixture(alloc, &[zero], &[one], true, VFLAG);
        assert_eq!(optimize_edge_csel_post_ra(&mut two_sided, alloc).csels_emitted, 1);
        assert_eq!(
            two_sided.ops.get(1),
            Some(&MOp::Csinc {
                dst: X0,
                rn: MReg::XZR,
                rm: MReg::XZR,
                cond: MCond::Eq,
                wide: false,
            })
        );
        assert_eq!(mverify(&two_sided), Ok(()));
    }

    // The portable oracle executes just the instruction forms generated below.
    fn run_fixture(func: &MFunc<'_>, args: [u64; 4]) -> u64 {
        let mut reg = [0; 32];
        reg[..4].copy_from_slice(&args);
        let mut zero = false;
        let mut block = func.block_order[0];
        let slot = |r: MReg| match r {
            MReg::P(PReg::Gpr(n)) => usize::from(n),
            MReg::P(PReg::Xzr) => 31,
            MReg::V(_) | MReg::P(PReg::Sp | PReg::V(_) | PReg::Nzcv) => {
                panic!("unexpected register {r:?}")
            }
        };
        for _ in func.block_order.as_slice() {
            let mut target = None;
            for i in func.block_inst_range(block) {
                match func.ops[i] {
                    MOp::CmpImm { rn, imm12: 0, wide: true, shift12: false } => {
                        zero = reg[slot(rn)] == 0
                    }
                    MOp::Mov { dst, src, wide: true } => reg[slot(dst)] = reg[slot(src)],
                    MOp::MovImm { dst, imm, wide: true } => reg[slot(dst)] = imm,
                    MOp::Csel { dst, rn, rm, cond: MCond::Eq, wide: true } => {
                        reg[slot(dst)] = reg[slot(if zero { rn } else { rm })]
                    }
                    MOp::Csinc { dst, rn, rm, cond: MCond::Eq, wide: true } => {
                        reg[slot(dst)] =
                            if zero { reg[slot(rn)] } else { reg[slot(rm)].wrapping_add(1) }
                    }
                    MOp::Csinv { dst, rn, rm, cond: MCond::Eq, wide: true } => {
                        reg[slot(dst)] = if zero { reg[slot(rn)] } else { !reg[slot(rm)] }
                    }
                    MOp::BCond { cond: MCond::Eq, target: next } if zero => target = Some(next),
                    MOp::Cbz { rt, target: next, wide: true } if reg[slot(rt)] == 0 => {
                        target = Some(next)
                    }
                    MOp::BCond { cond: MCond::Eq, .. } | MOp::Cbz { wide: true, .. } => {}
                    MOp::B { target: next } => target = Some(next),
                    MOp::Ret => return reg[0],
                    op @ (MOp::Mov { .. }
                        | MOp::MovImm { .. }
                        | MOp::MovSp { .. }
                        | MOp::AddImm { .. }
                        | MOp::SubImm { .. }
                        | MOp::AddReg { .. }
                        | MOp::SubReg { .. }
                        | MOp::AddExt { .. }
                        | MOp::SubExt { .. }
                        | MOp::LogicalImm { .. }
                        | MOp::LogicalReg { .. }
                        | MOp::Mvn { .. }
                        | MOp::ShiftVar { .. }
                        | MOp::Ubfm { .. }
                        | MOp::Sbfm { .. }
                        | MOp::Bfxil { .. }
                        | MOp::Extr { .. }
                        | MOp::Rbit { .. }
                        | MOp::Clz { .. }
                        | MOp::Rev { .. }
                        | MOp::Mul { .. }
                        | MOp::Madd { .. }
                        | MOp::Msub { .. }
                        | MOp::Umulh { .. }
                        | MOp::Smulh { .. }
                        | MOp::CarryAddSub { .. }
                        | MOp::Udiv { .. }
                        | MOp::Sdiv { .. }
                        | MOp::Umin { .. }
                        | MOp::Umax { .. }
                        | MOp::Smin { .. }
                        | MOp::Smax { .. }
                        | MOp::CmpImm { .. }
                        | MOp::CmpReg { .. }
                        | MOp::TstImm { .. }
                        | MOp::TstReg { .. }
                        | MOp::CcmpImm { .. }
                        | MOp::CcmpReg { .. }
                        | MOp::Csel { .. }
                        | MOp::Csinc { .. }
                        | MOp::Csinv { .. }
                        | MOp::Csneg { .. }
                        | MOp::Ldr { .. }
                        | MOp::Str { .. }
                        | MOp::Ldp { .. }
                        | MOp::Stp { .. }
                        | MOp::FpAlu { .. }
                        | MOp::FpCmp { .. }
                        | MOp::Fcsel { .. }
                        | MOp::VecAlu { .. }
                        | MOp::Adrp { .. }
                        | MOp::AddLo12 { .. }
                        | MOp::AdrTable { .. }
                        | MOp::Bl
                        | MOp::BExt
                        | MOp::Blr { .. }
                        | MOp::Br { .. }
                        | MOp::BCond { .. }
                        | MOp::Cbz { .. }
                        | MOp::Cbnz { .. }
                        | MOp::Tbz { .. }
                        | MOp::Tbnz { .. }
                        | MOp::Brk { .. }
                        | MOp::Prfm { .. }
                        | MOp::Crc32 { .. }
                        | MOp::Sha256H { .. }
                        | MOp::Sha256H2 { .. }
                        | MOp::Sha256Su0 { .. }
                        | MOp::Sha256Su1 { .. }
                        | MOp::Ldar { .. }
                        | MOp::Stlr { .. }
                        | MOp::LseRmw { .. }
                        | MOp::LseCas { .. }
                        | MOp::Ldxr { .. }
                        | MOp::Stxr { .. }
                        | MOp::Udf
                        | MOp::Nop
                        | MOp::ParallelCopy { .. }
                        | MOp::RawWord { .. }) => panic!("unexpected fixture instruction {op:?}"),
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

    #[test]
    fn edge_csel_blaze_sim_differential_and_native_parity() {
        let alloc = blaze_own::testing::heap().alloc();
        blaze_sim::check(Config::cases(64), |tape: &Tape| -> Result<(), Broke> {
            let is_diamond = !tape.coin("use branch trampoline");
            let select_form = tape.below(4, "select form");
            let args = [
                tape.below(2, "branch input"),
                tape.next_u64("x1"),
                tape.next_u64("x2"),
                tape.next_u64("x3"),
            ];
            let build = || {
                if is_diamond {
                    let src = if args[3] & 1 == 0 { X2 } else { X3 };
                    match select_form {
                        0 => diamond_fixture(alloc, &[mov(X0, X1)], &[mov(X0, src)], true, VFLAG),
                        1 => diamond_fixture(alloc, &[imm(X0, 0)], &[imm(X0, 1)], true, VFLAG),
                        2 => {
                            diamond_fixture(alloc, &[imm(X0, 0)], &[imm(X0, u64::MAX)], true, VFLAG)
                        }
                        _ => diamond_fixture(alloc, &[mov(X0, X1)], &[], true, NO_VFLAG),
                    }
                } else {
                    trampoline(alloc, X9, X0, true)
                }
            };
            let original = build();
            let mut optimized = build();
            assert_eq!(mverify(&original), Ok(()));
            assert!(optimize_edge_csel_post_ra(&mut optimized, alloc).trampolines_eliminated > 0);
            assert_eq!(mverify(&optimized), Ok(()));
            let expected = run_fixture(&original, args);
            assert_eq!(run_fixture(&optimized, args), expected);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            for func in [&original, &optimized] {
                let exec = test_executable(func, alloc);
                // SAFETY: The fixture is a verified AAPCS64 leaf using only caller-saved GPRs.
                let call: extern "C" fn(u64, u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
                let [x0, x1, x2, x3] = args;
                assert_eq!(call(x0, x1, x2, x3), expected);
            }
            Ok(())
        });
    }

    #[test]
    fn edge_hoist_preserves_internal_fast_call_and_tailcall_args() {
        let alloc = blaze_own::testing::heap().alloc();
        for (call_op, call_flags, is_tail) in [
            (MOp::Bl, MInstFlags::CALL, false),
            (MOp::BExt, MInstFlags::TERMINATOR, true),
        ] {
            let mut func = new_func(alloc);
            let entry = func.new_block(false);
            let taken = func.new_block(false);
            let call_blk = func.new_block(false);
            let join = func.new_block(false);
            let exit = func.new_block(false);
            func.begin_block(entry);
            func.push_inst(MOp::Cbnz { rt: X0, target: taken, wide: true }, TERM);
            func.push_inst(MOp::B { target: call_blk }, TERM);
            func.end_block(entry);
            func.begin_block(taken);
            func.push_inst(mov(X9, X1), MInstFlags::NONE);
            func.push_inst(MOp::B { target: join }, TERM);
            func.end_block(taken);
            func.begin_block(call_blk);
            func.push_inst(call_op, call_flags);
            if !is_tail {
                func.push_inst(MOp::B { target: exit }, TERM);
            }
            func.end_block(call_blk);
            func.begin_block(join);
            func.push_inst(
                MOp::AddImm {
                    dst: X0,
                    rn: X9,
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::B { target: exit }, TERM);
            func.end_block(join);
            func.begin_block(exit);
            func.push_inst(MOp::Ret, TERM);
            func.end_block(exit);
            func.rebuild_cfg(alloc);
            assert_eq!(mverify(&func), Ok(()));
            // X9 is an InternalFast argument register read implicitly by Bl/BExt on call_blk;
            // hoisting `mov x9, x1` above `cbnz` would clobber the ninth call argument.
            assert_eq!(optimize_edge_csel_post_ra(&mut func, alloc), EdgeCselStats::default());
            assert_eq!(mverify(&func), Ok(()));
        }
    }

    #[test]
    fn edge_csel_rewrite_pre_sizes_mfunc_without_bump_doubling() {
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
            16,
            4,
            0,
        );
        let entry = func.new_block(false);
        let taken = func.new_block(false);
        let other = func.new_block(false);
        let join = func.new_block(false);
        func.begin_block(entry);
        func.push_inst(MOp::Cbz { rt: X0, target: taken, wide: true }, TERM);
        func.push_inst(MOp::B { target: other }, TERM);
        func.end_block(entry);
        func.begin_block(taken);
        func.push_inst(MOp::Mov { dst: X9, src: X1, wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::B { target: join }, TERM);
        func.end_block(taken);
        func.begin_block(other);
        func.push_inst(MOp::Ret, TERM);
        func.end_block(other);
        func.begin_block(join);
        func.push_inst(MOp::Mov { dst: X0, src: X9, wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::Ret, TERM);
        func.end_block(join);

        let before = arena.used();
        let stats = optimize_edge_csel_post_ra(&mut func, alloc);
        let delta = arena.used().saturating_sub(before);
        assert_eq!(stats.trampolines_eliminated, 1);
        assert_eq!(mverify(&func), Ok(()));
        assert!(delta < 8192, "pre-sized edge_csel rewrite must stay compact on bump arena (used {delta} B)");
    }
}
