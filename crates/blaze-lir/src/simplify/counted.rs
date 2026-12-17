//! Loop budgets, natural-loop membership and edge decoding for counted-loop passes.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::{
    at,
    dce::{br_arm_target, filled, owners},
    decode::{IntMode::Narrow, const_i64},
    set_at, to_idx,
};
use crate::{Block, Op, View, cfg::CfgAnalysis};

/// Locate both words of the else-edge header after the then arguments.
pub(super) fn else_edge_at(view: &View<'_>, branch: usize, then_count: usize) -> Option<usize> {
    let start = branch.checked_add(3)?.checked_add(then_count)?;
    view.extra.get(start..start.checked_add(2)?)?;
    Some(start)
}

/// Validate the full edge payload before allocating from its encoded arity.
pub(super) fn edge_args_in<A: Allocator>(
    view: &View<'_>,
    start: usize,
    count: usize,
    alloc: A,
) -> Option<Vec<u32, A>> {
    let args = view.extra.get(start..start.checked_add(count)?)?;
    let mut result = Vec::with_capacity_in(args.len(), alloc);
    result.extend_from_slice(args);
    Some(result)
}

/// Bound CFG, instruction and variable-length operand scans before building
/// analyses for bounds-check hoisting, fusion or interchange.
pub(super) fn within_nest_budget(view: &View<'_>) -> bool {
    (3..=128).contains(&view.blocks())
        && view.len() <= 2048
        && view.extra.len() <= 8192
        // Resume replaces entry arguments. Dominating assumptions and
        // loop-invariant bounds are only valid within a single poll.
        && !view.ops.contains(&Op::Suspend.to_byte())
}

/// A rotated loop executes once before testing its bound. Only a positive
/// constant proves entry from zero without a guard. Decode signed bounds at
/// the IV width so that an i32 sign bit survives widening.
pub(super) fn positive_const_bound(view: &View<'_>, bound: u32, is_signed: bool) -> bool {
    if is_signed {
        const_i64(view, to_idx(bound)).is_some_and(|c| c > 0)
    } else {
        Narrow.const_u64(view, to_idx(bound)).is_some_and(|c| c > 0)
    }
}

pub(super) struct CfgInfo<A: Allocator> {
    pub(super) inst_block: Vec<u32, A>,
    pub(super) graph: CfgAnalysis<A>,
}

impl<A: Allocator + Copy> CfgInfo<A> {
    pub(super) fn build(view: &View<'_>, alloc: A) -> Self {
        Self { inst_block: owners(view, &alloc), graph: CfgAnalysis::build(view, alloc) }
    }

    #[inline]
    pub(super) fn dominates(&self, a: u32, b: u32) -> bool {
        self.graph.dominates(a, b)
    }

    /// Retain every reachable latch in RPO, even when there is no unique preheader.
    /// Both passes use these edges to exclude unsafe rewrites of unrecognized loops.
    pub(super) fn loop_entries(&self, header: u32, latches: &mut Vec<u32, A>) -> Option<u32> {
        latches.clear();
        let mut outside = None;
        let mut unique = true;
        for &pred in self.graph.preds(header) {
            if self.dominates(header, pred) {
                latches.push(pred);
            } else {
                unique = outside.is_none();
                outside = Some(pred);
            }
        }
        if unique { outside } else { None }
    }

    /// Use the member list itself as a work queue. Never walk past the header.
    pub(super) fn loop_members(
        &self,
        header: u32,
        latches: &[u32],
        alloc: A,
    ) -> Option<(Vec<bool, A>, Vec<u32, A>)> {
        let mut inside = filled(self.graph.blocks, false, &alloc);
        let mut members = Vec::new_in(alloc);
        set_at(&mut inside, to_idx(header), true);
        members.push(header);
        for &latch in latches {
            if !at(&inside, to_idx(latch)) {
                set_at(&mut inside, to_idx(latch), true);
                members.push(latch);
            }
        }
        for i in 1..self.graph.blocks {
            if i == members.len() {
                break;
            }
            for &pred in self.graph.preds(at(&members, i)) {
                if !self.dominates(header, pred) {
                    return None;
                }
                if !at(&inside, to_idx(pred)) {
                    set_at(&mut inside, to_idx(pred), true);
                    members.push(pred);
                }
            }
        }
        Some((inside, members))
    }
}

struct BrInfo<A: Allocator> {
    cond: u32,
    t_blk: u32,
    t_args: Vec<u32, A>,
    e_blk: u32,
    e_args: Vec<u32, A>,
}

fn read_br<A: Allocator + Copy>(view: &View<'_>, term: usize, alloc: A) -> Option<BrInfo<A>> {
    if view.op(term) != Op::Br {
        return None;
    }
    let pos = to_idx(at(view.data, term));
    let cond = at(view.extra, pos);
    let (t_blk, t_start, t_len) = br_arm_target(view, term, true, to_idx);
    let (e_blk, e_start, e_len) = br_arm_target(view, term, false, to_idx);
    let t_args = Vec::from_slice_in(view.extra.get(t_start..t_start + t_len)?, alloc);
    let e_args = Vec::from_slice_in(view.extra.get(e_start..e_start + e_len)?, alloc);
    Some(BrInfo { cond, t_blk, t_args, e_blk, e_args })
}

fn read_jump<A: Allocator + Copy>(view: &View<'_>, term: usize, alloc: A) -> Option<(u32, Vec<u32, A>)> {
    if view.op(term) != Op::Jump {
        return None;
    }
    let pos = to_idx(at(view.data, term));
    let target = at(view.extra, pos);
    let argc = to_idx(at(view.extra, pos + 1));
    let args = Vec::from_slice_in(view.extra.get(pos + 2..pos + 2 + argc)?, alloc);
    Some((target, args))
}

/// The arguments entering the header and, for a conditional edge, the condition,
/// polarity of entry, and opposite target with its arguments.
pub(super) fn read_header_edge<A: Allocator + Copy>(
    view: &View<'_>,
    from: u32,
    header: u32,
    expected_argc: usize,
    alloc: A,
) -> Option<(Vec<u32, A>, Option<(u32, bool, u32, Vec<u32, A>)>)> {
    let term = view.terminator(Block(from));
    if let Some((target, args)) = read_jump(view, term, alloc) {
        if target == header && args.len() == expected_argc {
            return Some((args, None));
        }
        return None;
    }
    let br = read_br(view, term, alloc)?;
    if br.t_blk == header && br.e_blk != header && br.t_args.len() == expected_argc {
        Some((br.t_args, Some((br.cond, true, br.e_blk, br.e_args))))
    } else if br.e_blk == header && br.t_blk != header && br.e_args.len() == expected_argc {
        Some((br.e_args, Some((br.cond, false, br.t_blk, br.t_args))))
    } else {
        None
    }
}

/// A pre-tested loop can have a conditional latch if its other arm stays in the loop.
pub(super) fn read_pretested_back_edge_to_header<A: Allocator + Copy>(
    view: &View<'_>,
    latch: u32,
    header: u32,
    expected_argc: usize,
    in_loop: &[bool],
    alloc: A,
) -> Option<Vec<u32, A>> {
    if latch == header {
        return None;
    }
    let (args, other) = read_header_edge(view, latch, header, expected_argc, alloc)?;
    if let Some((_, _, target, _)) = other {
        if !at(in_loop, to_idx(target)) {
            return None;
        }
    }
    Some(args)
}

pub(super) struct LoopExit<A: Allocator> {
    pub(super) cond: u32,
    pub(super) stay_is_then: bool,
    pub(super) stay: u32,
    pub(super) stay_args: Vec<u32, A>,
    pub(super) exit: u32,
    pub(super) exit_args: Vec<u32, A>,
}

/// Normalize either polarity of a header or latch branch with one arm outside the loop.
pub(super) fn read_loop_exit<A: Allocator + Copy>(
    view: &View<'_>,
    block: u32,
    in_loop: &[bool],
    alloc: A,
) -> Option<LoopExit<A>> {
    let br = read_br(view, view.terminator(Block(block)), alloc)?;
    let stay_is_then = at(in_loop, to_idx(br.t_blk));
    if stay_is_then == at(in_loop, to_idx(br.e_blk)) {
        return None;
    }
    let (stay, stay_args, exit, exit_args) = if stay_is_then {
        (br.t_blk, br.t_args, br.e_blk, br.e_args)
    } else {
        (br.e_blk, br.e_args, br.t_blk, br.t_args)
    };
    Some(LoopExit { cond: br.cond, stay_is_then, stay, stay_args, exit, exit_args })
}
