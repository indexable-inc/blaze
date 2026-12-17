//! Shorten integer dependence chains immediately before instruction scheduling.
//! Only a tree's root can be observed outside it. Sink its pure single-use nodes
//! to that root so even leaves defined late in the block are available.

use core::alloc::Allocator;

use blaze_own::{Alloc, Erased, cap::Vec};

use super::{
    scratch_filled, scratch_vec,
    SimplifyError,
    dce::{self, Item, NONE},
    op_latency_cycles, to_idx, to_u32,
};
use crate::{Block, Flags, Func, Op, Ty, View, verify};

// Cap bitmask tracking to 64 carried parameters per block; beyond 64, extra
// carried edges safely fall back to pure local critical-path reassociation.
const MAX_CARRIED_BITS: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    // Only candidates need their saturated use count. Once a chain is
    // selected, its leaf count can occupy the same space.
    Keep(u8),
    Root(u8),
    Inner,
    Omit,
    Chain(u32),
}

#[derive(Clone, Copy)]
struct Node {
    depth: u64,
    role: Role,
}

const _: () = assert!(core::mem::size_of::<Role>() == 8);
const _: () = assert!(core::mem::size_of::<Node>() == 16);

fn pair(view: &View<'_>, i: usize) -> Option<[u32; 2]> {
    let pos = to_idx(*view.data.get(i)?);
    Some([*view.extra.get(pos)?, *view.extra.get(pos.checked_add(1)?)?])
}

fn eligible(view: &View<'_>, i: usize) -> bool {
    // NSW/NUW on Add and DISJOINT on Or would make a different intermediate
    // subject to the original promise. Min/max signedness is part of the opcode.
    let Some(&raw) = view.tys.get(i) else { return false };
    let ty = Ty(raw);
    matches!(view.op(i), Op::Add | Op::And | Op::Or | Op::Xor | Op::Smin | Op::Smax | Op::Umin | Op::Umax)
        && view.flags(i) == Flags::NONE
        && ty.is_scalar() && ty.is_int()
        && pair(view, i).is_some_and(|args| args.iter().all(|&v| {
            view.tys.get(to_idx(v)) == Some(&ty.0) && !matches!(view.op(to_idx(v)), Op::Iconst | Op::IconstWide)
        }))
}

/// Stable order for equal-depth leaves. Bound the tiny-tree insertion sort,
/// then use one counting pass per key byte, reusing the DFS stack as scratch.
fn order(leaves: &mut [u32], scratch: &mut Vec<u32>, depth: impl Fn(u32) -> u64) -> Option<()> using alloc: Alloc<'_> {
    if leaves.len() <= 16 {
        for i in 1..leaves.len() {
            let mut j = i;
            while j > 0 && depth(*leaves.get(j - 1)?) > depth(*leaves.get(j)?) {
                leaves.swap(j - 1, j);
                j -= 1;
            }
        }
        return Some(());
    }
    scratch.resize(leaves.len(), 0);
    for byte in 0..8 {
        let digit = |v| depth(v).to_le_bytes().get(byte).copied().map(usize::from);
        let mut offsets = [0usize; 256];
        for &v in leaves.iter() {
            *offsets.get_mut(digit(v)?)? += 1;
        }
        let mut base = 0;
        for offset in &mut offsets {
            let count = *offset;
            *offset = base;
            base += count;
        }
        for &v in leaves.iter() {
            let slot = offsets.get_mut(digit(v)?)?;
            *scratch.get_mut(*slot)? = v;
            *slot += 1;
        }
        leaves.copy_from_slice(scratch.as_slice());
    }
    scratch.clear();
    Some(())
}

fn plan(view: &View<'_>, nodes: &mut [Node], leaves: &mut Vec<u32>) -> Option<()> using alloc: Alloc<'_> {
    let mut stack = scratch_vec(0, alloc);
    let mut inner = scratch_vec(0, alloc);
    let mut carried: crate::GuardedVec<'_, (u32, u32)> = scratch_vec(0, alloc);
    let mut dep_mask: crate::GuardedVec<'_, u64> = scratch_vec(0, alloc);
    for b in 0..view.blocks() {
        let range = view.block(Block(to_u32(b)));
        let mut has_tree = false;
        for i in range.clone() {
            if eligible(view, i) {
                // Dominance is relaxed in unreachable blocks. A local forward
                // or self edge there can lead the tree walk back to its root.
                let args = pair(view, i)?;
                if args.iter().any(|&v| (i..range.end).contains(&to_idx(v))) {
                    continue;
                }
                let node = nodes.get_mut(i)?;
                let Role::Keep(uses) = node.role else { return None };
                node.role = Role::Root(uses);
                for v in args {
                    let j = to_idx(v);
                    if j >= range.start && j < i && nodes.get(j)?.role == Role::Root(1)
                        && view.op(j) == view.op(i)
                    {
                        nodes.get_mut(j)?.role = Role::Inner;
                        has_tree = true;
                    }
                }
            }
        }
        if !has_tree {
            continue;
        }

        // Values this block passes to a block parameter (`arg != param`): if `param`
        // appears in `arg`'s tree, SSA dominance implies `edge.block` dominates `b`,
        // so the edge is a true loop-carried recurrence without a separate CFG DFS.
        carried.clear();
        dce::each(view, view.terminator(Block(to_u32(b))), |item| {
            if let Item::Edge(dce::Edge { block, args: Some((pos, n)), .. }) = item {
                let start = view.block(Block(block)).start;
                for k in 0..n {
                    let Some(&arg) = view.extra.get(pos.saturating_add(k)) else { return };
                    let param = to_u32(start + k);
                    if arg != param && carried.len() < MAX_CARRIED_BITS {
                        carried.push((arg, param));
                    }
                }
            }
        });
        let has_carried = !carried.is_empty();
        if has_carried {
            if dep_mask.len() < view.len() {
                dep_mask.resize(view.len(), 0);
            }
            for (ci, &(_, param)) in carried.iter().enumerate() {
                *dep_mask.get_mut(to_idx(param))? |= 1u64 << ci;
            }
        }

        for i in range.clone() {
            let depth = |v: u32| {
                let j = to_idx(v);
                if range.contains(&j) { nodes.get(j).map_or(0, |n| n.depth) } else { 0 }
            };
            let mut ready = 0u64;
            let mut dm_val = 0u64;
            dce::for_each_operand_use(view, i, |v| {
                ready = ready.max(depth(v));
                if has_carried {
                    dm_val |= dep_mask.get(to_idx(v)).copied().unwrap_or(u64::MAX);
                }
            });
            if has_carried {
                *dep_mask.get_mut(i)? |= dm_val;
            }
            let latency = u64::from(op_latency_cycles(view.op(i)));
            let original = ready + latency;
            if !matches!(nodes.get(i)?.role, Role::Root(_)) || !pair(view, i)?.iter().any(|&v| {
                nodes.get(to_idx(v)).is_some_and(|n| n.role == Role::Inner)
            }) {
                nodes.get_mut(i)?.depth = original;
                continue;
            }

            // Each inner node belongs to exactly one such walk. Preserve left-to-right
            // order before sorting so the result is deterministic on ties.
            let start = leaves.len();
            inner.clear();
            stack.push(to_u32(i));
            while let Some(v) = stack.pop() {
                let j = to_idx(v);
                if j == i || nodes.get(j)?.role == Role::Inner {
                    if j != i {
                        inner.push(j);
                    }
                    let [a, b] = pair(view, j)?;
                    stack.push(b);
                    stack.push(a);
                } else {
                    leaves.push(v);
                }
            }
            let tree = leaves.get_mut(start..)?;
            order(tree, &mut stack, &depth)?;
            let (&head, tail) = tree.split_first()?;
            let best = tail.iter().fold(depth(head), |d, &v| d.max(depth(v)) + latency);
            let root = to_u32(i);
            // Only force a loop-carried leaf last when it occurs uniquely AND no
            // other leaf in this tree transitively depends on `p` (e.g.
            // `late = final_round(p); ((p + k) + e) + late` must keep `late` last).
            let back = if has_carried {
                carried.iter().enumerate().filter(|(_, pair)| pair.0 == root).find_map(|(ci, &(_, p))| {
                    let bit = 1u64 << ci;
                    if tree.contains(&p) {
                        if tree.iter().filter(|&&l| l == p).count() != 1 {
                            return None;
                        }
                        if tree.iter().any(|&l| l != p && (dep_mask.get(to_idx(l)).copied().unwrap_or(u64::MAX) & bit) != 0) {
                            return None;
                        }
                        return Some(p);
                    }
                    let mut derived = tree.iter().copied().filter(|&l| (dep_mask.get(to_idx(l)).copied().unwrap_or(u64::MAX) & bit) != 0);
                    match (derived.next(), derived.next()) {
                        (Some(only), None) => Some(only),
                        (None, None) | (None, Some(_)) | (Some(_), Some(_)) => None,
                    }
                })
            } else {
                None
            };

            let (rewrite, new_depth) = if let Some(p) = back {
                let pos = tree.iter().position(|&l| l == p)?;
                tree.get_mut(pos..)?.rotate_left(1);
                let (_, rest) = tree.split_last()?;
                let (&head, tail) = rest.split_first()?;
                let rest_cost = tail.iter().fold(depth(head), |d, &v| d.max(depth(v)) + latency);
                let [a, b] = pair(view, i)?;
                if a == p || b == p {
                    let other = if a == p { b } else { a };
                    if rest_cost < depth(other) {
                        (true, rest_cost.max(depth(p)) + latency)
                    } else {
                        (false, original)
                    }
                } else {
                    (true, rest_cost.max(depth(p)) + latency)
                }
            } else if best < original {
                (true, best)
            } else {
                (false, original)
            };

            if rewrite {
                nodes.get_mut(i)?.depth = new_depth;
                let Ok(count) = u32::try_from(tree.len()) else { return None };
                nodes.get_mut(i)?.role = Role::Chain(count);
                for &j in inner.iter() {
                    nodes.get_mut(j)?.role = Role::Omit;
                }
            } else {
                nodes.get_mut(i)?.depth = original;
                leaves.truncate(start);
            }
        }

        if has_carried {
            for &(_, param) in carried.iter() {
                *dep_mask.get_mut(to_idx(param))? = 0;
            }
            for i in range {
                *dep_mask.get_mut(i)? = 0;
            }
        }
    }
    Some(())
}

/// Returns the rewritten function and number of chain instructions, or no
/// allocation for output columns when every tree was already as good or better.
pub(super) fn try_reassociate<A: Allocator + Copy>(
    view: View<'_>, alloc: A,
) -> Result<Option<(Func<A>, u32)>, SimplifyError> {
    verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
    // Reject the common no-tree case before allocating the tree planner's columns.
    if !(0..view.len()).any(|i| {
        eligible(&view, i) && pair(&view, i).into_iter().flatten().any(|v| view.op(to_idx(v)) == view.op(i))
    }) {
        return Ok(None);
    }
    let init = Node { depth: 0, role: Role::Keep(0) };
    let heap = Erased::new(alloc);
    let scratch = heap.handle();
    let mut nodes = scratch_filled(view.len(), init, scratch);
    for i in 0..view.len() {
        dce::for_each_use(&view, i, |v| {
            let Some(n) = nodes.get_mut(to_idx(v)) else { return };
            if let Role::Keep(uses) = &mut n.role {
                *uses = uses.saturating_add(1);
            }
        });
    }
    let mut leaves = scratch_vec(0, scratch);
    let invalid = || SimplifyError::Refused { inst: 0, what: "invalid reassociation tree" };
    with alloc = scratch { plan(&view, &mut nodes, &mut leaves) }.ok_or_else(invalid)?;
    if leaves.is_empty() {
        return Ok(None);
    }

    // Pre-number all surviving definitions, including forward references in
    // non-RPO layouts. Each chain replaces exactly as many nodes as it emits
    // in its own block, so the block start and kind columns stay unchanged.
    let mut map = scratch_filled(view.len(), NONE, scratch);
    let mut next = 0;
    let mut changed = 0;
    for (i, node) in nodes.iter().enumerate() {
        match node.role {
            Role::Omit => continue,
            Role::Chain(n) => {
                let emitted = to_idx(n) - 1;
                changed += emitted;
                next += emitted;
            }
            Role::Keep(_) | Role::Root(_) | Role::Inner => next += 1,
        }
        *map.get_mut(i).ok_or_else(invalid)? = to_u32(next - 1);
    }
    let mut out = view.to_func_in(alloc);
    dce::clear_code_columns(&mut out);
    out.block_starts.extend_from_slice(view.block_starts);
    out.block_kinds.extend_from_slice(view.block_kinds);
    let mut pos = 0usize;
    for (i, node) in nodes.iter().enumerate() {
        match node.role {
            Role::Omit => continue,
            Role::Chain(n) => {
                let end = pos.checked_add(to_idx(n)).ok_or_else(invalid)?;
                let (&first, tail) = leaves.get(pos..end).and_then(|s| s.split_first()).ok_or_else(invalid)?;
                let mut acc = *map.get(to_idx(first)).ok_or_else(invalid)?;
                for &v in tail {
                    acc = dce::push_bin_at(
                        &mut out, view.op(i), Flags::NONE, Ty(*view.tys.get(i).ok_or_else(invalid)?),
                        acc, *map.get(to_idx(v)).ok_or_else(invalid)?, *view.locs.get(i).ok_or_else(invalid)?,
                    );
                }
                pos = end;
            }
            Role::Keep(_) | Role::Root(_) | Role::Inner => {
                dce::copy_remapped_checked(&view, i, &map, None, &mut out)?;
            }
        }
    }
    verify::verify_in(out.view(), out.allocator()).map_err(SimplifyError::Verify)?;
    Ok(Some((out, to_u32(changed))))
}

#[cfg(test)]
pub fn reassociate<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    Ok(try_reassociate(view, alloc)?.map_or_else(|| view.to_func_in(alloc), |(func, _)| func))
}
