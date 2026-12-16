//! Shorten integer dependence chains immediately before instruction scheduling.
//! Only a tree's root can be observed outside it. Sink its pure single-use nodes
//! to that root so even leaves defined late in the block are available.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::{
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
    Keep,
    Root,
    Inner,
    Omit,
    Chain(usize),
}

#[derive(Clone, Copy)]
struct Node {
    depth: u64,
    uses: u8,
    role: Role,
}

fn pair(view: &View<'_>, i: usize) -> [u32; 2] {
    let pos = to_idx(view.data[i]);
    [view.extra[pos], view.extra[pos + 1]]
}

fn eligible(view: &View<'_>, i: usize) -> bool {
    // NSW/NUW on Add and DISJOINT on Or would make a different intermediate
    // subject to the original promise. Min/max signedness is part of the opcode.
    let ty = Ty(view.tys[i]);
    matches!(view.op(i), Op::Add | Op::And | Op::Or | Op::Xor | Op::Smin | Op::Smax | Op::Umin | Op::Umax)
        && view.flags(i) == Flags::NONE
        && ty.is_scalar() && ty.is_int()
        && pair(view, i).iter().all(|&v| {
            view.tys[to_idx(v)] == ty.0 && !matches!(view.op(to_idx(v)), Op::Iconst | Op::IconstWide)
        })
}

/// Stable order for equal-depth leaves. Bound the tiny-tree insertion sort,
/// then use one counting pass per key byte, reusing the DFS stack as scratch.
fn order<A: Allocator>(leaves: &mut [u32], scratch: &mut Vec<u32, A>, depth: impl Fn(u32) -> u64) {
    if leaves.len() <= 16 {
        for i in 1..leaves.len() {
            let mut j = i;
            while j > 0 && depth(leaves[j - 1]) > depth(leaves[j]) {
                leaves.swap(j - 1, j);
                j -= 1;
            }
        }
        return;
    }
    scratch.resize(leaves.len(), 0);
    for byte in 0..8 {
        let digit = |v| usize::from(depth(v).to_le_bytes()[byte]);
        let mut offsets = [0usize; 256];
        for &v in leaves.iter() {
            offsets[digit(v)] += 1;
        }
        let mut base = 0;
        for offset in &mut offsets {
            let count = *offset;
            *offset = base;
            base += count;
        }
        for &v in leaves.iter() {
            let slot = &mut offsets[digit(v)];
            scratch[*slot] = v;
            *slot += 1;
        }
        leaves.copy_from_slice(scratch.as_slice());
    }
    scratch.clear();
}

fn plan<A: Allocator + Copy>(view: &View<'_>, nodes: &mut [Node], leaves: &mut Vec<u32, A>, alloc: A) {
    let mut stack = Vec::new_in(alloc);
    let mut inner = Vec::new_in(alloc);
    let mut carried: Vec<(u32, u32), A> = Vec::new_in(alloc);
    let mut dep_mask: Vec<u64, A> = Vec::new_in(alloc);
    for b in 0..view.blocks() {
        let range = view.block(Block(to_u32(b)));
        let mut has_tree = false;
        for i in range.clone() {
            if eligible(view, i) {
                nodes[i].role = Role::Root;
                for v in pair(view, i) {
                    let j = to_idx(v);
                    if j >= range.start && j < i && nodes[j].uses == 1
                        && nodes[j].role == Role::Root && view.op(j) == view.op(i)
                    {
                        nodes[j].role = Role::Inner;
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
                    let arg = view.extra[pos + k];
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
                dep_mask[to_idx(param)] |= 1u64 << ci;
            }
        }

        for i in range.clone() {
            let depth = |v: u32| {
                let j = to_idx(v);
                if range.contains(&j) { nodes[j].depth } else { 0 }
            };
            let mut ready = 0u64;
            let mut dm_val = 0u64;
            dce::for_each_operand_use(view, i, |v| {
                ready = ready.max(depth(v));
                if has_carried {
                    dm_val |= dep_mask[to_idx(v)];
                }
            });
            if has_carried {
                dep_mask[i] |= dm_val;
            }
            let latency = u64::from(op_latency_cycles(view.op(i)));
            let original = ready + latency;
            if nodes[i].role != Role::Root || !pair(view, i).iter().any(|&v| nodes[to_idx(v)].role == Role::Inner) {
                nodes[i].depth = original;
                continue;
            }

            // Each inner node belongs to exactly one such walk. Preserve left-to-right
            // order before sorting so the result is deterministic on ties.
            let start = leaves.len();
            inner.clear();
            stack.push(to_u32(i));
            while let Some(v) = stack.pop() {
                let j = to_idx(v);
                if j == i || nodes[j].role == Role::Inner {
                    if j != i {
                        inner.push(j);
                    }
                    let [a, b] = pair(view, j);
                    stack.push(b);
                    stack.push(a);
                } else {
                    leaves.push(v);
                }
            }
            let tree = &mut leaves[start..];
            order(tree, &mut stack, &depth);
            let best = tree[1..].iter().fold(depth(tree[0]), |d, &v| d.max(depth(v)) + latency);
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
                        if tree.iter().any(|&l| l != p && (dep_mask[to_idx(l)] & bit) != 0) {
                            return None;
                        }
                        return Some(p);
                    }
                    let mut derived = tree.iter().copied().filter(|&l| (dep_mask[to_idx(l)] & bit) != 0);
                    match (derived.next(), derived.next()) {
                        (Some(only), None) => Some(only),
                        (None, None) | (None, Some(_)) | (Some(_), Some(_)) => None,
                    }
                })
            } else {
                None
            };

            let (rewrite, new_depth) = if let Some(p) = back {
                let pos = tree.iter().position(|&l| l == p).unwrap_or(0);
                let last = tree[pos];
                tree.copy_within(pos + 1.., pos);
                if let Some(slot) = tree.last_mut() {
                    *slot = last;
                }
                let rest = &tree[..tree.len() - 1];
                let rest_cost = rest[1..].iter().fold(depth(rest[0]), |d, &v| d.max(depth(v)) + latency);
                let args = pair(view, i);
                if args[0] == p || args[1] == p {
                    let other = if args[0] == p { args[1] } else { args[0] };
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
                nodes[i].depth = new_depth;
                nodes[i].role = Role::Chain(tree.len());
                for &j in inner.iter() {
                    nodes[j].role = Role::Omit;
                }
            } else {
                nodes[i].depth = original;
                leaves.truncate(start);
            }
        }

        if has_carried {
            for &(_, param) in carried.iter() {
                dep_mask[to_idx(param)] = 0;
            }
            for i in range {
                dep_mask[i] = 0;
            }
        }
    }
}

/// Returns the rewritten function and number of chain instructions, or no
/// allocation for output columns when every tree was already as good or better.
pub(super) fn try_reassociate<A: Allocator + Copy>(
    view: View<'_>, alloc: A,
) -> Result<Option<(Func<A>, u32)>, SimplifyError> {
    // Reject the common no-tree case before allocating any per-value state.
    if !(0..view.len()).any(|i| {
        eligible(&view, i) && pair(&view, i).iter().any(|&v| view.op(to_idx(v)) == view.op(i))
    }) {
        return Ok(None);
    }
    let init = Node { depth: 0, uses: 0, role: Role::Keep };
    let mut nodes = dce::filled(view.len(), init, &alloc);
    for i in 0..view.len() {
        dce::for_each_use(&view, i, |v| {
            let n = &mut nodes[to_idx(v)];
            n.uses = n.uses.saturating_add(1);
        });
    }
    let mut leaves = Vec::new_in(alloc);
    plan(&view, &mut nodes, &mut leaves, alloc);
    if leaves.is_empty() {
        return Ok(None);
    }

    // Pre-number all surviving definitions, including forward references in
    // non-RPO layouts. Each chain replaces exactly as many nodes as it emits
    // in its own block, so the block start and kind columns stay unchanged.
    let mut map = dce::filled(view.len(), NONE, &alloc);
    let mut next = 0;
    let mut changed = 0;
    for (i, node) in nodes.iter().enumerate() {
        match node.role {
            Role::Omit => continue,
            Role::Chain(n) => {
                changed += n - 1;
                next += n - 1;
            }
            Role::Keep | Role::Root | Role::Inner => next += 1,
        }
        map[i] = to_u32(next - 1);
    }
    let mut out = view.to_func_in(alloc);
    dce::clear_code_columns(&mut out);
    out.block_starts.extend_from_slice(view.block_starts);
    out.block_kinds.extend_from_slice(view.block_kinds);
    let mut pos = 0;
    for (i, node) in nodes.iter().enumerate() {
        match node.role {
            Role::Omit => continue,
            Role::Chain(n) => {
                let mut acc = map[to_idx(leaves[pos])];
                for &v in &leaves[pos + 1..pos + n] {
                    acc = dce::push_bin_at(
                        &mut out, view.op(i), Flags::NONE, Ty(view.tys[i]), acc, map[to_idx(v)], view.locs[i],
                    );
                }
                pos += n;
            }
            Role::Keep | Role::Root | Role::Inner => {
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
